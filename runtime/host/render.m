/* The Metal renderer. See render.h. All calls come from the guest thread. */
#import <Foundation/Foundation.h>
#import <ImageIO/ImageIO.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>

#include "render.h"

#define VBUF_SIZE (96u << 20)
#define UBUF_SIZE (8u << 20)
#define U_STRIDE 512u

static id<MTLDevice> dev;
static id<MTLCommandQueue> queue;
static id<MTLTexture> efb_color, efb_depth, front, white;
static id<MTLCommandBuffer> cb;
static id<MTLRenderCommandEncoder> enc;
static id<MTLBuffer> vbuf, ubuf;
static size_t v_used, u_used;
static int scale = 1;
static NSMutableArray *textures, *shaders;
static NSMutableArray<NSNumber *> *free_handles, *pending_free;
static NSMutableDictionary<NSNumber *, id<MTLRenderPipelineState>> *pipelines;
static id<MTLDepthStencilState> depth_states[2][8][2];
static id<MTLSamplerState> samplers[256], nearest, linear;
static id<MTLFunction> vs_main;
static id<MTLRenderPipelineState> copy_color, copy_depth, blit_screen, clear_pipe[4];
static MTLVertexDescriptor *layout;
static NSString *dump_dir;
static int dump_every;
static uint64_t presented;

static NSString *const header = @
    "#include <metal_stdlib>\n"
    "using namespace metal;\n"
    "struct VIn { float4 pos [[attribute(0)]]; float4 c0 [[attribute(1)]]; float4 c1 [[attribute(2)]];\n"
    "  float3 t0 [[attribute(3)]]; float3 t1 [[attribute(4)]]; float3 t2 [[attribute(5)]]; float3 t3 [[attribute(6)]];\n"
    "  float3 t4 [[attribute(7)]]; float3 t5 [[attribute(8)]]; float3 t6 [[attribute(9)]]; float3 t7 [[attribute(10)]]; };\n"
    "struct V { float4 pos [[position]]; float4 c0; float4 c1;\n"
    "  float3 t0; float3 t1; float3 t2; float3 t3; float3 t4; float3 t5; float3 t6; float3 t7; };\n"
    "struct U { int4 color[4]; int4 konst[4]; int2 alpha_ref; int dst_alpha; int ztex_bias; int4 ind_mtx[6];\n"
    "  int4 fog_color; float fog_a; float fog_c; int fog_b_mag; int fog_b_shift;\n"
    "  float2 su_scale[8]; float2 tex_size[8]; int4 ztex_mul; float efb_scale; };\n"
    "struct Out { float4 c [[color(0), index(0)]]; float4 a [[color(0), index(1)]]; };\n"
    "struct OutZ { float4 c [[color(0), index(0)]]; float4 a [[color(0), index(1)]]; float z [[depth(any)]]; };\n"
    "static int idot(int3 a, int3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }\n"
    "static int idot(int4 a, int4 b) { return a.x * b.x + a.y * b.y + a.z * b.z + a.w * b.w; }\n";

static NSString *const base_source = @
    "vertex V vs_main(VIn in [[stage_in]]) {\n"
    "  V o; o.pos = in.pos; o.c0 = in.c0; o.c1 = in.c1; o.t0 = in.t0; o.t1 = in.t1; o.t2 = in.t2; o.t3 = in.t3;\n"
    "  o.t4 = in.t4; o.t5 = in.t5; o.t6 = in.t6; o.t7 = in.t7; return o; }\n"
    "struct CV { float4 pos [[position]]; float2 uv; };\n"
    "struct CU { float4 rect; float4 m0; float4 m1; float4 m2; float4 m3; float4 add; };\n"
    "vertex CV copy_vs(uint id [[vertex_id]], constant CU &u [[buffer(0)]]) {\n"
    "  CV o; float2 p = float2(float(id & 1) * 2.0, float(id >> 1) * 2.0);\n"
    "  o.pos = float4(p * 2.0 - 1.0, u.add.x, 1.0); o.uv = float2(p.x, 1.0 - p.y); return o; }\n"
    "fragment float4 copy_color_fs(CV in [[stage_in]], constant CU &u [[buffer(0)]], texture2d<float> t [[texture(0)]], sampler s [[sampler(0)]]) {\n"
    "  float4 c = t.sample(s, mix(u.rect.xy, u.rect.zw, in.uv));\n"
    "  return float4(dot(u.m0, c), dot(u.m1, c), dot(u.m2, c), dot(u.m3, c)) + u.add; }\n"
    "fragment float4 copy_depth_fs(CV in [[stage_in]], constant CU &u [[buffer(0)]], depth2d<float> t [[texture(0)]], sampler s [[sampler(0)]]) {\n"
    "  uint z = uint(clamp(t.sample(s, mix(u.rect.xy, u.rect.zw, in.uv)), 0.0, 1.0) * 16777215.0);\n"
    "  float4 c = float4(float(z >> 16), float((z >> 8) & 255), float(z & 255), 255.0) / 255.0;\n"
    "  return float4(dot(u.m0, c), dot(u.m1, c), dot(u.m2, c), dot(u.m3, c)) + u.add; }\n"
    "fragment float4 blit_fs(CV in [[stage_in]], texture2d<float> t [[texture(0)]], sampler s [[sampler(0)]]) {\n"
    "  return float4(t.sample(s, in.uv).rgb, 1.0); }\n"
    "fragment float4 clear_fs(CV in [[stage_in]], constant CU &u [[buffer(0)]]) { return u.m0; }\n";

static id<MTLLibrary> compile(NSString *source) {
    NSError *err = nil;
    id<MTLLibrary> lib = [dev newLibraryWithSource:[header stringByAppendingString:source] options:nil error:&err];
    if (!lib) fprintf(stderr, "shader compile failed: %s\n%s\n", err.localizedDescription.UTF8String, source.UTF8String);
    return lib;
}

static id<MTLTexture> target(MTLPixelFormat format, int w, int h, bool shared) {
    MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:format width:(NSUInteger)w height:(NSUInteger)h mipmapped:NO];
    d.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead;
    d.storageMode = shared ? MTLStorageModeShared : MTLStorageModePrivate;
    return [dev newTextureWithDescriptor:d];
}

static id<MTLRenderPipelineState> simple_pipeline(id<MTLLibrary> lib, NSString *fs, MTLPixelFormat format, bool depth, MTLColorWriteMask mask) {
    MTLRenderPipelineDescriptor *d = [MTLRenderPipelineDescriptor new];
    d.vertexFunction = [lib newFunctionWithName:@"copy_vs"];
    d.fragmentFunction = [lib newFunctionWithName:fs];
    d.colorAttachments[0].pixelFormat = format;
    d.colorAttachments[0].writeMask = mask;
    if (depth) d.depthAttachmentPixelFormat = MTLPixelFormatDepth32Float;
    NSError *err = nil;
    id<MTLRenderPipelineState> p = [dev newRenderPipelineStateWithDescriptor:d error:&err];
    if (!p) fprintf(stderr, "pipeline failed: %s\n", err.localizedDescription.UTF8String);
    return p;
}

void rd_init(int scale_, const char *dump, int every) { @autoreleasepool {
    scale = scale_ < 1 ? 1 : scale_;
    dump_dir = dump ? [NSString stringWithUTF8String:dump] : nil;
    dump_every = every < 1 ? 1 : every;
    dev = MTLCreateSystemDefaultDevice();
    if (!dev) { fprintf(stderr, "no Metal device\n"); exit(1); }
    queue = [dev newCommandQueue];
    efb_color = target(MTLPixelFormatRGBA8Unorm, RD_EFB_W * scale, RD_EFB_H * scale, true);
    efb_depth = target(MTLPixelFormatDepth32Float, RD_EFB_W * scale, RD_EFB_H * scale, true);
    vbuf = [dev newBufferWithLength:VBUF_SIZE options:MTLResourceStorageModeShared];
    ubuf = [dev newBufferWithLength:UBUF_SIZE options:MTLResourceStorageModeShared];
    textures = [NSMutableArray new]; shaders = [NSMutableArray new];
    free_handles = [NSMutableArray new]; pending_free = [NSMutableArray new];
    pipelines = [NSMutableDictionary new];

    layout = [MTLVertexDescriptor new];
    layout.attributes[0].format = MTLVertexFormatFloat4;
    for (int i = 1; i < 3; i++) { layout.attributes[i].format = MTLVertexFormatUChar4Normalized; layout.attributes[i].offset = (NSUInteger)(12 + 4 * i); }
    for (int i = 0; i < 8; i++) { layout.attributes[3 + i].format = MTLVertexFormatFloat3; layout.attributes[3 + i].offset = (NSUInteger)(24 + 12 * i); }
    layout.layouts[0].stride = sizeof(struct vtx);

    id<MTLLibrary> lib = compile(base_source);
    if (!lib) exit(1);
    vs_main = [lib newFunctionWithName:@"vs_main"];
    copy_color = simple_pipeline(lib, @"copy_color_fs", MTLPixelFormatRGBA8Unorm, false, MTLColorWriteMaskAll);
    copy_depth = simple_pipeline(lib, @"copy_depth_fs", MTLPixelFormatRGBA8Unorm, false, MTLColorWriteMaskAll);
    blit_screen = simple_pipeline(lib, @"blit_fs", MTLPixelFormatBGRA8Unorm, false, MTLColorWriteMaskAll);
    for (int i = 0; i < 4; i++)
        clear_pipe[i] = simple_pipeline(lib, @"clear_fs", MTLPixelFormatRGBA8Unorm, true,
            (i & 1 ? MTLColorWriteMaskRed | MTLColorWriteMaskGreen | MTLColorWriteMaskBlue : 0) | (i & 2 ? MTLColorWriteMaskAlpha : 0));

    for (int test = 0; test < 2; test++)
        for (int func = 0; func < 8; func++)
            for (int write = 0; write < 2; write++) {
                MTLDepthStencilDescriptor *d = [MTLDepthStencilDescriptor new];
                d.depthCompareFunction = test ? (MTLCompareFunction)func : MTLCompareFunctionAlways;
                d.depthWriteEnabled = write;
                depth_states[test][func][write] = [dev newDepthStencilStateWithDescriptor:d];
            }
    MTLSamplerDescriptor *sd = [MTLSamplerDescriptor new];
    nearest = [dev newSamplerStateWithDescriptor:sd];
    sd.minFilter = sd.magFilter = MTLSamplerMinMagFilterLinear;
    linear = [dev newSamplerStateWithDescriptor:sd];

    static const uint8_t one[4] = { 255, 255, 255, 255 };
    white = textures[(NSUInteger)rd_texture(1, 1, 1, one)];
    /* Shader 0 stands in for a shader that does not compile. */
    rd_shader("    o.c = float4(1.0, 0.0, 1.0, 1.0); o.a = o.c;\n", false, false);
    rd_clear(0, 0, RD_EFB_W, RD_EFB_H, true, true, true, (float[4]){ 0, 0, 0, 0 }, 1.0f);
} }

/* ---------------------------------------------------------------- resources */

int rd_shader(const char *body, bool early_z, bool writes_depth) { @autoreleasepool {
    NSMutableString *s = [NSMutableString string];
    [s appendFormat:@"%sfragment %s fs(V in [[stage_in]], constant U &u [[buffer(0)]]", early_z && !writes_depth ? "[[early_fragment_tests]] " : "",
        writes_depth ? "OutZ" : "Out"];
    for (int i = 0; i < 8; i++) [s appendFormat:@", texture2d<float> x%d [[texture(%d)]], sampler s%d [[sampler(%d)]]", i, i, i, i];
    [s appendFormat:@") {\n    %s o;\n%s    return o;\n}\n", writes_depth ? "OutZ" : "Out", body];
    id<MTLLibrary> lib = compile(s);
    id fn = lib ? [lib newFunctionWithName:@"fs"] : nil;
    if (!fn) return 0;
    [shaders addObject:fn];
    return (int)shaders.count - 1;
} }

static int new_handle(id<MTLTexture> t) {
    if (free_handles.count) {
        int h = free_handles.lastObject.intValue;
        [free_handles removeLastObject];
        textures[(NSUInteger)h] = t;
        return h;
    }
    [textures addObject:t];
    return (int)textures.count - 1;
}

int rd_texture(uint32_t w, uint32_t h, uint32_t levels, const uint8_t *rgba) { @autoreleasepool {
    MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm width:w height:h mipmapped:NO];
    d.mipmapLevelCount = levels;
    id<MTLTexture> t = [dev newTextureWithDescriptor:d];
    for (uint32_t i = 0; i < levels; i++) {
        uint32_t lw = w >> i ? w >> i : 1, lh = h >> i ? h >> i : 1;
        [t replaceRegion:MTLRegionMake2D(0, 0, lw, lh) mipmapLevel:i withBytes:rgba bytesPerRow:lw * 4];
        rgba += (size_t)lw * lh * 4;
    }
    return new_handle(t);
} }

/* The texture stays valid until the end of the frame: a batch may still use it. */
void rd_texture_free(int handle) { if (handle > 0) [pending_free addObject:@(handle)]; }

static id<MTLSamplerState> sampler(uint32_t bits) {
    static const MTLSamplerAddressMode wrap[4] = { MTLSamplerAddressModeClampToEdge, MTLSamplerAddressModeRepeat,
                                                   MTLSamplerAddressModeMirrorRepeat, MTLSamplerAddressModeRepeat };
    bits &= 0xFF;
    if (!samplers[bits]) {
        MTLSamplerDescriptor *d = [MTLSamplerDescriptor new];
        d.sAddressMode = wrap[bits & 3];
        d.tAddressMode = wrap[bits >> 2 & 3];
        d.magFilter = bits >> 4 & 1 ? MTLSamplerMinMagFilterLinear : MTLSamplerMinMagFilterNearest;
        d.minFilter = bits >> 5 & 1 ? MTLSamplerMinMagFilterLinear : MTLSamplerMinMagFilterNearest;
        d.mipFilter = (bits >> 6 & 3) == 0 ? MTLSamplerMipFilterNotMipmapped : (bits >> 6 & 3) == 1 ? MTLSamplerMipFilterNearest : MTLSamplerMipFilterLinear;
        samplers[bits] = [dev newSamplerStateWithDescriptor:d];
    }
    return samplers[bits];
}

static id<MTLRenderPipelineState> pipeline(const struct rd_state *s) {
    static const MTLBlendFactor rgb[10] = {
        MTLBlendFactorZero, MTLBlendFactorOne, MTLBlendFactorDestinationColor, MTLBlendFactorOneMinusDestinationColor,
        MTLBlendFactorSource1Alpha, MTLBlendFactorOneMinusSource1Alpha, MTLBlendFactorDestinationAlpha,
        MTLBlendFactorOneMinusDestinationAlpha, MTLBlendFactorSourceColor, MTLBlendFactorOneMinusSourceColor };
    static const MTLBlendFactor alpha[10] = {
        MTLBlendFactorZero, MTLBlendFactorOne, MTLBlendFactorDestinationAlpha, MTLBlendFactorOneMinusDestinationAlpha,
        MTLBlendFactorSource1Alpha, MTLBlendFactorOneMinusSource1Alpha, MTLBlendFactorDestinationAlpha,
        MTLBlendFactorOneMinusDestinationAlpha, MTLBlendFactorSourceAlpha, MTLBlendFactorOneMinusSourceAlpha };
    uint64_t key = (uint64_t)s->shader << 16 | (uint64_t)s->blend | s->src << 1 | s->dst << 5 | s->subtract << 9 |
                   s->write_color << 10 | s->write_alpha << 11 | s->const_alpha << 12;
    id<MTLRenderPipelineState> p = pipelines[@(key)];
    if (p) return p;
    MTLRenderPipelineDescriptor *d = [MTLRenderPipelineDescriptor new];
    d.vertexFunction = vs_main;
    d.fragmentFunction = shaders[(NSUInteger)s->shader];
    d.vertexDescriptor = layout;
    d.depthAttachmentPixelFormat = MTLPixelFormatDepth32Float;
    MTLRenderPipelineColorAttachmentDescriptor *c = d.colorAttachments[0];
    c.pixelFormat = MTLPixelFormatRGBA8Unorm;
    c.blendingEnabled = s->blend;
    c.rgbBlendOperation = c.alphaBlendOperation = s->subtract ? MTLBlendOperationReverseSubtract : MTLBlendOperationAdd;
    c.sourceRGBBlendFactor = rgb[s->src];
    c.destinationRGBBlendFactor = rgb[s->dst];
    /* With a constant destination alpha, the alpha that the shader writes replaces
     * the one in the frame buffer. */
    c.sourceAlphaBlendFactor = s->const_alpha ? MTLBlendFactorOne : alpha[s->src];
    c.destinationAlphaBlendFactor = s->const_alpha ? MTLBlendFactorZero : alpha[s->dst];
    if (s->const_alpha) c.alphaBlendOperation = MTLBlendOperationAdd;
    c.writeMask = (s->write_color ? MTLColorWriteMaskRed | MTLColorWriteMaskGreen | MTLColorWriteMaskBlue : 0) |
                  (s->write_alpha ? MTLColorWriteMaskAlpha : 0);
    NSError *err = nil;
    p = [dev newRenderPipelineStateWithDescriptor:d error:&err];
    if (!p) { fprintf(stderr, "pipeline failed: %s\n", err.localizedDescription.UTF8String); exit(1); }
    pipelines[@(key)] = p;
    return p;
}

/* ---------------------------------------------------------------- passes */

static void end_pass(void) {
    if (enc) { [enc endEncoding]; enc = nil; }
}

/* Send the commands so far to the GPU and wait for them. */
static void submit(void) {
    end_pass();
    if (cb) { [cb commit]; [cb waitUntilCompleted]; cb = nil; }
    v_used = u_used = 0;
}

static id<MTLRenderCommandEncoder> pass_to(id<MTLTexture> color, id<MTLTexture> depth) {
    end_pass();
    if (!cb) cb = [queue commandBuffer];
    MTLRenderPassDescriptor *d = [MTLRenderPassDescriptor new];
    d.colorAttachments[0].texture = color;
    d.colorAttachments[0].loadAction = color == efb_color ? MTLLoadActionLoad : MTLLoadActionDontCare;
    d.colorAttachments[0].storeAction = MTLStoreActionStore;
    if (depth) {
        d.depthAttachment.texture = depth;
        d.depthAttachment.loadAction = MTLLoadActionLoad;
        d.depthAttachment.storeAction = MTLStoreActionStore;
    }
    return [cb renderCommandEncoderWithDescriptor:d];
}

static void begin_pass(void) {
    if (enc) return;
    enc = pass_to(efb_color, efb_depth);
    [enc setFrontFacingWinding:MTLWindingClockwise];
    [enc setVertexBuffer:vbuf offset:0 atIndex:0];
    [enc setFragmentBuffer:ubuf offset:0 atIndex:0];
}

/* Clip a rectangle to the frame buffer. False if nothing is left. */
static bool clip(int *x, int *y, int *w, int *h) {
    int x1 = *x + *w, y1 = *y + *h;
    if (*x < 0) *x = 0;
    if (*y < 0) *y = 0;
    if (x1 > RD_EFB_W) x1 = RD_EFB_W;
    if (y1 > RD_EFB_H) y1 = RD_EFB_H;
    *w = x1 - *x; *h = y1 - *y;
    return *w > 0 && *h > 0;
}

void rd_draw(const struct rd_state *s, const struct vtx *v, uint32_t n, const struct tev_uniforms *u) { @autoreleasepool {
    int x = s->scissor[0], y = s->scissor[1], w = s->scissor[2], h = s->scissor[3];
    size_t bytes = (size_t)n * sizeof *v;
    if (!clip(&x, &y, &w, &h) || bytes > VBUF_SIZE) return;
    if (v_used + bytes > VBUF_SIZE || u_used + U_STRIDE > UBUF_SIZE) submit();
    begin_pass();
    memcpy((uint8_t *)vbuf.contents + v_used, v, bytes);
    memcpy((uint8_t *)ubuf.contents + u_used, u, sizeof *u);
    [enc setRenderPipelineState:pipeline(s)];
    [enc setDepthStencilState:depth_states[s->depth_test][s->depth_func][s->depth_write]];
    [enc setCullMode:s->cull == 1 ? MTLCullModeBack : s->cull == 2 ? MTLCullModeFront : MTLCullModeNone];
    [enc setViewport:(MTLViewport){ s->viewport[0] * scale, s->viewport[1] * scale, s->viewport[2] * scale,
                                    s->viewport[3] * scale, s->viewport[4], s->viewport[5] }];
    [enc setScissorRect:(MTLScissorRect){ (NSUInteger)(x * scale), (NSUInteger)(y * scale), (NSUInteger)(w * scale), (NSUInteger)(h * scale) }];
    [enc setVertexBufferOffset:v_used atIndex:0];
    [enc setFragmentBufferOffset:u_used atIndex:0];
    for (int i = 0; i < 8; i++) {
        if (s->tex[i] < 0) continue;
        id t = s->tex[i] >= 0 && (NSUInteger)s->tex[i] < textures.count ? textures[(NSUInteger)s->tex[i]] : nil;
        [enc setFragmentTexture:t && t != NSNull.null ? t : white atIndex:(NSUInteger)i];
        [enc setFragmentSamplerState:sampler(s->sampler[i]) atIndex:(NSUInteger)i];
    }
    [enc drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:n];
    v_used += (bytes + 15) & ~(size_t)15;
    u_used += U_STRIDE;
} }

struct copy_uniforms { float rect[4], m[16], add[4]; };

int rd_copy(const struct rd_copy *c) { @autoreleasepool {
    int div = c->half ? 2 : 1;
    int tw = (c->w * scale + div - 1) / div, th = (c->h * scale + div - 1) / div;
    id<MTLTexture> t = target(MTLPixelFormatRGBA8Unorm, tw, th, false);
    struct copy_uniforms u;
    u.rect[0] = (float)c->x / RD_EFB_W; u.rect[1] = (float)c->y / RD_EFB_H;
    u.rect[2] = (float)(c->x + c->w) / RD_EFB_W; u.rect[3] = (float)(c->y + c->h) / RD_EFB_H;
    memcpy(u.m, c->matrix, sizeof u.m);
    memcpy(u.add, c->add, sizeof u.add);
    id<MTLRenderCommandEncoder> e = pass_to(t, nil);
    [e setRenderPipelineState:c->depth ? copy_depth : copy_color];
    /* The vertex function reads add.x as the depth, which this pass does not have. */
    struct copy_uniforms vu = u;
    vu.add[0] = 0;
    [e setVertexBytes:&vu length:sizeof vu atIndex:0];
    [e setFragmentBytes:&u length:sizeof u atIndex:0];
    [e setFragmentTexture:c->depth ? efb_depth : efb_color atIndex:0];
    [e setFragmentSamplerState:c->half && !c->depth ? linear : nearest atIndex:0];
    [e drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];
    [e endEncoding];
    return new_handle(t);
} }

void rd_clear(int x, int y, int w, int h, bool color, bool alpha, bool depth, const float rgba[4], float z) { @autoreleasepool {
    if (!clip(&x, &y, &w, &h) || !(color || alpha || depth)) return;
    begin_pass();
    struct copy_uniforms u;
    memset(&u, 0, sizeof u);
    memcpy(u.m, rgba, 4 * sizeof(float));
    u.add[0] = z;
    [enc setRenderPipelineState:clear_pipe[(color ? 1 : 0) | (alpha ? 2 : 0)]];
    [enc setDepthStencilState:depth_states[0][0][depth]];
    [enc setCullMode:MTLCullModeNone];
    [enc setViewport:(MTLViewport){ 0, 0, RD_EFB_W * scale, RD_EFB_H * scale, 0, 1 }];
    [enc setScissorRect:(MTLScissorRect){ (NSUInteger)(x * scale), (NSUInteger)(y * scale), (NSUInteger)(w * scale), (NSUInteger)(h * scale) }];
    [enc setVertexBytes:&u length:sizeof u atIndex:0];
    [enc setFragmentBytes:&u length:sizeof u atIndex:0];
    [enc drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];
    /* The clear replaced buffers 0 of the draw state. */
    [enc setVertexBuffer:vbuf offset:0 atIndex:0];
    [enc setFragmentBuffer:ubuf offset:0 atIndex:0];
} }

/* ---------------------------------------------------------------- output */

static void dump(void) {
    NSUInteger w = front.width, h = front.height;
    NSMutableData *px = [NSMutableData dataWithLength:w * h * 4];
    [front getBytes:px.mutableBytes bytesPerRow:w * 4 fromRegion:MTLRegionMake2D(0, 0, w, h) mipmapLevel:0];
    CGColorSpaceRef cs = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    CGDataProviderRef dp = CGDataProviderCreateWithCFData((__bridge CFDataRef)px);
    CGImageRef img = CGImageCreate(w, h, 8, 32, w * 4, cs, (CGBitmapInfo)kCGImageAlphaNoneSkipLast, dp, NULL, false, kCGRenderingIntentDefault);
    NSString *path = [dump_dir stringByAppendingPathComponent:[NSString stringWithFormat:@"frame_%05llu.png", presented]];
    CGImageDestinationRef dst = CGImageDestinationCreateWithURL((__bridge CFURLRef)[NSURL fileURLWithPath:path], CFSTR("public.png"), 1, NULL);
    if (dst) { CGImageDestinationAddImage(dst, img, NULL); CGImageDestinationFinalize(dst); CFRelease(dst); }
    CGImageRelease(img); CGDataProviderRelease(dp); CGColorSpaceRelease(cs);
}

void rd_present(int x, int y, int w, int h) { @autoreleasepool {
    if (!clip(&x, &y, &w, &h)) return;
    end_pass();
    if (!cb) cb = [queue commandBuffer];
    if (!front || front.width != (NSUInteger)(w * scale) || front.height != (NSUInteger)(h * scale)) {
        MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm
            width:(NSUInteger)(w * scale) height:(NSUInteger)(h * scale) mipmapped:NO];
        d.storageMode = MTLStorageModeShared;
        front = [dev newTextureWithDescriptor:d];
    }
    id<MTLBlitCommandEncoder> blit = [cb blitCommandEncoder];
    [blit copyFromTexture:efb_color sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake((NSUInteger)(x * scale), (NSUInteger)(y * scale), 0)
               sourceSize:MTLSizeMake((NSUInteger)(w * scale), (NSUInteger)(h * scale), 1)
                toTexture:front destinationSlice:0 destinationLevel:0 destinationOrigin:MTLOriginMake(0, 0, 0)];
    [blit endEncoding];
    submit();
    presented++;
    if (dump_dir && presented % (uint64_t)dump_every == 0) dump();

    CAMetalLayer *layer = (__bridge CAMetalLayer *)window_layer();
    id<CAMetalDrawable> drawable = layer ? [layer nextDrawable] : nil;
    if (drawable) {
        id<MTLCommandBuffer> b = [queue commandBuffer];
        MTLRenderPassDescriptor *d = [MTLRenderPassDescriptor new];
        d.colorAttachments[0].texture = drawable.texture;
        d.colorAttachments[0].loadAction = MTLLoadActionClear;
        d.colorAttachments[0].storeAction = MTLStoreActionStore;
        id<MTLRenderCommandEncoder> e = [b renderCommandEncoderWithDescriptor:d];
        /* The picture has the 4:3 shape of the television, whatever its size in pixels. */
        double dw = (double)drawable.texture.width, dh = (double)drawable.texture.height;
        double vw = dw, vh = dw * 3 / 4;
        if (vh > dh) { vh = dh; vw = dh * 4 / 3; }
        struct copy_uniforms u;
        memset(&u, 0, sizeof u);
        [e setViewport:(MTLViewport){ (dw - vw) / 2, (dh - vh) / 2, vw, vh, 0, 1 }];
        [e setRenderPipelineState:blit_screen];
        [e setVertexBytes:&u length:sizeof u atIndex:0];
        [e setFragmentTexture:front atIndex:0];
        [e setFragmentSamplerState:linear atIndex:0];
        [e drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];
        [e endEncoding];
        [b presentDrawable:drawable];
        [b commit];
    }
    for (NSNumber *n in pending_free) { textures[n.unsignedIntegerValue] = NSNull.null; [free_handles addObject:n]; }
    [pending_free removeAllObjects];
} }

uint32_t rd_peek(int x, int y, bool depth) { @autoreleasepool {
    if (x < 0 || y < 0 || x >= RD_EFB_W || y >= RD_EFB_H) return 0;
    submit();
    MTLRegion r = MTLRegionMake2D((NSUInteger)(x * scale), (NSUInteger)(y * scale), 1, 1);
    if (depth) {
        float z = 0;
        [efb_depth getBytes:&z bytesPerRow:4 fromRegion:r mipmapLevel:0];
        return (uint32_t)(fminf(fmaxf(z, 0), 1) * 16777215.0f);
    }
    uint8_t p[4] = { 0 };
    [efb_color getBytes:p bytesPerRow:4 fromRegion:r mipmapLevel:0];
    return (uint32_t)p[3] << 24 | (uint32_t)p[0] << 16 | (uint32_t)p[1] << 8 | p[2];
} }
