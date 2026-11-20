/* Graphics processor state that the gx_*.c files share.
 *
 * The pipeline: gx_fifo.c parses the command stream and keeps the registers.
 * gx_vertex.c decodes the vertices of a draw command, gx_xf.c transforms and lights
 * them on the CPU, and gx_draw.c collects them into batches of triangles with one
 * render state. gx_tev.c writes a fragment shader for each texture environment
 * configuration. gx_tex.c decodes textures. render.m draws the batches with Metal. */
#ifndef GX_H
#define GX_H

#include "host.h"

union word { uint32_t u; float f; };

struct gx_regs {
    uint32_t bp[256];                    /* raster state, texture environment, textures */
    uint32_t tev_color[8], tev_konst[8]; /* the two register sets behind BP 0xE0-0xE7 */
    uint32_t vcd_lo, vcd_hi;             /* vertex descriptor */
    uint32_t vat[3][8];                  /* vertex attribute tables A, B, C */
    uint32_t array_base[16], array_stride[16];
    uint32_t mat_a, mat_b;               /* default matrix indices */
    union word xf[0x1000];               /* matrices and lights */
    union word xr[0x60];                 /* transform registers 0x1000-0x105F */
    uint8_t tmem[0x100000];              /* texture memory: color lookup tables */
};
extern struct gx_regs gx;

/* Transform register numbers, relative to 0x1000. */
enum { XR_CLIP = 0x05, XR_NUMCHAN = 0x09, XR_AMB = 0x0A, XR_MAT = 0x0C, XR_COLOR_CTL = 0x0E,
       XR_ALPHA_CTL = 0x10, XR_DUALTEX = 0x12, XR_MAT_A = 0x18, XR_MAT_B = 0x19,
       XR_VIEWPORT = 0x1A, XR_PROJ = 0x20, XR_NUMTEX = 0x3F, XR_TEX = 0x40, XR_DUAL = 0x50 };

/* BP register numbers. */
enum { BP_GENMODE = 0x00, BP_IND_MTX = 0x06, BP_IND_CMD = 0x10, BP_SCISSOR_TL = 0x20,
       BP_SCISSOR_BR = 0x21, BP_LPSIZE = 0x22, BP_RAS1_SS0 = 0x25, BP_IREF = 0x27,
       BP_TREF = 0x28, BP_SU_SSIZE = 0x30, BP_ZMODE = 0x40, BP_CMODE0 = 0x41,
       BP_CMODE1 = 0x42, BP_ZCOMPARE = 0x43, BP_DONE = 0x45, BP_TOKEN = 0x47,
       BP_TOKEN_INT = 0x48, BP_EFB_TL = 0x49, BP_EFB_WH = 0x4A, BP_COPY_ADDR = 0x4B,
       BP_COPY_STRIDE = 0x4D, BP_COPY_YSCALE = 0x4E, BP_CLEAR_AR = 0x4F,
       BP_CLEAR_GB = 0x50, BP_CLEAR_Z = 0x51, BP_COPY = 0x52, BP_SCISSOR_OFF = 0x59,
       BP_TLUT_ADDR = 0x64, BP_TLUT_LOAD = 0x65, BP_TEV_COLOR = 0xC0, BP_TEV_REG = 0xE0,
       BP_FOG_RANGE = 0xE8, BP_FOG0 = 0xEE, BP_FOG3 = 0xF1, BP_FOG_COLOR = 0xF2,
       BP_ALPHA = 0xF3, BP_ZTEX_BIAS = 0xF4, BP_ZTEX = 0xF5, BP_KSEL = 0xF6, BP_MASK = 0xFE };

/* The per-texture registers of texture map `i`: mode0, mode1, image0, tlut and image3
 * are 0, 4, 8, 0x18 and 0x14 above this. */
static inline int bp_tex(int i) { return (i < 4 ? 0x80 : 0xA0) + (i & 3); }

/* A vertex after transform and lighting, as the vertex shader receives it. */
struct vtx {
    float pos[4];                        /* clip coordinates, z in 0..w */
    uint8_t col[2][4];
    float tex[8][3];
};

/* A decoded vertex before transform. */
struct raw_vtx {
    float pos[3], nrm[9], tex[8][2];
    uint8_t col[2][4];
    uint8_t pmtx, tmtx[8];               /* matrix indices */
    uint8_t has_col;                     /* bit i: the vertex has color i */
};

/* gx_fifo.c */
void gx_fifo_data(const uint8_t *p, uint32_t len);

/* gx_vertex.c */
struct loader;
/* Size in bytes of one vertex in attribute table `vat` with the current descriptor. */
uint32_t gx_vertex_size(int vat);
/* Decode `n` vertices at `p`, transform them, and hand them to gx_draw. */
void gx_draw_command(int prim, int vat, uint32_t n, const uint8_t *p);

/* gx_xf.c */
void gx_xf_begin(void);                  /* read the transform state for a draw command */
void gx_transform(const struct raw_vtx *in, struct vtx *out);

/* gx_draw.c */
void gx_draw_init(void);
/* Add primitives. `prim` is the command's primitive type, 0 (quads) to 7 (points). */
void gx_draw_prims(int prim, const struct vtx *v, uint32_t n);
void gx_draw_flush(void);
void gx_state_changed(void);             /* a register that the render state depends on */
void gx_bp_copy(void);                   /* BP register 0x52: copy out of the frame buffer */
uint32_t gx_peek_z(uint32_t x, uint32_t y);
uint32_t gx_peek_color(uint32_t x, uint32_t y);

/* gx_tev.c */
/* The handle of the fragment shader for the current registers, and the set of texture
 * maps that it samples. */
int gx_tev_shader(uint32_t *maps);
/* The uniform values that the shaders read. */
struct tev_uniforms {
    int32_t color[4][4];                 /* PREV, C0, C1, C2 */
    int32_t konst[4][4];
    int32_t alpha_ref[2], dst_alpha, ztex_bias;
    int32_t ind_mtx[3][8];               /* two rows of three, then the shift */
    int32_t fog_color[4];
    float fog_a, fog_c; int32_t fog_b_mag, fog_b_shift;
    float su_scale[8][2];                /* texture coordinate scale */
    float tex_size[8][2];                /* size of the texture on each map, in texels */
    int32_t ztex_mul[4];
    float efb_scale, pad_[3];
};
void gx_tev_uniforms(struct tev_uniforms *u);

/* gx_tex.c */
/* The render handle and size for the texture that map `i` selects. */
int gx_texture(int i, float size[2]);
void gx_load_tlut(void);
void gx_tex_touch(int map);              /* the registers or the data of a map changed */
/* Declare that the frame buffer copy `handle` now is the texture at `addr`. */
void gx_tex_copy(uint32_t addr, int handle, uint32_t w, uint32_t h, uint32_t format);
void gx_tex_frame(void);                 /* once per frame: drop textures not used lately */
/* Decode a texture to RGBA8. `tlut` is the lookup table for the indexed formats. */
void gx_decode_texture(uint8_t *rgba, const uint8_t *src, uint32_t w, uint32_t h, uint32_t format,
                       const uint8_t *tlut, uint32_t tlut_format);
uint32_t gx_texture_bytes(uint32_t w, uint32_t h, uint32_t format);

#endif
