/* The renderer (render.m): draws what the graphics processor code asks for with Metal.
 * Coordinates are frame buffer pixels of the console. The renderer scales them to its
 * internal resolution. */
#ifndef RENDER_H
#define RENDER_H

#include "gx.h"

enum { RD_EFB_W = 640, RD_EFB_H = 528 };

/* Blend factors, in the order of the console's source factors. */
enum { RD_ZERO, RD_ONE, RD_DST_COLOR, RD_INV_DST_COLOR, RD_SRC_ALPHA, RD_INV_SRC_ALPHA,
       RD_DST_ALPHA, RD_INV_DST_ALPHA, RD_SRC_COLOR, RD_INV_SRC_COLOR };

struct rd_state {
    int shader;
    int tex[8];                          /* texture handles, -1 for none */
    uint16_t sampler[8];                 /* wrap s (0-1), wrap t (2-3), mag linear (4),
                                            min linear (5), mip: none, nearest, linear (6-7) */
    uint8_t blend, src, dst, subtract;
    uint8_t write_color, write_alpha;
    uint8_t const_alpha;                 /* the shader writes a constant alpha: no alpha blend */
    uint8_t depth_test, depth_func, depth_write;   /* func: the console's compare code */
    uint8_t cull;                        /* 0 none, 1 back, 2 front, 3 all */
    int scissor[4];                      /* x, y, width, height */
    float viewport[6];                   /* x, y, width, height, near, far */
};

void rd_init(int scale, const char *dump_dir, int dump_every);
/* Compile a fragment shader. `body` is the Metal source of the function body. */
int rd_shader(const char *body, bool early_z, bool writes_depth);
int rd_texture(uint32_t w, uint32_t h, uint32_t levels, const uint8_t *rgba);
void rd_texture_free(int handle);
void rd_draw(const struct rd_state *s, const struct vtx *v, uint32_t n, const struct tev_uniforms *u);

/* Copy a rectangle of the frame buffer to a texture: out = matrix * in + add, where
 * `in` is the color, or the depth as three bytes in r, g, b. */
struct rd_copy { int x, y, w, h; bool half, depth; float matrix[16], add[4]; };
int rd_copy(const struct rd_copy *c);
void rd_clear(int x, int y, int w, int h, bool color, bool alpha, bool depth, const float rgba[4], float z);
/* Show a rectangle of the frame buffer as the next picture. */
void rd_present(int x, int y, int w, int h);
uint32_t rd_peek(int x, int y, bool depth);     /* RGBA8, or 24-bit depth */

/* window.m */
/* Run the application with a window. `guest` runs on a second thread. Returns when it
 * ends. */
void window_run(void (*guest)(void), int scale, const char *title);
void *window_layer(void);                        /* the CAMetalLayer, or null */

#endif
