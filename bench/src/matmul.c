#include "lib.h"
/* Integer matrix multiply with mixed shifts, signed products and division. */
#define M 64
static s32 A[M][M], B[M][M], C[M][M];
int main(void) {
  u32 s = 3, acc = 0;
  for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) { A[i][j] = (s32)(lcg(&s) >> 20) - 2048; B[i][j] = (s32)(lcg(&s) >> 22) - 512; }
  for (int r = 0; r < 12 * SCALE; r++) {
    for (int i = 0; i < M; i++)
      for (int j = 0; j < M; j++) {
        s32 t = 0;
        for (int k = 0; k < M; k++) t += A[i][k] * B[k][j];
        C[i][j] = t;
      }
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) { A[i][j] = (C[i][j] >> 9) / (1 + (j & 7)); acc = acc * 33 ^ (u32)C[i][j]; }
  }
  return (int)acc;
}
