#include "lib.h"
/* Quicksort, insertion sort and binary search on signed 32-bit keys. */
#define N 50000
static s32 a[N];
static void isort(s32 *v, int n) {
  for (int i = 1; i < n; i++) { s32 x = v[i]; int j = i - 1; while (j >= 0 && v[j] > x) { v[j + 1] = v[j]; j--; } v[j + 1] = x; }
}
static void qsort_(s32 *v, int lo, int hi) {
  while (hi - lo > 16) {
    s32 p = v[(lo + hi) >> 1]; int i = lo, j = hi;
    while (i <= j) { while (v[i] < p) i++; while (v[j] > p) j--; if (i <= j) { s32 t = v[i]; v[i] = v[j]; v[j] = t; i++; j--; } }
    if (j - lo < hi - i) { qsort_(v, lo, j); lo = i; } else { qsort_(v, i, hi); hi = j; }
  }
  isort(v + lo, hi - lo + 1);
}
static int bsearch_(const s32 *v, int n, s32 k) {
  int lo = 0, hi = n - 1;
  while (lo <= hi) { int m = (lo + hi) >> 1; if (v[m] < k) lo = m + 1; else if (v[m] > k) hi = m - 1; else return m; }
  return -1;
}
int main(void) {
  u32 s = 7, acc = 0;
  for (int r = 0; r < 6 * SCALE; r++) {
    for (int i = 0; i < N; i++) a[i] = (s32)lcg(&s) % 100000;
    qsort_(a, 0, N - 1);
    for (int i = 0; i < N; i += 3) { int f = bsearch_(a, N, (s32)(lcg(&s) % 100000)); acc = acc * 31 + (u32)f; }
    for (int i = 1; i < N; i++) if (a[i - 1] > a[i]) acc ^= 0xdeadbeef;
    acc += (u32)a[r * 97];
  }
  return (int)acc;
}
