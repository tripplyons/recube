#include "lib.h"
/* Bitwise and table CRC-32 over a pseudo-random buffer. */
static u8 buf[65536];
static u32 table[256];
static u32 crc_bits(const u8 *p, int n, u32 c) {
  c = ~c;
  for (int i = 0; i < n; i++) { c ^= p[i]; for (int k = 0; k < 8; k++) c = (c >> 1) ^ (0xEDB88320u & -(c & 1)); }
  return ~c;
}
static u32 crc_table(const u8 *p, int n, u32 c) {
  c = ~c;
  for (int i = 0; i < n; i++) c = table[(c ^ p[i]) & 0xff] ^ (c >> 8);
  return ~c;
}
int main(void) {
  u32 s = 1;
  for (int i = 0; i < 65536; i++) buf[i] = (u8)(lcg(&s) >> 24);
  for (u32 i = 0; i < 256; i++) { u32 c = i; for (int k = 0; k < 8; k++) c = (c >> 1) ^ (0xEDB88320u & -(c & 1)); table[i] = c; }
  u32 acc = 0;
  for (int r = 0; r < 4 * SCALE; r++) { acc = crc_bits(buf, 65536, acc); buf[r & 0xffff] ^= (u8)acc; }
  for (int r = 0; r < 24 * SCALE; r++) { acc = crc_table(buf, 65536, acc); buf[(r * 7) & 0xffff] ^= (u8)acc; }
  return (int)acc;
}
