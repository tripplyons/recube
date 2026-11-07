#include "lib.h"
/* Sieve, string hashing, a switch-driven state machine and a linked list. */
#define SIEVE 200000
#define NODES 4096
static u8 comp[SIEVE];
static char text[16384];
struct node { struct node *next; u32 key; u32 val; };
static struct node pool[NODES];
static struct node *buckets[256];
static u32 hash(const char *p, int n) { u32 h = 2166136261u; for (int i = 0; i < n; i++) h = (h ^ (u8)p[i]) * 16777619u; return h; }
static u32 machine(const char *p, int n) {
  int st = 0; u32 cnt = 0, num = 0;
  for (int i = 0; i < n; i++) {
    char c = p[i];
    switch (st) {
      case 0: if (c >= '0' && c <= '9') { num = (u32)(c - '0'); st = 1; } else if (c == ' ') st = 0; else st = 2; break;
      case 1: if (c >= '0' && c <= '9') num = num * 10 + (u32)(c - '0'); else { cnt += num; st = c == ' ' ? 0 : 2; } break;
      case 2: if (c == ' ') st = 0; else if (c == '#') st = 3; break;
      case 3: if (c == '\n') st = 0; else cnt ^= (u32)c << (i & 15); break;
      case 4: st = 0; break;
      default: st = 4; break;
    }
  }
  return cnt;
}
int main(void) {
  u32 s = 11, acc = 0;
  for (int r = 0; r < 2 * SCALE; r++) {
    memset(comp, 0, SIEVE);
    u32 primes = 0;
    for (int i = 2; i < SIEVE; i++) if (!comp[i]) { primes++; for (int j = i + i; j < SIEVE; j += i) comp[j] = 1; }
    acc += primes;
  }
  for (int i = 0; i < 16384; i++) { u32 x = lcg(&s) >> 24; text[i] = x < 100 ? (char)('0' + x % 10) : x < 160 ? ' ' : x < 170 ? '#' : x < 180 ? '\n' : (char)('a' + x % 26); }
  for (int r = 0; r < 10 * SCALE; r++) { acc += machine(text, 16384); acc ^= hash(text, 16384); text[r & 16383] ^= 1; }
  for (int r = 0; r < 20 * SCALE; r++) {
    memset(buckets, 0, sizeof buckets);
    for (int i = 0; i < NODES; i++) { u32 k = lcg(&s); struct node *n = &pool[i]; n->key = k; n->val = (u32)i; n->next = buckets[k >> 24]; buckets[k >> 24] = n; }
    for (int b = 0; b < 256; b++) for (struct node *n = buckets[b]; n; n = n->next) acc = acc * 7 + n->val + (n->key & 0xff);
  }
  return (int)acc;
}
