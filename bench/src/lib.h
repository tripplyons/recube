#pragma once
typedef unsigned int u32;
typedef int s32;
typedef unsigned short u16;
typedef unsigned char u8;
static inline u32 lcg(u32 *s) { *s = *s * 1664525u + 1013904223u; return *s; }
void *memset(void *d, int c, unsigned long n);
void *memcpy(void *d, const void *s, unsigned long n);
#ifndef SCALE
#define SCALE 1
#endif
