/* Controller input for port 1: a game controller, the keyboard, or a script.
 *
 * Keyboard: arrow keys move the stick (hold shift to walk), I J K L move the C stick,
 * X = A, Z = B, C = X, S = Y, D = Z, Q = L, W = R, Return = Start, T F G H = the
 * directional pad.
 *
 * A script (--script FILE) holds lines "FIRST LAST BUTTONS [SX SY]": from frame FIRST
 * to frame LAST, hold the buttons (letters from "ABXYZLRS" and "UDEW" for the pad, or
 * "-") and the stick position (-100 to 100 each). */
#include "host.h"

#include <stdlib.h>
#include <string.h>

extern uint8_t window_keys[256];
extern struct pad window_pad;

struct step { uint64_t first, last; uint16_t buttons; int sx, sy; };
static struct step *script;
static int script_n;

static uint16_t button_bits(const char *s) {
    static const char names[] = "ABXYZLRSUDEW";
    static const uint16_t bits[] = { 0x0100, 0x0200, 0x0400, 0x0800, 0x0010, 0x0040, 0x0020, 0x1000, 0x0008, 0x0004, 0x0002, 0x0001 };
    uint16_t b = 0;
    for (; *s; s++) {
        const char *p = strchr(names, *s);
        if (p && *s) b |= bits[p - names];
    }
    return b;
}

bool input_script(const char *path) {
    FILE *f = fopen(path, "r");
    char line[256], buttons[64];
    if (!f) return false;
    while (fgets(line, sizeof line, f)) {
        struct step s = { 0 };
        unsigned long long a, b;
        if (line[0] == '#' || sscanf(line, "%llu %llu %63s %d %d", &a, &b, buttons, &s.sx, &s.sy) < 3) continue;
        s.first = a; s.last = b; s.buttons = button_bits(buttons);
        script = realloc(script, (size_t)(script_n + 1) * sizeof *script);
        script[script_n++] = s;
    }
    fclose(f);
    return true;
}

static uint8_t axis(int v) { v = v < -100 ? -100 : v > 100 ? 100 : v; return (uint8_t)(128 + v); }

void input_update(void) {
    const uint8_t *k = window_keys;
    struct pad p = { .connected = true, .sx = 128, .sy = 128, .cx = 128, .cy = 128 };
    if (window_pad.connected) p = window_pad;

    int reach = k[56] ? 40 : 100;
    int sx = (k[124] ? reach : 0) - (k[123] ? reach : 0), sy = (k[126] ? reach : 0) - (k[125] ? reach : 0);
    int cx = (k[37] ? 100 : 0) - (k[38] ? 100 : 0), cy = (k[34] ? 100 : 0) - (k[40] ? 100 : 0);
    if (sx || sy) { p.sx = axis(sx); p.sy = axis(sy); }
    if (cx || cy) { p.cx = axis(cx); p.cy = axis(cy); }
    p.buttons |= (uint16_t)((k[7] ? 0x0100 : 0) | (k[6] ? 0x0200 : 0) | (k[8] ? 0x0400 : 0) | (k[1] ? 0x0800 : 0) |
                            (k[2] ? 0x0010 : 0) | (k[12] ? 0x0040 : 0) | (k[13] ? 0x0020 : 0) | (k[36] ? 0x1000 : 0) |
                            (k[17] ? 0x0008 : 0) | (k[5] ? 0x0004 : 0) | (k[4] ? 0x0002 : 0) | (k[3] ? 0x0001 : 0));
    for (int i = 0; i < script_n; i++) {
        if (host_frames < script[i].first || host_frames > script[i].last) continue;
        p.buttons |= script[i].buttons;
        if (script[i].sx || script[i].sy) { p.sx = axis(script[i].sx); p.sy = axis(script[i].sy); }
    }
    if (p.buttons & 0x0040) p.lt = 255;
    if (p.buttons & 0x0020) p.rt = 255;
    p.rumble = pads[0].rumble;
    pads[0] = p;
}
