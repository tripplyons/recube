/* The window, the keyboard and the game controllers. The application runs on the main
 * thread, and the guest on a second thread. */
#import <Cocoa/Cocoa.h>
#import <GameController/GameController.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>

#include <pthread.h>

#include "render.h"

static CAMetalLayer *layer;
void *window_layer(void) { return (__bridge void *)layer; }

/* The state that input.c reads. One writer (the main thread), one reader. */
uint8_t window_keys[256];                /* by macOS virtual key code */
struct pad window_pad;                   /* the first game controller, if connected */

static void (*guest_main)(void);

static void *guest_thread(void *arg) {
    (void)arg;
    guest_main();
    /* The guest stopped by itself. Say why before the window goes away. */
    if (!host_quit_asked) dispatch_sync(dispatch_get_main_queue(), ^{
        NSAlert *alert = [NSAlert new];
        alert.alertStyle = NSAlertStyleCritical;
        alert.messageText = @"The game stopped";
        NSString *why = [NSString stringWithFormat:@"Recube could not go on: %s.", host_stop_reason];
        if (host_log_path) why = [why stringByAppendingFormat:@" The report is in %s.", host_log_path];
        alert.informativeText = why;
        [alert runModal];
    });
    exit(0);
}

@interface GameView : NSView
@end

@implementation GameView
- (BOOL)acceptsFirstResponder { return YES; }
- (BOOL)wantsUpdateLayer { return YES; }
- (CALayer *)makeBackingLayer { return layer; }
- (void)keyDown:(NSEvent *)e { if (e.keyCode < 256) window_keys[e.keyCode] = 1; }
- (void)keyUp:(NSEvent *)e { if (e.keyCode < 256) window_keys[e.keyCode] = 0; }
- (void)flagsChanged:(NSEvent *)e { window_keys[56] = (e.modifierFlags & NSEventModifierFlagShift) != 0; }
- (void)setFrameSize:(NSSize)size {
    [super setFrameSize:size];
    layer.drawableSize = [self convertSizeToBacking:size];
}
- (void)viewDidChangeBackingProperties {
    [super viewDidChangeBackingProperties];
    layer.drawableSize = [self convertSizeToBacking:self.bounds.size];
}
@end

@interface AppDelegate : NSObject <NSApplicationDelegate, NSWindowDelegate>
@end

@implementation AppDelegate
- (void)windowWillClose:(NSNotification *)n { host_quit("window closed"); }
- (BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication *)a { return NO; }
- (NSApplicationTerminateReply)applicationShouldTerminate:(NSApplication *)a {
    host_quit("quit");
    return NSTerminateCancel;            /* the guest thread ends the process */
}
/* Copy the first controller's state for input.c. */
- (void)pollControllers:(NSTimer *)t {
    struct pad p = { 0 };
    GCExtendedGamepad *g = nil;
    for (GCController *c in GCController.controllers)
        if (c.extendedGamepad) { g = c.extendedGamepad; break; }
    if (g) {
        p.connected = true;
        p.buttons = (uint16_t)((g.buttonA.pressed ? 0x0100 : 0) | (g.buttonB.pressed ? 0x0200 : 0) |
                               (g.buttonX.pressed ? 0x0400 : 0) | (g.buttonY.pressed ? 0x0800 : 0) |
                               (g.buttonMenu.pressed ? 0x1000 : 0) | (g.rightShoulder.pressed ? 0x0010 : 0) |
                               (g.leftTrigger.value > 0.9f ? 0x0040 : 0) | (g.rightTrigger.value > 0.9f ? 0x0020 : 0) |
                               (g.dpad.up.pressed ? 0x0008 : 0) | (g.dpad.down.pressed ? 0x0004 : 0) |
                               (g.dpad.right.pressed ? 0x0002 : 0) | (g.dpad.left.pressed ? 0x0001 : 0));
        p.sx = (uint8_t)(128 + g.leftThumbstick.xAxis.value * 100);
        p.sy = (uint8_t)(128 + g.leftThumbstick.yAxis.value * 100);
        p.cx = (uint8_t)(128 + g.rightThumbstick.xAxis.value * 100);
        p.cy = (uint8_t)(128 + g.rightThumbstick.yAxis.value * 100);
        p.lt = (uint8_t)(g.leftTrigger.value * 255);
        p.rt = (uint8_t)(g.rightTrigger.value * 255);
    }
    window_pad = p;
}
@end

void window_run(void (*guest)(void), int scale, const char *title) { @autoreleasepool {
    guest_main = guest;
    NSApplication *app = [NSApplication sharedApplication];
    static AppDelegate *delegate;
    delegate = [AppDelegate new];
    app.delegate = delegate;
    [app setActivationPolicy:NSApplicationActivationPolicyRegular];

    NSMenu *bar = [NSMenu new], *menu = [NSMenu new];
    NSMenuItem *item = [NSMenuItem new];
    [bar addItem:item];
    [menu addItemWithTitle:@"Quit" action:@selector(terminate:) keyEquivalent:@"q"];
    item.submenu = menu;
    app.mainMenu = bar;

    layer = [CAMetalLayer layer];
    layer.device = MTLCreateSystemDefaultDevice();
    layer.pixelFormat = MTLPixelFormatBGRA8Unorm;
    layer.framebufferOnly = YES;
    if (scale < 2) scale = 2;
    NSRect frame = NSMakeRect(0, 0, 640 * scale / 2.0, 480 * scale / 2.0);
    NSWindow *window = [[NSWindow alloc] initWithContentRect:frame
        styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable | NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable
        backing:NSBackingStoreBuffered defer:NO];
    GameView *view = [[GameView alloc] initWithFrame:frame];
    view.wantsLayer = YES;
    window.contentView = view;
    window.delegate = delegate;
    window.title = [NSString stringWithCString:title encoding:NSISOLatin1StringEncoding] ?: @"recube";
    window.contentAspectRatio = NSMakeSize(4, 3);
    [window center];
    [window makeKeyAndOrderFront:nil];
    [window makeFirstResponder:view];
    layer.drawableSize = [view convertSizeToBacking:view.bounds.size];
    [app activateIgnoringOtherApps:YES];

    [NSTimer scheduledTimerWithTimeInterval:1.0 / 120 target:delegate selector:@selector(pollControllers:) userInfo:nil repeats:YES];
    pthread_t th;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, 64u << 20);
    pthread_create(&th, &attr, guest_thread, 0);
    [app run];
} }
