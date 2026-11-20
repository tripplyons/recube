/* Recube.app: a window that turns a GameCube disc image into a macOS application.
 *
 * The work is done by tools/gameapp.sh, which is in the bundle's resources with the
 * recube command and the runtime sources (tools/build_app.sh puts them there). This
 * program asks for the disc image and the place for the application, runs the script,
 * and shows its output. With arguments it runs the script in the terminal:
 *   Recube.app/Contents/MacOS/Recube DISC [OUT.app] */
#import <Cocoa/Cocoa.h>
#import <UniformTypeIdentifiers/UniformTypeIdentifiers.h>

#include <unistd.h>

static NSString *resource(NSString *path) {
    return [NSBundle.mainBundle.resourcePath stringByAppendingPathComponent:path];
}

/* Run a command to its end. Returns its exit status and its output. */
static int run(NSString *cmd, NSArray<NSString *> *args, NSString **output) {
    NSTask *task = [NSTask new];
    NSPipe *pipe = [NSPipe pipe];
    task.executableURL = [NSURL fileURLWithPath:cmd];
    task.arguments = args;
    task.standardOutput = pipe;
    task.standardError = pipe;
    if (![task launchAndReturnError:nil]) return -1;
    NSData *data = [pipe.fileHandleForReading readDataToEndOfFile];
    [task waitUntilExit];
    if (output) *output = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding] ?: @"";
    return task.terminationStatus;
}

@class Controller;

/* The area that takes a dropped disc image. */
@interface DropView : NSView
@property (weak) Controller *controller;
@property (nonatomic) BOOL lit;
@end

@interface Controller : NSObject <NSApplicationDelegate, NSWindowDelegate>
@property NSWindow *window;
@property DropView *drop;
@property NSTextField *status;
@property NSProgressIndicator *progress;
@property NSTextView *log;
@property NSButton *choose, *cancel, *reveal, *play;
@property NSTask *task;
@property NSURL *result;
@property BOOL canceled, asking;       /* asking: a file panel is open */
- (void)convert:(NSURL *)disc;
@end

@implementation DropView
- (instancetype)initWithFrame:(NSRect)frame {
    self = [super initWithFrame:frame];
    [self registerForDraggedTypes:@[NSPasteboardTypeFileURL]];
    return self;
}
- (void)setLit:(BOOL)lit { _lit = lit; self.needsDisplay = YES; }
- (void)drawRect:(NSRect)dirty {
    NSBezierPath *path = [NSBezierPath bezierPathWithRoundedRect:NSInsetRect(self.bounds, 2, 2) xRadius:12 yRadius:12];
    if (self.lit) {
        [[NSColor.controlAccentColor colorWithAlphaComponent:0.15] setFill];
        [path fill];
    }
    CGFloat dash[] = { 6, 4 };
    [path setLineDash:dash count:2 phase:0];
    path.lineWidth = 2;
    [(self.lit ? NSColor.controlAccentColor : NSColor.tertiaryLabelColor) setStroke];
    [path stroke];
}
- (NSURL *)file:(id<NSDraggingInfo>)info {
    return [info.draggingPasteboard readObjectsForClasses:@[NSURL.class]
                                                  options:@{ NSPasteboardURLReadingFileURLsOnlyKey: @YES }].firstObject;
}
- (NSDragOperation)draggingEntered:(id<NSDraggingInfo>)info {
    if (self.controller.task || ![self file:info]) return NSDragOperationNone;
    self.lit = YES;
    return NSDragOperationCopy;
}
- (void)draggingExited:(id<NSDraggingInfo>)info { self.lit = NO; }
- (BOOL)performDragOperation:(id<NSDraggingInfo>)info {
    NSURL *url = [self file:info];
    self.lit = NO;
    /* Return to the drag source first. The conversion starts with a panel. */
    if (url) dispatch_async(dispatch_get_main_queue(), ^{ [self.controller convert:url]; });
    return url != nil;
}
@end

@implementation Controller

- (NSButton *)button:(NSString *)title action:(SEL)action {
    NSButton *b = [NSButton buttonWithTitle:title target:self action:action];
    b.hidden = YES;
    return b;
}

- (void)applicationDidFinishLaunching:(NSNotification *)note {
    NSMenu *bar = [NSMenu new], *menu = [NSMenu new];
    NSMenuItem *item = [NSMenuItem new];
    [bar addItem:item];
    [menu addItemWithTitle:@"Quit Recube" action:@selector(terminate:) keyEquivalent:@"q"];
    item.submenu = menu;
    NSApp.mainMenu = bar;

    NSTextField *hint = [NSTextField labelWithString:@"Drop a GameCube disc image here"];
    hint.font = [NSFont systemFontOfSize:17 weight:NSFontWeightMedium];
    NSTextField *formats = [NSTextField labelWithString:@"ISO, GCM, or CISO"];
    formats.textColor = NSColor.secondaryLabelColor;
    self.choose = [self button:@"Choose a Disc Image…" action:@selector(chooseDisc:)];
    self.choose.hidden = NO;
    NSStackView *inner = [NSStackView stackViewWithViews:@[hint, formats, self.choose]];
    inner.orientation = NSUserInterfaceLayoutOrientationVertical;
    inner.spacing = 8;
    self.drop = [[DropView alloc] initWithFrame:NSZeroRect];
    self.drop.controller = self;
    [self.drop addSubview:inner];
    inner.translatesAutoresizingMaskIntoConstraints = NO;

    self.status = [NSTextField wrappingLabelWithString:
        @"Recube recompiles the game for this Mac and builds an application that holds it."];
    self.progress = [NSProgressIndicator new];
    self.progress.indeterminate = YES;
    self.progress.hidden = YES;

    NSScrollView *scroll = [NSTextView scrollableTextView];
    self.log = scroll.documentView;
    self.log.editable = NO;
    self.log.font = [NSFont monospacedSystemFontOfSize:10 weight:NSFontWeightRegular];
    self.log.textColor = NSColor.secondaryLabelColor;
    scroll.borderType = NSBezelBorder;

    self.cancel = [self button:@"Cancel" action:@selector(cancelTask:)];
    self.reveal = [self button:@"Show in Finder" action:@selector(revealResult:)];
    self.play = [self button:@"Play" action:@selector(playResult:)];
    self.play.keyEquivalent = @"\r";
    NSStackView *buttons = [NSStackView stackViewWithViews:@[self.cancel, self.reveal, self.play]];

    NSStackView *stack = [NSStackView stackViewWithViews:@[self.drop, self.status, self.progress, scroll, buttons]];
    stack.orientation = NSUserInterfaceLayoutOrientationVertical;
    stack.alignment = NSLayoutAttributeLeading;
    stack.spacing = 12;
    stack.edgeInsets = NSEdgeInsetsMake(20, 20, 20, 20);
    [NSLayoutConstraint activateConstraints:@[
        [inner.centerXAnchor constraintEqualToAnchor:self.drop.centerXAnchor],
        [inner.centerYAnchor constraintEqualToAnchor:self.drop.centerYAnchor],
        [self.drop.heightAnchor constraintEqualToConstant:150],
        [self.drop.widthAnchor constraintEqualToAnchor:stack.widthAnchor constant:-40],
        [self.status.widthAnchor constraintEqualToAnchor:self.drop.widthAnchor],
        [self.progress.widthAnchor constraintEqualToAnchor:self.drop.widthAnchor],
        [scroll.widthAnchor constraintEqualToAnchor:self.drop.widthAnchor],
        [scroll.heightAnchor constraintGreaterThanOrEqualToConstant:120],
    ]];

    self.window = [[NSWindow alloc] initWithContentRect:NSMakeRect(0, 0, 560, 470)
        styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable | NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable
        backing:NSBackingStoreBuffered defer:NO];
    self.window.title = @"Recube";
    self.window.contentView = stack;
    self.window.contentMinSize = NSMakeSize(460, 420);
    self.window.delegate = self;
    self.window.releasedWhenClosed = NO;
    [self.window center];
    [self.window makeKeyAndOrderFront:nil];
    [NSApp activateIgnoringOtherApps:YES];
}

- (BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication *)app { return YES; }
- (void)applicationWillTerminate:(NSNotification *)note { [self.task terminate]; }
/* A disc image dropped on the application's icon. */
- (void)application:(NSApplication *)app openURLs:(NSArray<NSURL *> *)urls {
    dispatch_async(dispatch_get_main_queue(), ^{ [self convert:urls.firstObject]; });
}

- (void)alert:(NSString *)title text:(NSString *)text {
    NSAlert *alert = [NSAlert new];
    alert.messageText = title;
    alert.informativeText = text;
    [alert beginSheetModalForWindow:self.window completionHandler:nil];
}

- (void)chooseDisc:(id)sender {
    if (self.asking) return;
    NSOpenPanel *panel = [NSOpenPanel openPanel];
    panel.message = @"Choose a GameCube disc image (ISO, GCM, or CISO).";
    /* The file panels are not sheets: a sheet makes the window as large as the panel can get. */
    self.asking = YES;
    [panel beginWithCompletionHandler:^(NSModalResponse r) {
        NSURL *url = panel.URL;
        self.asking = NO;
        if (r == NSModalResponseOK && url) dispatch_async(dispatch_get_main_queue(), ^{ [self convert:url]; });
    }];
}

/* The assembler, the linker and Python come with Apple's command-line developer tools. */
- (BOOL)haveTools {
    if (run(@"/usr/bin/xcode-select", @[@"-p"], nil) == 0) return YES;
    NSAlert *alert = [NSAlert new];
    alert.messageText = @"Recube needs Apple's command-line developer tools";
    alert.informativeText = @"They hold the assembler and the linker that build the game. "
                            @"Install them, then drop the disc image again.";
    [alert addButtonWithTitle:@"Install"];
    [alert addButtonWithTitle:@"Cancel"];
    [alert beginSheetModalForWindow:self.window completionHandler:^(NSModalResponse r) {
        if (r == NSAlertFirstButtonReturn) run(@"/usr/bin/xcode-select", @[@"--install"], nil);
    }];
    return NO;
}

- (void)convert:(NSURL *)disc {
    if (self.task || !disc || self.asking || self.window.attachedSheet || ![self haveTools]) return;
    NSString *info;
    if (run(@"/usr/bin/python3", @[@"-B", resource(@"tools/disc_info.py"), disc.path], &info) != 0) {
        [self alert:@"Recube cannot use this file"
               text:[info stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceAndNewlineCharacterSet]];
        return;
    }
    NSArray<NSString *> *lines = [info componentsSeparatedByString:@"\n"];
    NSString *name = lines.count > 1 && lines[1].length ? lines[1] : lines[0];
    name = [[name stringByReplacingOccurrencesOfString:@"/" withString:@"-"]
                  stringByReplacingOccurrencesOfString:@":" withString:@"-"];

    NSSavePanel *panel = [NSSavePanel savePanel];
    panel.message = @"Where should Recube put the game's application?";
    panel.prompt = @"Build";
    panel.allowedContentTypes = @[UTTypeApplicationBundle];
    panel.nameFieldStringValue = [name stringByAppendingString:@".app"];
    panel.directoryURL = disc.URLByDeletingLastPathComponent;
    self.asking = YES;
    [panel beginWithCompletionHandler:^(NSModalResponse r) {
        NSURL *out = panel.URL;
        self.asking = NO;
        if (r == NSModalResponseOK && out) dispatch_async(dispatch_get_main_queue(), ^{ [self build:disc to:out]; });
    }];
}

- (void)build:(NSURL *)disc to:(NSURL *)out {
    /* The save panel has asked before it gave the name of something that exists. */
    NSError *error;
    if ([NSFileManager.defaultManager fileExistsAtPath:out.path] &&
        ![NSFileManager.defaultManager trashItemAtURL:out resultingItemURL:nil error:&error]) {
        [self alert:@"Recube could not move the old application to the Trash" text:error.localizedDescription];
        return;
    }
    self.result = out;
    self.canceled = NO;
    self.log.string = @"";
    self.status.stringValue = @"Starting";
    self.choose.enabled = NO;
    self.reveal.hidden = self.play.hidden = YES;
    self.cancel.hidden = self.progress.hidden = NO;
    [self.progress startAnimation:nil];

    NSTask *task = [NSTask new];
    NSPipe *pipe = [NSPipe pipe];
    task.executableURL = [NSURL fileURLWithPath:@"/bin/sh"];
    task.arguments = @[resource(@"tools/gameapp.sh"), disc.path, out.path];
    task.standardOutput = pipe;
    task.standardError = pipe;
    pipe.fileHandleForReading.readabilityHandler = ^(NSFileHandle *h) {
        NSData *data = h.availableData;
        if (!data.length) { h.readabilityHandler = nil; return; }
        NSString *text = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding]
                             ?: [[NSString alloc] initWithData:data encoding:NSISOLatin1StringEncoding];
        dispatch_async(dispatch_get_main_queue(), ^{ [self output:text]; });
    };
    task.terminationHandler = ^(NSTask *t) {
        dispatch_async(dispatch_get_main_queue(), ^{ [self finished:t.terminationStatus]; });
    };
    NSError *launch;
    if (![task launchAndReturnError:&launch]) {
        [self finished:-1];
        [self alert:@"Recube could not start the build" text:launch.localizedDescription];
        return;
    }
    self.task = task;
}

- (void)output:(NSString *)text {
    [self.log.textStorage appendAttributedString:[[NSAttributedString alloc] initWithString:text attributes:@{
        NSFontAttributeName: self.log.font, NSForegroundColorAttributeName: NSColor.secondaryLabelColor }]];
    [self.log scrollToEndOfDocument:nil];
    for (NSString *line in [text componentsSeparatedByString:@"\n"])
        if ([line hasPrefix:@"==> "] && self.task) self.status.stringValue = [line substringFromIndex:4];
}

- (void)finished:(int)status {
    self.task = nil;
    [self.progress stopAnimation:nil];
    self.progress.hidden = self.cancel.hidden = YES;
    self.choose.enabled = YES;
    if (status == 0) {
        self.status.stringValue = [NSString stringWithFormat:@"Built %@.", self.result.lastPathComponent];
        self.reveal.hidden = self.play.hidden = NO;
    } else if (self.canceled) {
        self.status.stringValue = @"Canceled.";
    } else {
        self.status.stringValue = @"The build failed. The text below says why.";
    }
    [NSApp requestUserAttention:NSInformationalRequest];
}

- (void)cancelTask:(id)sender { self.canceled = YES; [self.task terminate]; }
- (void)revealResult:(id)sender { [NSWorkspace.sharedWorkspace activateFileViewerSelectingURLs:@[self.result]]; }
- (void)playResult:(id)sender {
    [NSWorkspace.sharedWorkspace openApplicationAtURL:self.result
        configuration:[NSWorkspaceOpenConfiguration configuration] completionHandler:nil];
}
@end

int main(int argc, char **argv) { @autoreleasepool {
    /* With a disc image as an argument, run the script in the terminal. */
    if (argc > 1 && (argv[1][0] != '-' || !strcmp(argv[1], "--work"))) {
        const char *script = resource(@"tools/gameapp.sh").fileSystemRepresentation;
        char **args = calloc((size_t)argc + 2, sizeof *args);
        args[0] = "sh";
        args[1] = (char *)script;
        for (int i = 1; i < argc; i++) args[i + 1] = argv[i];
        execv("/bin/sh", args);
        perror("/bin/sh");
        return 1;
    }
    NSApplication *app = [NSApplication sharedApplication];
    static Controller *controller;
    controller = [Controller new];
    app.delegate = controller;
    [app run];
    return 0;
} }
