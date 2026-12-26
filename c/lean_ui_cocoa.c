/* lean_ui_cocoa.c — macOS window bridge: AppKit through the Objective-C runtime, from C.
 *
 * Call bridge only: it opens one NSWindow, dequeues NSEvents and copies their raw fields into
 * records (lean_ui.h documents the layout), and shows a premultiplied RGBA framebuffer as the
 * content view's layer contents. Lean turns the records into LeanUI events.
 * On other platforms every entry point fails with an IO error. */
#include "lean_ui.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static lean_obj_res cocoa_err(const char *m) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(m)));
}

#ifdef __APPLE__
#include <CoreGraphics/CoreGraphics.h>
#include <objc/message.h>
#include <objc/runtime.h>

/* AppKit runs only on the process's main thread, and Lean starts `main` on a new thread unless
 * LEAN_MAIN_USE_THREAD=0 (read by lean_run_main after static initialisers). Keep Lean's `main`
 * on the main thread; an explicit setting from the environment wins. */
__attribute__((constructor)) static void lean_ui_cocoa_main_thread(void) { setenv("LEAN_MAIN_USE_THREAD", "0", 0); }

typedef id (*msg_id)(id, SEL, ...);
#define MSG ((msg_id)objc_msgSend)
#define CLS(n) ((id)objc_getClass(n))
#define SELN(n) sel_registerName(n)
typedef struct { double x, y, w, h; } LuiRect;
typedef struct { double x, y; } LuiPoint;

static LuiRect msg_rect(id o, const char *s) {
#if defined(__x86_64__)
  LuiRect r; ((void (*)(LuiRect *, id, SEL))objc_msgSend_stret)(&r, o, SELN(s)); return r;
#else
  return ((LuiRect (*)(id, SEL))objc_msgSend)(o, SELN(s));
#endif
}
static double msg_f64(id o, const char *s) { return ((double (*)(id, SEL))objc_msgSend)(o, SELN(s)); }
static long msg_long(id o, const char *s) { return ((long (*)(id, SEL))objc_msgSend)(o, SELN(s)); }
static void msg_bool(id o, const char *s, BOOL v) { ((void (*)(id, SEL, BOOL))objc_msgSend)(o, SELN(s), v); }
static id nsstr(const char *s) { return MSG(CLS("NSString"), SELN("stringWithUTF8String:"), s); }

static BOOL yes_imp(id self, SEL cmd) { (void)self; (void)cmd; return YES; }
static BOOL yes_imp1(id self, SEL cmd, id e) { (void)self; (void)cmd; (void)e; return YES; }
/* Keys are read from the event queue; the view swallows them so AppKit does not beep. */
static void swallow_imp(id self, SEL cmd, id e) { (void)self; (void)cmd; (void)e; }

static Class view_class(void) {
  static Class c = Nil;
  if (c) return c;
  c = objc_allocateClassPair(objc_getClass("NSView"), "LeanUIContentView", 0);
  class_addMethod(c, SELN("acceptsFirstResponder"), (IMP)yes_imp, "c@:");
  class_addMethod(c, SELN("acceptsFirstMouse:"), (IMP)yes_imp1, "c@:@");
  class_addMethod(c, SELN("keyDown:"), (IMP)swallow_imp, "v@:@");
  class_addMethod(c, SELN("keyUp:"), (IMP)swallow_imp, "v@:@");
  objc_registerClassPair(c);
  return c;
}

/* Open a titled, resizable window of `w`x`h` points. Returns NSWindow*. */
lean_obj_res lean_ui_cocoa_open(b_lean_obj_arg title, uint32_t w, uint32_t h, lean_obj_arg world) {
  (void)world;
  if (!((BOOL (*)(id, SEL))objc_msgSend)(CLS("NSThread"), SELN("isMainThread"))) return cocoa_err("cocoa: windows must be opened on the main thread");
  id app = MSG(CLS("NSApplication"), SELN("sharedApplication"));
  ((void (*)(id, SEL, long))objc_msgSend)(app, SELN("setActivationPolicy:"), 0); /* Regular */
  MSG(app, SELN("finishLaunching"));
  LuiRect r = {0, 0, (double)w, (double)h};
  id win = ((id (*)(id, SEL, LuiRect, unsigned long, unsigned long, BOOL))objc_msgSend)(
      MSG(CLS("NSWindow"), SELN("alloc")), SELN("initWithContentRect:styleMask:backing:defer:"),
      r, 1 | 2 | 4 | 8 /* titled closable miniaturizable resizable */, 2 /* buffered */, NO);
  if (!win) return cocoa_err("cocoa: NSWindow creation failed");
  id view = MSG(MSG((id)view_class(), SELN("alloc")), SELN("init"));
  msg_bool(view, "setWantsLayer:", YES);
  MSG(win, SELN("setContentView:"), view);
  MSG(win, SELN("setTitle:"), nsstr(lean_string_cstr(title)));
  msg_bool(win, "setReleasedWhenClosed:", NO);
  msg_bool(win, "setAcceptsMouseMovedEvents:", YES);
  MSG(win, SELN("center"));
  MSG(win, SELN("makeKeyAndOrderFront:"), nil);
  MSG(win, SELN("makeFirstResponder:"), view);
  msg_bool(app, "activateIgnoringOtherApps:", YES);
  return lean_io_result_mk_ok(lean_box_usize((size_t)win));
}

static uint8_t *g_buf = NULL;
static size_t g_len = 0, g_cap = 0;
static void put(const void *p, size_t n) {
  if (g_len + n > g_cap) {
    size_t c = g_cap ? g_cap * 2 : 4096;
    while (c < g_len + n) c *= 2;
    uint8_t *nb = realloc(g_buf, c); if (!nb) return;
    g_buf = nb; g_cap = c;
  }
  memcpy(g_buf + g_len, p, n); g_len += n;
}
static void put_u32(uint32_t v) { put(&v, 4); }
static void put_i32(double v) { int32_t i = (int32_t)(v * 64.0); put(&i, 4); }

static int is_mouse(long t) { return (t >= 1 && t <= 9) || (t >= 25 && t <= 27); }
static int is_key(long t) { return t == 10 || t == 11; }

/* One record: type flags keyCode button repeat ms phase momentum precise : u32,
 * x y dx dy : i32 (points * 64, y from the top of the content view), len:u32 + UTF-8. */
static void record(id ev, id win, double content_h) {
  long t = msg_long(ev, "type");
  int mouse = is_mouse(t), key = is_key(t), scroll = t == 22;
  if (!mouse && !key && !scroll && t != 12) return;
  if (MSG(ev, SELN("window")) != win) return;
  put_u32((uint32_t)t);
  put_u32((uint32_t)msg_long(ev, "modifierFlags"));
  put_u32(key || t == 12 ? (uint32_t)((unsigned short (*)(id, SEL))objc_msgSend)(ev, SELN("keyCode")) : 0);
  put_u32(mouse ? (uint32_t)msg_long(ev, "buttonNumber") : 0);
  put_u32(key ? (uint32_t)((BOOL (*)(id, SEL))objc_msgSend)(ev, SELN("isARepeat")) : 0);
  put_u32((uint32_t)(uint64_t)(msg_f64(ev, "timestamp") * 1000.0));
  put_u32(scroll ? (uint32_t)msg_long(ev, "phase") : 0);
  put_u32(scroll ? (uint32_t)msg_long(ev, "momentumPhase") : 0);
  put_u32(scroll ? (uint32_t)((BOOL (*)(id, SEL))objc_msgSend)(ev, SELN("hasPreciseScrollingDeltas")) : 0);
  LuiPoint p = {0, 0};
  if (mouse || scroll) p = ((LuiPoint (*)(id, SEL))objc_msgSend)(ev, SELN("locationInWindow"));
  put_i32(p.x); put_i32(content_h - p.y);
  put_i32(scroll ? msg_f64(ev, "scrollingDeltaX") : 0);
  put_i32(scroll ? msg_f64(ev, "scrollingDeltaY") : 0);
  const char *s = key ? (const char *)MSG(MSG(ev, SELN("characters")), SELN("UTF8String")) : NULL;
  uint32_t n = s ? (uint32_t)strlen(s) : 0;
  put_u32(n); if (n) put(s, n);
}

/* Wait up to `timeout_ms` (0xffffffff = forever) for one event, then drain the queue. Returns
 * contentW contentH (points) scale120 isKey isVisible : u32, then records. */
lean_obj_res lean_ui_cocoa_pump(size_t window, uint32_t timeout_ms, lean_obj_arg world) {
  (void)world;
  id win = (id)window, app = MSG(CLS("NSApplication"), SELN("sharedApplication"));
  id pool = MSG(MSG(CLS("NSAutoreleasePool"), SELN("alloc")), SELN("init"));
  id mode = nsstr("kCFRunLoopDefaultMode");
  g_len = 0;
  id until = timeout_ms == 0xffffffffu ? MSG(CLS("NSDate"), SELN("distantFuture"))
      : ((id (*)(id, SEL, double))objc_msgSend)(CLS("NSDate"), SELN("dateWithTimeIntervalSinceNow:"), timeout_ms / 1000.0);
  for (;;) {
    id ev = ((id (*)(id, SEL, unsigned long long, id, id, BOOL))objc_msgSend)(
        app, SELN("nextEventMatchingMask:untilDate:inMode:dequeue:"), ~0ULL, until, mode, YES);
    if (!ev) break;
    record(ev, win, msg_rect(MSG(win, SELN("contentView")), "frame").h);
    MSG(app, SELN("sendEvent:"), ev);
    until = MSG(CLS("NSDate"), SELN("distantPast"));
  }
  MSG(app, SELN("updateWindows"));
  id layer = MSG(MSG(win, SELN("contentView")), SELN("layer"));
  if (layer) ((void (*)(id, SEL, double))objc_msgSend)(layer, SELN("setContentsScale:"), msg_f64(win, "backingScaleFactor"));
  LuiRect f = msg_rect(MSG(win, SELN("contentView")), "frame");
  uint32_t hdr[5] = {(uint32_t)f.w, (uint32_t)f.h, (uint32_t)(msg_f64(win, "backingScaleFactor") * 120.0 + 0.5),
                     (uint32_t)((BOOL (*)(id, SEL))objc_msgSend)(win, SELN("isKeyWindow")),
                     (uint32_t)((BOOL (*)(id, SEL))objc_msgSend)(win, SELN("isVisible"))};
  lean_obj_res out = lean_alloc_sarray(1, 20 + g_len, 20 + g_len);
  memcpy(lean_sarray_cptr(out), hdr, 20);
  if (g_len) memcpy(lean_sarray_cptr(out) + 20, g_buf, g_len);
  MSG(pool, SELN("drain"));
  return lean_io_result_mk_ok(out);
}

/* Show `w`x`h` premultiplied RGBA8 pixels (copied) as the content view's layer contents. */
lean_obj_res lean_ui_cocoa_present(size_t window, b_lean_obj_arg fb, uint32_t w, uint32_t h, lean_obj_arg world) {
  (void)world;
  if ((size_t)w * h * 4 != lean_sarray_size(fb)) return cocoa_err("cocoa_present: framebuffer size mismatch");
  id win = (id)window, layer = MSG(MSG(win, SELN("contentView")), SELN("layer"));
  if (!layer) return cocoa_err("cocoa_present: content view has no layer");
  CFDataRef data = CFDataCreate(NULL, lean_sarray_cptr(fb), (CFIndex)lean_sarray_size(fb));
  CGDataProviderRef prov = CGDataProviderCreateWithCFData(data);
  CGColorSpaceRef cs = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
  CGImageRef img = CGImageCreate(w, h, 8, 32, (size_t)w * 4, cs, (CGBitmapInfo)kCGImageAlphaPremultipliedLast,
                                 prov, NULL, false, kCGRenderingIntentDefault);
  ((void (*)(id, SEL, double))objc_msgSend)(layer, SELN("setContentsScale:"), msg_f64(win, "backingScaleFactor"));
  MSG(CLS("CATransaction"), SELN("begin")); /* no implicit cross-fade on a hosted layer */
  msg_bool(CLS("CATransaction"), "setDisableActions:", YES);
  MSG(layer, SELN("setContents:"), (id)img);
  MSG(CLS("CATransaction"), SELN("commit"));
  CGImageRelease(img); CGColorSpaceRelease(cs); CGDataProviderRelease(prov); CFRelease(data);
  return lean_io_result_mk_ok(lean_box(0));
}

/* Back the content view with a new CAMetalLayer (metal != 0, for VK_EXT_metal_surface) or a
 * plain CALayer (CPU frames). Returns the layer. */
lean_obj_res lean_ui_cocoa_set_layer(size_t window, uint8_t metal, lean_obj_arg world) {
  (void)world;
  id win = (id)window, view = MSG(win, SELN("contentView"));
  id layer = MSG(CLS(metal ? "CAMetalLayer" : "CALayer"), SELN("layer"));
  if (!layer) return cocoa_err("cocoa_set_layer: CAMetalLayer unavailable");
  ((void (*)(id, SEL, double))objc_msgSend)(layer, SELN("setContentsScale:"), msg_f64(win, "backingScaleFactor"));
  MSG(view, SELN("setLayer:"), layer);
  msg_bool(view, "setWantsLayer:", YES);
  return lean_io_result_mk_ok(lean_box_usize((size_t)layer));
}

lean_obj_res lean_ui_cocoa_close(size_t window, lean_obj_arg world) {
  (void)world;
  if (window) { MSG((id)window, SELN("orderOut:"), nil); MSG((id)window, SELN("close")); }
  return lean_io_result_mk_ok(lean_box(0));
}
#else
lean_obj_res lean_ui_cocoa_open(b_lean_obj_arg t, uint32_t w, uint32_t h, lean_obj_arg world) {
  (void)t; (void)w; (void)h; (void)world; return cocoa_err("Cocoa windows exist only on macOS");
}
lean_obj_res lean_ui_cocoa_pump(size_t win, uint32_t ms, lean_obj_arg world) {
  (void)win; (void)ms; (void)world; return cocoa_err("Cocoa windows exist only on macOS");
}
lean_obj_res lean_ui_cocoa_present(size_t win, b_lean_obj_arg fb, uint32_t w, uint32_t h, lean_obj_arg world) {
  (void)win; (void)fb; (void)w; (void)h; (void)world; return cocoa_err("Cocoa windows exist only on macOS");
}
lean_obj_res lean_ui_cocoa_set_layer(size_t win, uint8_t metal, lean_obj_arg world) {
  (void)win; (void)metal; (void)world; return cocoa_err("Cocoa windows exist only on macOS");
}
lean_obj_res lean_ui_cocoa_close(size_t win, lean_obj_arg world) {
  (void)win; (void)world; return lean_io_result_mk_ok(lean_box(0));
}
#endif
