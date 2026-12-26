/* lean_ui_wayland_stub.c — non-Linux stand-in for lean_ui_wayland.c (macOS headless builds).
 * Wayland and xkbcommon do not exist there: every entry point fails with an IO error, so the
 * headless (PNG) paths link and run while window paths report "Wayland unavailable". */
#include "lean_ui.h"
#include <unistd.h>

static lean_obj_res no_wl(void) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Wayland is unavailable on this platform")));
}
lean_obj_res lean_ui_wl_connect(lean_obj_arg w) { (void)w; return no_wl(); }
lean_obj_res lean_ui_wl_fd(size_t d, lean_obj_arg w) { (void)d; (void)w; return no_wl(); }
lean_obj_res lean_ui_wl_core_interface(b_lean_obj_arg n, lean_obj_arg w) { (void)n; (void)w; return no_wl(); }
/* Headless runs build interface descriptors without connecting; a null handle is never used. */
lean_obj_res lean_ui_wl_make_interface(b_lean_obj_arg d, lean_obj_arg w) { (void)d; (void)w; return lean_io_result_mk_ok(lean_box_usize(0)); }
lean_obj_res lean_ui_wl_marshal(size_t proxy, uint32_t opcode, size_t iface, uint32_t version,
                                uint32_t flags, uint64_t tag, b_lean_obj_arg sig,
                                b_lean_obj_arg args, b_lean_obj_arg blob, lean_obj_arg w) {
  (void)proxy; (void)opcode; (void)iface; (void)version; (void)flags; (void)tag;
  (void)sig; (void)args; (void)blob; (void)w; return no_wl();
}
lean_obj_res lean_ui_wl_pump(size_t d, lean_obj_arg w) { (void)d; (void)w; return no_wl(); }
lean_obj_res lean_ui_wl_set_tag(size_t p, uint64_t t, lean_obj_arg w) { (void)p; (void)t; (void)w; return no_wl(); }
lean_obj_res lean_ui_xkb_keymap(uint32_t fd, uint32_t size, lean_obj_arg w) {
  (void)size; (void)w; close((int)fd); return no_wl();
}
lean_obj_res lean_ui_xkb_free(size_t s, lean_obj_arg w) { (void)s; (void)w; return lean_io_result_mk_ok(lean_box(0)); }
lean_obj_res lean_ui_xkb_modifiers(size_t s, uint32_t a, uint32_t b, uint32_t c, uint32_t d, lean_obj_arg w) {
  (void)s; (void)a; (void)b; (void)c; (void)d; (void)w; return no_wl();
}
lean_obj_res lean_ui_xkb_key(size_t s, uint32_t k, lean_obj_arg w) { (void)s; (void)k; (void)w; return no_wl(); }
lean_obj_res lean_ui_memfd(uint32_t size, lean_obj_arg w) {
  (void)w; int fd = lean_ui_memfd_cloexec("lean-ui");
  if (fd < 0 || ftruncate(fd, (off_t)size) < 0) { if (fd >= 0) close(fd); return no_wl(); }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}
