# Zero-Python build & run Makefile for lean-asm (pure WAT -> Wasm -> AOT)
WASM_TOOLS ?= ./corpora/wasm-tools
WASMTIME   ?= ./corpora/wasmtime
BUILD_DIR  := build

WAT_CORE := \
	wat/00_header.wat \
	wat/01_core.wat \
	wat/02_reduce.wat \
	wat/03_checker.wat \
	wat/04_io.wat \
	wat/05_ndjson.wat \
	wat/07_nbe.wat \
	wat/08_vm.wat

.PHONY: all wasi aot clean test-wasi

all: aot

$(BUILD_DIR):
	@mkdir -p $(BUILD_DIR)

$(BUILD_DIR)/lean_kernel_wasi.wat: $(WAT_CORE) wat/06_wasi.wat | $(BUILD_DIR)
	@{ \
	  echo '(module'; \
	  echo '  (import "wasi_snapshot_preview1" "fd_read" (func $$wasi_fd_read (param i32 i32 i32 i32) (result i32)))'; \
	  echo '  (import "wasi_snapshot_preview1" "fd_write" (func $$wasi_fd_write (param i32 i32 i32 i32) (result i32)))'; \
	  echo '  (import "wasi_snapshot_preview1" "clock_time_get" (func $$wasi_clock_time_get (param i32 i64 i32) (result i32)))'; \
	  echo '  (import "wasi_snapshot_preview1" "proc_exit" (func $$wasi_proc_exit (param i32)))'; \
	  cat $(WAT_CORE) wat/06_wasi.wat; \
	  echo ')'; \
	} > $@

$(BUILD_DIR)/lean_kernel_wasi.wasm: $(BUILD_DIR)/lean_kernel_wasi.wat
	$(WASM_TOOLS) parse $< -o $@
	$(WASM_TOOLS) validate $@

$(BUILD_DIR)/lean_kernel_wasi.cwasm: $(BUILD_DIR)/lean_kernel_wasi.wasm
	$(WASMTIME) compile $< -o $@

wasi: $(BUILD_DIR)/lean_kernel_wasi.wasm

aot: $(BUILD_DIR)/lean_kernel_wasi.cwasm

test-wasi: aot
	$(WASMTIME) run --allow-precompiled $(BUILD_DIR)/lean_kernel_wasi.cwasm < corpora/Init.Prelude.ndjson
	$(WASMTIME) run --allow-precompiled $(BUILD_DIR)/lean_kernel_wasi.cwasm < corpora/Init.Core.ndjson

clean:
	rm -rf $(BUILD_DIR)
