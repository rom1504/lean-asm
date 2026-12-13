# Zero-Python build & run Makefile for lean-asm (pure WAT -> Wasm -> AOT)
WASM_TOOLS ?= ./corpora/wasm-tools
WASMTIME   ?= ./corpora/wasmtime
WASM2C_WASI ?= ./corpora/wabt_wasi/bin/wasm2c
WASM2C_INC  := ./corpora/wabt/include
WASM2C_RT   := ./corpora/wabt/share/wabt/wasm2c
CC          ?= gcc
NATIVE_CFLAGS ?= -O3 -march=native -flto -fno-strict-aliasing
BUILD_DIR  := build

WAT_CORE := \
	wat/00_header.wat \
	wat/01_core.wat \
	wat/02_reduce.wat \
	wat/03_checker.wat \
	wat/04_io.wat \
	wat/05_ndjson.wat \
	wat/07_nbe.wat \
	wat/08_vm.wat \
	wat/09_par.wat

.PHONY: all wasi verify-wasi aot native x86 clean test-wasi verify gate

x86:
	@if [ -f x86_64/Makefile ]; then $(MAKE) -C x86_64; fi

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

$(BUILD_DIR)/lean_kernel_verify.wat: $(WAT_CORE) wat/06_wasi.wat scripts/build_verify_wat.py | $(BUILD_DIR)
	python3 scripts/build_verify_wat.py -o $@

$(BUILD_DIR)/lean_kernel_verify.wasm: $(BUILD_DIR)/lean_kernel_verify.wat
	$(WASM_TOOLS) parse $< -o $@
	$(WASM_TOOLS) validate $@

verify-wasi: $(BUILD_DIR)/lean_kernel_verify.wasm

aot: $(BUILD_DIR)/lean_kernel_wasi.cwasm

# Give portable WASI wasm2c a 2 MiB shadow stack (default 64 KiB overflows on deeply nested WAT if/else chains)
$(BUILD_DIR)/wasm2c_bigstack.wasm: $(WASM2C_WASI) | $(BUILD_DIR)
	$(WASM_TOOLS) print $< | sed -e 's/(memory (;0;) 12)/(memory (;0;) 44)/' -e 's/i32\.const 778672/i32.const 2875824/g' -e 's/i32\.const 786432/i32.const 2883584/g' | $(WASM_TOOLS) parse - -o $@

$(BUILD_DIR)/lean_kernel_wasi.c $(BUILD_DIR)/lean_kernel_wasi.h: $(BUILD_DIR)/lean_kernel_wasi.wasm $(BUILD_DIR)/wasm2c_bigstack.wasm
	$(WASMTIME) run --dir=. $(BUILD_DIR)/wasm2c_bigstack.wasm $< -o $(BUILD_DIR)/lean_kernel_wasi.c

$(BUILD_DIR)/lean-asm-wasm2c: $(BUILD_DIR)/lean_kernel_wasi.c $(BUILD_DIR)/lean_kernel_wasi.h native/wasi_shim.c
	$(CC) $(NATIVE_CFLAGS) -Inative -I$(WASM2C_INC) -I$(WASM2C_RT) -I$(BUILD_DIR) \
	  $(BUILD_DIR)/lean_kernel_wasi.c \
	  native/wasi_shim.c \
	  $(WASM2C_RT)/wasm-rt-impl.c \
	  $(WASM2C_RT)/wasm-rt-mem-impl.c \
	  -o $@ -lm -lpthread

native: $(BUILD_DIR)/lean-asm-wasm2c

test-wasi: aot
	$(WASMTIME) run --allow-precompiled $(BUILD_DIR)/lean_kernel_wasi.cwasm < corpora/Init.Prelude.ndjson
	$(WASMTIME) run --allow-precompiled $(BUILD_DIR)/lean_kernel_wasi.cwasm < corpora/Init.Core.ndjson

clean:
	rm -rf $(BUILD_DIR)

LAKE ?= $(shell which lake 2>/dev/null || echo $$HOME/.elan/bin/lake)

.PHONY: verify
verify:
	@echo "=== [1/4] Checking build/lean_kernel_wasi.wasm SHA-256 & bytecode sync ==="
	python3 verify/check_sync.py
	@echo "=== [2/4] Checking for zero sorry in verify/ ==="
	@if grep -rn '\bsorry\b' verify/Wasm verify/Kernel.lean verify/Proofs verify/Verify.lean verify/Generated verify/OBLIGATIONS.md; then \
	  echo "ERROR: found 'sorry' in verify/!" >&2; exit 1; \
	fi
	@echo "=== [3/4] Building Lean 4 formal verification proofs & checking axioms (verify/) ==="
	cd verify && $(LAKE) build
	LAKE=$(LAKE) python3 verify/check_axioms.py
	@echo "=== [4/4] Verification coverage & TCB summary ==="
	python3 verify/extract_all.py --stats
	@echo "TCB: extract_all.py, check_sync.py, Wasm32 ByteMem semantics, open hypotheses in verify/OBLIGATIONS.md, wasm2c/gcc/wasmtime."

.PHONY: gate
gate: wasi aot native x86
	@echo "=== [Gate 1/4] Checking SHA-256 & bytecode sync (verify/check_sync.py) ==="
	python3 verify/check_sync.py
	@echo "=== [Gate 2/4] Checking for zero sorry in verify/ ==="
	@if grep -rn --include='*.lean' '\bsorry\b' verify/; then \
	  echo "ERROR: found 'sorry' in verify/!" >&2; exit 1; \
	fi
	@echo "=== [Gate 3/4] Building Lean 4 formal verification suite & auditing axioms ==="
	cd verify && $(LAKE) build
	LAKE=$(LAKE) python3 verify/check_axioms.py
	python3 verify/check_proof_perf.py
	@if grep -rn --include='*.lean' 'set_option maxHeartbeats' verify/; then \
	  echo "ERROR: found 'set_option maxHeartbeats' in verify/!" >&2; exit 1; \
	fi
	@echo "=== [Gate 4/4] Running conformance checks (lean-kernel-arena & 5-way differential) ==="
	python3 -m unittest tests/test_arena.py
	@if [ -f corpora/Init.Prelude.ndjson ] && [ -x build/lean-asm-wasm2c ] && [ -x x86_64/build/lean-asm-x86 ]; then \
	  python3 harness/bench_pure_wasm.py; \
	fi
	@echo "=== GATE PASSED ==="
