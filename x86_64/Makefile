AS      := as
LD      := ld
ASFLAGS := --64
LDFLAGS := -static -z noexecstack --gc-sections

BUILD_DIR := build
TARGET    := $(BUILD_DIR)/lean-asm-x86
JIT_LIB   := $(BUILD_DIR)/libjit_bench.so
SRCS      := 00_runtime.s 01_core.s 02_reduce.s 03_checker.s 04_ndjson.s 05_jit.s
JIT_SRCS  := 00_runtime.s 01_core.s 02_reduce.s 03_checker.s 04_ndjson.s 05_jit.s gold_bench.s
OBJS      := $(patsubst %.s,$(BUILD_DIR)/%.o,$(SRCS))
JIT_OBJS  := $(patsubst %.s,$(BUILD_DIR)/%.o,$(JIT_SRCS))

.PHONY: all clean test bench

all: $(TARGET) $(JIT_LIB)

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(BUILD_DIR)/%.o: %.s | $(BUILD_DIR)
	$(AS) $(ASFLAGS) -o $@ $<

$(TARGET): $(OBJS)
	$(LD) $(LDFLAGS) -o $@ $(OBJS)
	strip -s $@

$(JIT_LIB): $(JIT_OBJS)
	$(LD) -shared -Bsymbolic -z noexecstack -o $@ $(JIT_OBJS)

clean:
	rm -rf $(BUILD_DIR)

test: $(TARGET)
	python3 test_x86.py

bench: $(JIT_LIB)
	python3 bench_jit.py
