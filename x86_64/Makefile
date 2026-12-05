AS      := as
LD      := ld
ASFLAGS := --64
LDFLAGS := -static -z noexecstack --gc-sections

BUILD_DIR := build
TARGET    := $(BUILD_DIR)/lean-asm-x86
SRCS      := 00_runtime.s 01_core.s 02_reduce.s 03_checker.s 04_ndjson.s
OBJS      := $(patsubst %.s,$(BUILD_DIR)/%.o,$(SRCS))

.PHONY: all clean test

all: $(TARGET)

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(BUILD_DIR)/%.o: %.s | $(BUILD_DIR)
	$(AS) $(ASFLAGS) -o $@ $<

$(TARGET): $(OBJS)
	$(LD) $(LDFLAGS) -o $@ $(OBJS)
	strip -s $@

clean:
	rm -rf $(BUILD_DIR)

test: $(TARGET)
	python3 test_x86.py
