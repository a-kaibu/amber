// C client for the mathlib workspace component library: reads length-prefixed
// input cases on stdin, calls the exported entries, writes the results as
// little-endian u32s on stdout.  The harness compares every result against
// an independent Python oracle.
#include "amber_mathlib.h"

#include <iostream>
#include <stdexcept>
#include <vector>

static uint32_t read_word() {
  uint32_t word = 0;
  for (unsigned i = 0; i < 4; ++i) {
    int octet = std::cin.get();
    if (octet < 0) throw std::runtime_error("truncated case length");
    word |= uint32_t(octet) << (8 * i);
  }
  return word;
}

static void write_word(uint32_t word) {
  for (unsigned i = 0; i < 4; ++i) std::cout.put(char(word >> (8 * i)));
}

int main() {
  std::vector<uint8_t> input(64);
  for (;;) {
    int first = std::cin.get();
    if (first < 0) break;
    std::cin.unget();
    uint32_t len = read_word();
    if (len > 64) throw std::runtime_error("case length exceeds the contract bound");
    if (len && !std::cin.read(reinterpret_cast<char *>(input.data()), len)) {
      throw std::runtime_error("truncated case input");
    }
    write_word(amber_sum32(input.data(), len));
    write_word(amber_xor32(input.data(), len));
    write_word(amber_sumxor(input.data(), len));
  }
  std::cout.flush();
  return 0;
}
