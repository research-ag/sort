# Sort changelog

## 0.0.4

- Fixed `bucketSort` becoming quadratic on inputs with many large buckets of equal keys: each such bucket copied the whole parent range instead of only itself. Output was already correct.
- Fixed module docs: all three sorts are stable.

## 0.0.3

- Bumped `core` dependency from `2.5.0` to `2.6.2`
- Replaced deprecated `Nat32.fromNat` with `Nat.toNat32` and `.vals()` with `.values()`
- Benchmarks: +8–18% instructions and 2× allocation on large inputs, due to the compiler switch to the 64-bit heap.

## 0.0.2

- Added comprehensive doc strings
- Bumped `core` dependency to `2.5.0`
- Fixed compiler warnings

## 0.0.1

- Initial version for `VarArray` and `Nat32` keys
- `bucketSort`
- `radixSort`
- `mergeSort`
