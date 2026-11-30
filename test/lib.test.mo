import Array "mo:core/Array";
import Int "mo:core/Int";
import Nat "mo:core/Nat";
import Nat32 "mo:core/Nat32";
import Nat64 "mo:core/Nat64";
import Random "mo:core/Random";
import Runtime "mo:core/Runtime";
import Sort "../src/Nat32Key";
import VarArray "mo:core/VarArray";

import { bucketSort } "../src/private/bucket";
import { withStepsRadix } "../src/private/radix";
import { insertionSortSmall; insertionSortSmallMove } "../src/private/insertion";
import { mergeSort16 } "../src/private/merge16";

// Elements are (key, original index) pairs and the result is compared with the
// stable `sortInPlace`, so these checks also verify that the sorts are stable.
func testOnArray(array : [var (Nat32, Nat)], f : [var (Nat32, Nat)] -> ()) {
  let a = array.clone();
  let b = array.clone();

  f(a);
  b.sortInPlace(func(x, y) = Nat32.compare(x.0, y.0));

  for (i in a.keys()) {
    if (a[i] != b[i]) {
      Runtime.trap("Sorting failed " # debug_show a # " " # debug_show b);
    };
  };
};

func key(value : (Nat32, Nat)) : Nat32 = value.0;

func testSort(n : Nat, mod : Nat64, sort : ([var (Nat32, Nat)], Nat32) -> ()) {
  let rng : Random.Random = Random.seed(0x5f5f5f5f5f5f5f5f);

  let a = VarArray.tabulate<(Nat32, Nat)>(n, func(i) = (rng.nat64Range(0, mod).toNat32(), i));
  var max : Nat32 = 0;
  for (x in a.values()) max := Nat32.max(max, x.0);
  let b = a.clone();

  sort(a, max);
  b.sortInPlace(func(x, y) = Nat32.compare(x.0, y.0));

  for (i in Nat.range(0, n)) {
    if (a[i] != b[i]) {
      Runtime.trap("n = " # debug_show n # " mod = " # debug_show mod # " mismatch in index = " # debug_show i);
    };
  };
};

func testMergeSort16(n : Nat) {
  let buffer = VarArray.repeat<(Nat32, Nat)>((0, 0), n / 2);
  testSort(
    n,
    2 ** 32,
    func(array, _) {
      mergeSort16(
        array,
        buffer,
        func(x, _) = x,
        0 : Nat32,
        n.toNat32(),
        false,
      );
    },
  );
  let bufferLong = VarArray.repeat<(Nat32, Nat)>((0, 0), n);
  testSort(
    n,
    2 ** 32,
    func(array, _) {
      mergeSort16(
        array,
        bufferLong,
        func(x, _) = x,
        0 : Nat32,
        n.toNat32(),
        true,
      );
      for (i in array.keys()) array[i] := bufferLong[i];
    },
  );
};

func next_permutation(p : [var Nat32]) : Bool {
  let n = p.size();

  func swap(i : Nat, j : Nat) {
    let x = p[i];
    p[i] := p[j];
    p[j] := x;
  };

  func reverse(from : Nat, to : Nat) {
    var a = from;
    var b = to;
    while (a < b) {
      swap(a, b);
      a += 1;
      b -= 1;
    };
  };

  var point : ?Nat = null;
  var i : Int = n - 2;
  label l while (i >= 0) {
    if (p[Int.abs(i)] < p[Int.abs(i + 1)]) {
      point := ?Int.abs(i);
      break l;
    };
    i -= 1;
  };
  switch (point) {
    case (null) {
      return false;
    };
    case (?x) {
      var i : Int = n - 1;
      label l while (i > x) {
        if (p[Int.abs(i)] > p[x]) {
          break l;
        };
        i -= 1;
      };
      swap(Int.abs(i), x);
      reverse(x + 1, n - 1);
    };
  };
  true;
};

func testInsertionSortSmall(n : Nat) {
  let p = VarArray.tabulate<Nat32>(n, func i = i.toNat32());
  let id = Array.tabulate<Nat32>(n, func i = i.toNat32());
  loop {
    do {
      let pp = p.clone();
      insertionSortSmall(pp, pp, func x = x, 0 : Nat32, n.toNat32());
      if (pp.toArray() != id) Runtime.trap(debug_show pp);
    };
  } while (next_permutation(p));
};

func testInsertionSortSmallMove(n : Nat) {
  let offset = 3;
  let p = VarArray.tabulate<Nat32>(n, func i = i.toNat32());
  let id = Array.tabulate<Nat32>(n, func i = i.toNat32());
  loop {
    do {
      let dest = VarArray.repeat<Nat32>(99, n + offset);
      insertionSortSmallMove(p, dest, func x = x, 0 : Nat32, n.toNat32(), offset.toNat32());
      for (i in Nat.range(0, offset)) if (dest[i] != 99) Runtime.trap(debug_show dest);
      if (dest.sliceToArray(offset, n + offset) != id) Runtime.trap(debug_show dest);
    };
  } while (next_permutation(p));
};

func tests() {
  for (n in Nat.range(3, 9)) {
    testInsertionSortSmall(n);
  };

  for (n in Nat.range(1, 9)) {
    testInsertionSortSmallMove(n);
  };

  for (n in Nat.range(9, 17)) {
    testMergeSort16(n);
  };

  let ns = [
    1,
    2,
    3,
    4,
    8,
    10,
    12,
    16,
    100,
    1000,
    5000,
  ];
  let fs : [Nat32 -> Nat32] = [
    func n = 1,
    func n = 2,
  ];
  let mods : [Nat64] = [
    16,
    100,
    2 ** 32,
  ];
  let radixBits : [Nat32] = [1, 2, 3, 16];

  for (f in fs.values()) {
    for (mod in mods.values()) {
      for (n in ns.values()) if (n <= 1000) {
        testSort(n, mod, func(a, max) = bucketSort(a, func(x, y) = x, ?max, f));
      };
    };
  };

  for (radixBit in radixBits.values()) {
    for (mod in mods.values()) {
      for (n in ns.values()) if (n <= 1000) {
        testSort(
          n,
          mod,
          func(a, max) {
            let bits = 32 - Nat32.bitcountLeadingZero(max);
            let steps = (bits + radixBit - 1) / radixBit;
            withStepsRadix(a, func(x, y) = x, bits, steps, radixBit);
          },
        );
      };
    };
  };

  for (n in ns.values()) {
    for (mod in mods.values()) {
      testSort(n, mod, func(a, max) = a.radixSort(#max max));
      testSort(n, mod, func(a, max) = a.bucketSort(#max max));
    };
  };

  for (n in ns.values()) {
    testSort(n, 2 ** 32, func(a, max) = a.mergeSort());
  };

  // #default settings and all-zero keys (max = 0) on all sizes
  let edgeMods : [Nat64] = [1, 16, 2 ** 32];
  for (n in ns.values()) {
    for (mod in edgeMods.values()) {
      testSort(n, mod, func(a, _) = a.radixSort(#default));
      testSort(n, mod, func(a, _) = a.bucketSort(#default));
      testSort(n, mod, func(a, max) = a.radixSort(#max max));
      testSort(n, mod, func(a, max) = a.bucketSort(#max max));
      testSort(n, mod, func(a, _) = a.mergeSort());
    };
  };

  // Larger structured inputs: already sorted, reversed, all equal, and keys at
  // the top of the Nat32 range
  let top : Nat32 = 0xFFFF_FFFF;
  for (n in [17, 100, 2000].values()) {
    let structured : [[var (Nat32, Nat)]] = [
      VarArray.tabulate<(Nat32, Nat)>(n, func i = (i.toNat32(), i)),
      VarArray.tabulate<(Nat32, Nat)>(n, func i = ((n - i : Nat).toNat32(), i)),
      VarArray.tabulate<(Nat32, Nat)>(n, func i = (top, i)),
      VarArray.tabulate<(Nat32, Nat)>(n, func i = (top - (i % 3).toNat32(), i)),
      VarArray.tabulate<(Nat32, Nat)>(n, func i = (if (i % 2 == 0) top else 0, i)),
    ];
    for (a in structured.values()) {
      testOnArray(a, func a = a.radixSort(#default));
      testOnArray(a, func a = a.bucketSort(#default));
      testOnArray(a, func a = a.radixSort(#max top));
      testOnArray(a, func a = a.bucketSort(#max top));
      testOnArray(a, func a = a.mergeSort());
    };
  };

  // Many buckets of more than 16 equal keys at the last bucket sort level.
  // Each such bucket used to copy the whole parent range instead of only
  // itself, which made this input quadratic.
  for ((n, distinct) in [(5000, 250), (5000, 50), (1000, 20)].values()) {
    let a = VarArray.tabulate<(Nat32, Nat)>(n, func i = ((i * 7919 % distinct).toNat32(), i));
    testOnArray(a, func a = a.bucketSort(#max((distinct - 1 : Nat).toNat32())));
    testOnArray(a, func a = a.bucketSort(#default));
  };

  let arrays : [[var (Nat32, Nat)]] = [
    // empty
    [var],
    // all equal keys
    [var (5, 0), (5, 1), (5, 2)],
    // already ascending
    [var (1, 0), (2, 1), (3, 2), (4, 3)],
    // descending
    [var (4, 0), (3, 1), (2, 2), (1, 3)],
    // single element
    [var (7, 0)],
    // two elements, equal
    [var (2, 0), (2, 1)],
    // mixed with duplicates
    [var (2, 0), (1, 1), (2, 2), (1, 3)],
    // longer descending
    [var (6, 0), (5, 1), (4, 2), (3, 3), (2, 4), (1, 5)],
    // all identical keys
    [var (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)],
    // 8-element mixed
    [var (3, 0), (1, 1), (4, 2), (1, 3), (5, 4), (2, 5), (3, 6), (0, 7)],
  ];

  for (a in arrays.values()) {
    testOnArray(a, func a = a.radixSort(#default));
    testOnArray(a, func a = a.bucketSort(#default));
    testOnArray(a, func a = a.mergeSort());
  };
};

tests();
