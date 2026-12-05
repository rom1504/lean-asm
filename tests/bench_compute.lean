/-
  bench_compute.lean — Heavy kernel computation benchmark suite for lean-asm.

  Exercises kernel WHNF / definitional equality (`rfl` / `decide`) across:
    1. Nat.rec iterative sum (sum 1000 = 500500)
    2. Nat.rec Fibonacci (fib 20 = 6765, plus accumulator fibFast)
    3. Large Nat arithmetic (3^160, gcd, div/mod, BitVec / UInt64 bitwise)
    4. List map / foldl / reverse computation
    5. Deep Prod / structure eta & Eq.rec K-rule reductions
-/

namespace ComputeBench

-- ============================================================================
-- 1. Nat.rec iterative sum
-- ============================================================================

def sumUpTo (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => ih + (k + 1)) n

theorem sum_100 : sumUpTo 100 = 5050 := rfl
theorem sum_500 : sumUpTo 500 = 125250 := rfl
theorem sum_1000 : sumUpTo 1000 = 500500 := rfl

-- ============================================================================
-- 2. Nat.rec Fibonacci
-- ============================================================================

def fibPair (n : Nat) : Prod Nat Nat :=
  Nat.rec (motive := fun _ => Prod Nat Nat)
    (0, 1)
    (fun _ ih => (ih.2, ih.1 + ih.2))
    n

def fib (n : Nat) : Nat := (fibPair n).1

def fibNaive : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNaive (n + 1) + fibNaive n

theorem fib_20 : fib 20 = 6765 := rfl
theorem fib_naive_16 : fibNaive 16 = 987 := rfl
theorem fib_50 : fib 50 = 12586269025 := rfl
theorem fib_80 : fib 80 = 23416728348467685 := rfl

-- ============================================================================
-- 3. Large Nat arithmetic: 3^160, gcd, div/mod, BitVec / UInt64 bitwise
-- ============================================================================

theorem pow_3_160 :
    (3 : Nat) ^ 160 =
      21847450052839212624230656502990235142567050104912751880812823948662932355201 :=
  rfl

theorem pow_2_128 :
    (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 :=
  rfl

theorem nat_div_mod_large :
    (3 ^ 160) / (2 ^ 128) = 64203885292461452894131018370001902612 ∧
    (3 ^ 160) % (2 ^ 128) = 240554374710229591777448530562597632129 :=
  ⟨rfl, rfl⟩

theorem nat_gcd_fib :
    Nat.gcd (fib 60) (fib 45) = fib 15 :=
  rfl

theorem nat_gcd_large :
    Nat.gcd (3 ^ 160 - 1) (3 ^ 120 - 1) = 3 ^ 40 - 1 :=
  rfl

theorem uint64_bitwise :
    let a : UInt64 := 0xDEADBEEFCAFEBABE
    let b : UInt64 := 0x0123456789ABCDEF
    ((a ^^^ b) &&& (a ||| b)) == ((a &&& (~~~b)) ||| ((~~~a) &&& b)) :=
  rfl

theorem bitvec64_ops :
    let x : BitVec 64 := 0xF0F0F0F00F0F0F0F#64
    let y : BitVec 64 := 0x123456789ABCDEF0#64
    (((x <<< 7) ^^^ (y >>> 3)) &&& (x ||| y)) = 0x7234F2C894901C5E#64 :=
  rfl

theorem nat_bitwise_large :
    let x := Nat.shiftLeft 0xDEADBEEFCAFEBABE 64
    let y := Nat.lor x 0x0123456789ABCDEF
    Nat.land (Nat.xor y (Nat.shiftRight y 32)) 0xFFFFFFFFFFFFFFFF = 0xCBDDFFD988888888 :=
  rfl

-- ============================================================================
-- 4. List map / foldl / reverse computation
-- ============================================================================

def rangeList (n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun k ih => k :: ih) n

def sumList (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x) 0

theorem list_map_fold_reverse_100 :
    let xs := rangeList 100
    let ys := (xs.map (fun x => x * x + 1)).reverse
    sumList ys = 328450 :=
  rfl

theorem list_reverse_involutive_80 :
    let xs := rangeList 80
    xs.reverse.reverse = xs :=
  rfl

theorem list_map_sum_200 :
    sumList ((rangeList 200).map (fun x => 2 * x + 1)) = 40000 :=
  rfl

-- ============================================================================
-- 5. Deep Prod / structure eta & Eq.rec K-rule reductions
-- ============================================================================

structure Vec4 (α : Type u) where
  x : α
  y : α
  z : α
  w : α

theorem prod_eta_deep (p : Prod (Prod Nat Nat) (Prod Nat Nat)) :
    ((p.1.1, p.1.2), (p.2.1, p.2.2)) = p :=
  rfl

theorem struct_eta_vec4 {α : Type u} (v : Vec4 α) :
    Vec4.mk v.x v.y v.z v.w = v :=
  rfl

theorem prod_nested_proj :
    let t := (((1, 2), (3, 4)), ((5, 6), (7, 8)))
    t.1.1.1 + t.1.1.2 + t.1.2.1 + t.1.2.2 +
    t.2.1.1 + t.2.1.2 + t.2.2.1 + t.2.2.2 = 36 :=
  rfl

theorem eq_k_rule_nat (n : Nat) (h : n = n) :
    @Eq.rec Nat n (fun _ _ => Nat) n n h = n :=
  rfl

theorem eq_k_rule_nested {α : Type u} (a : α) (h₁ h₂ : a = a) :
    @Eq.rec α a (fun _ _ => α) (@Eq.rec α a (fun _ _ => α) a a h₁) a h₂ = a :=
  rfl

theorem eq_k_rule_with_compute (h : sumUpTo 100 = 5050) :
    @Eq.rec Nat (sumUpTo 100) (fun _ _ => Nat) 42 5050 h = 42 :=
  rfl

end ComputeBench
