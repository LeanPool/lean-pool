/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BitCompare

/-! # Boolean multiply-accumulate in the actual dyadic joint DP -/

@[expose] public section

namespace C200.Coding.InnerBits

/-- One quadratic upper bound for a schoolbook multiply-add on h-bit inputs.
It also charges for copying the masked output to a fresh row register. -/
def macPrice (h : ℕ) : ℕ :=
  h * (6 * (3 * h) + 1) + 6 * (3 * h) + h + 1

/-- Unsigned, truncated bit-list multiply-accumulate. No large scalar
arithmetic is executed by the circuit between input and returned bits. -/
def mac (h : ℕ) (a b s : List Bool) : List Bool × ℕ :=
  let p := times a b
  let z := plus p.1 s false
  (z.1.take h, p.2 + z.2 + h + 1)

/-- Modulo correctness deliberately permits wraparound at intermediate steps;
the independently proved normalization bound will remove it at the final row. -/
theorem mac_spec (h : ℕ) (a b s : List Bool) (ha : a.length ≤ h) (hb : b.length ≤ h)
    (hs : s.length ≤ h) :
    Nat.ModEq (2 ^ h) (value (mac h a b s).1) (value a * value b + value s) ∧
      (mac h a b s).1.length ≤ h ∧ (mac h a b s).2 ≤ macPrice h :=
  by
  have prod := times_value_width a b
  have add := plus_spec (times a b).1 s false
  constructor
  · simp [mac, mask_value, add.1, prod.1, Nat.ModEq]
  constructor
  · simp [mac]
  · have bnd : (times a b).2 ≤ h * (6 * (3 * h) + 1) :=
      (times_gates a b).trans (Nat.mul_le_mul ha (by omega))
    have len : (times a b).1.length ≤ 3 * h := by omega
    change (times a b).2 + (plus (times a b).1 s false).2 + h + 1 ≤ _
    rw [add.2.2, macPrice]; omega

/-- Streaming dot product over concrete ordered input digits. Every output
is a list, not an integer oracle; the second component sums actual gate counts. -/
def dotBits (h : ℕ) {X : Type*} (a b : X → List Bool) : List X → List Bool × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let r := dotBits h a b xs;
    let m := mac h (a x) (b x) r.1;
    (m.1, r.2 + m.2)

/-- A whole numerator cell is obtained exactly modulo its shared bit window;
the number of circuits grows linearly in the length of the enumerated digits. -/
theorem dotBits_spec (h : ℕ) {X : Type*} (a b : X → List Bool) (ha : ∀ x, (a x).length ≤ h)
    (hb : ∀ x, (b x).length ≤ h) (xs : List X) :
    Nat.ModEq (2 ^ h) (value (dotBits h a b xs).1)
        ((xs.map (fun x => value (a x) * value (b x))).sum) ∧
      (dotBits h a b xs).1.length ≤ h ∧ (dotBits h a b xs).2 ≤ xs.length * macPrice h :=
  by
  induction xs with
  | nil => simp [dotBits, value, Nat.ModEq]
  | cons x xs
    ih =>
    obtain ⟨v, l, g⟩ := mac_spec h (a x) (b x) (dotBits h a b xs).1 (ha x) (hb x) ih.2.1
    refine ⟨v.trans (Nat.ModEq.refl _ |>.add ih.1), l, ?_⟩
    simp only [dotBits, List.length_cons, Nat.add_mul, one_mul]; omega

end C200.Coding.InnerBits
