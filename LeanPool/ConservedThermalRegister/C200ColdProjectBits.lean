/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdRawRound

/-! # Actual bounded bit dividers for both Taylor endpoint projections
No operator on abstract long rationals is supplied. Both initial projections and every
native table digit have a checked quotient tape and a quadratic work upper bound. -/

@[expose] public section

namespace C200.Coding.Resource
open C200.Coding.InnerBits
/-- Fixed-width bit quotient; tested only on widths proved sufficient for the input. -/
def bitQuot (h d n : ℕ) :=
  qr (word h d) (word h n)
theorem bitQuot_ok {d n h : ℕ} (dp : 0 < d) (df : d < 2 ^ h) (nf : n < 2 ^ h) :
    value (bitQuot h d n).q = n / d ∧ (bitQuot h d n).pay ≤ h + h * (16 * (h + 2)) :=
  by
  have ds := word_spec h d df; have ns := word_spec h n nf
  have a := qr_div_mod (word h d) (word h n) (ds.1.symm ▸ dp)
  rw [ds.1, ds.2, ns.1, ns.2] at a
  exact ⟨a.1, a.2.2⟩
/-- Both directed quotients before integer grid squaring. The denominator d and
signed numerator n come directly from the unreduced register triplet. -/
def projTape (E g : ℕ) (n : ℤ) (d : ℕ) : QR × QR :=
  let w := E + g + 2;
  let S := 2 ^ g
  (bitQuot w d (S * n.toNat), bitQuot w d (S * (min n.toNat d) + d - 1))
/-- With the exact register bounds at E bits already proved from parameter names,
both roundings equal their original rational endpoints with a polynomial bit-gate charge. -/
theorem projTape_ok {E g d : ℕ} {n : ℤ} (nd : n.natAbs ≤ 2 ^ E) (dd : d ≤ 2 ^ E)
    (dp : 0 < d) :
    let w := E + g + 2;
    let p := projTape E g n d
    value p.1.q = gridLo (2 ^ g) ((n : ℚ) / d) ∧
      value p.2.q = gridHi (2 ^ g) ((n : ℚ) / d) ∧
        p.1.pay + p.2.pay ≤ 2 * (w + w * (16 * (w + 2))) :=
  by
  let S := 2 ^ g; let w := E + g + 2
  have nn : n.toNat ≤ 2 ^ E := by
    cases n with
    | ofNat a => exact nd
    | negSucc a => exact Nat.zero_le _
  have dfit : d < 2 ^ w :=
    dd.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega))
  have prod : S * n.toNat ≤ 2 ^ (E + g) := by
    rw [pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ nn
  have top : 2 ^ (E + g) + 2 ^ E < 2 ^ w :=
    by
    have eq : 2 ^ w = 2 ^ (E + g) * 4 := by unfold w; rw [pow_add]; rfl
    have m : 2 ^ E ≤ 2 ^ (E + g) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [eq]; have pp : (0 : ℕ) < 2 ^ (E + g) := by positivity
    omega
  have pr : S * (min n.toNat d) ≤ S * n.toNat := Nat.mul_le_mul_left _ (min_le_left ..)
  have dl := bitQuot_ok dp dfit (by omega : S * n.toNat < 2 ^ w)
  have dh := bitQuot_ok dp dfit (by omega : S * (min n.toNat d) + d - 1 < 2 ^ w)
  have e := project_exact S n d dp
  exact ⟨dl.1.trans e.1, dh.1.trans e.2, by rw [two_mul]; exact Nat.add_le_add dl.2 dh.2⟩
end C200.Coding.Resource
