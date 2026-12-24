/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdRowMachine

/-! # Bit-height of both addressed Gaussian exponents from the genuine parameter names
Only the bit-length of the four rational outputs of a fixed computable parameter name is
an input; there is no separate height premise about derived Gaussian exponents. -/

@[expose] public section

namespace C200.Coding.Resource
/-- Common magnitude-bit exponent for a reduced rational numerator and positive denominator.
-/
def RFit (q : ℚ) (H : ℕ) : Prop :=
  q.num.natAbs ≤ 2 ^ H ∧ q.den ≤ 2 ^ H
namespace RFit
theorem mono {q : ℚ} {h H : ℕ} (fit : RFit q h) (inc : h ≤ H) : RFit q H :=
  by
  have a : 2 ^ h ≤ (2 : ℕ) ^ H := Nat.pow_le_pow_right (by decide) inc
  exact ⟨fit.1.trans a, fit.2.trans a⟩
theorem raw {n d : ℤ} (nd : d ≠ 0) {H : ℕ} (nh : n.natAbs ≤ 2 ^ H) (dh : d.natAbs ≤ 2 ^ H) :
    RFit ((n : ℚ) / d) H :=
  by
  obtain ⟨c, cn, cd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n nd
  have cp : c ≠ 0 := by intro h; apply nd; simpa only [h, zero_mul] using cd
  have hh := congrArg Int.natAbs cn
  have kk := congrArg Int.natAbs cd
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hh kk
  exact
    ⟨(Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr cp)).trans (hh ▸ nh),
      (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr cp)).trans (kk ▸ dh)⟩
theorem mul {x y : ℚ} {H J : ℕ} (hx : RFit x H) (hy : RFit y J) : RFit (x * y) (H + J) :=
  by
  have de : (x.den : ℤ) * y.den ≠ 0 := by positivity
  have ha : (x.num * y.num).natAbs ≤ 2 ^ (H + J) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hx.1 hy.1
  have hb : ((x.den : ℤ) * y.den).natAbs ≤ 2 ^ (H + J) := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_add]; exact Nat.mul_le_mul hx.2 hy.2
  have h := raw de ha hb
  have e : ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℤ) : ℚ) = x * y := by
    push_cast
    rw [← div_mul_div_comm, x.num_div_den, y.num_div_den]
  simpa only [e] using h
theorem sub {x y : ℚ} {H J : ℕ} (hx : RFit x H) (hy : RFit y J) : RFit (x - y) (H + J + 1) :=
  by
  let n := x.num * y.den - y.num * x.den; let d : ℤ := (x.den : ℤ) * y.den
  have de : d ≠ 0 := by dsimp [d]; positivity
  have ha : n.natAbs ≤ 2 ^ (H + J + 1) :=
    by
    have h := Int.natAbs_sub_le (x.num * y.den) (y.num * x.den)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    have h1 := Nat.mul_le_mul hx.1 hy.2
    have h2 := Nat.mul_le_mul hy.1 hx.2
    rw [Nat.mul_comm (2 ^ J)] at h2
    dsimp [n]; rw [pow_succ, pow_add]; omega
  have hb : d.natAbs ≤ 2 ^ (H + J + 1) := by
    dsimp [d]; simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      _ ≤ 2 ^ H * 2 ^ J := Nat.mul_le_mul hx.2 hy.2
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := raw de ha hb
  have e : (n : ℚ) / d = x - y := by
    dsimp [n, d]; push_cast
    calc
      _ = (x.num : ℚ) / x.den - (y.num : ℚ) / y.den := by field_simp
      _ = _ := by rw [Rat.num_div_den, Rat.num_div_den]
  simpa only [e] using h
theorem inv {x : ℚ} {H : ℕ} (hx : RFit x H) : RFit x⁻¹ H :=
  by
  by_cases zero : x = 0
  · subst x; simpa using hx
  · rw [RFit, Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign, Int.natAbs_natCast,
      Rat.den_inv_of_ne_zero zero]
    split
    · simp_all
    · exact ⟨by simpa using hx.2, hx.1⟩
theorem max {x y : ℚ} {H : ℕ} (hx : RFit x H) (hy : RFit y H) : RFit (max x y) H := by
  rcases max_cases x y with h | h <;> simpa only [h.1]
theorem abs {x : ℚ} {H : ℕ} (hx : RFit x H) : RFit |x| H :=
  by
  rcases le_total 0 x with h | h
  · simpa [abs_of_nonneg h] using hx
  · simpa [RFit, abs_of_nonpos h] using hx
end RFit
/-- Emitted coordinate and inverse-temperature pair of the numerical routine. -/
def addressed (B : Box) (z : ℤ) : ℚ × ℚ :=
  let d := distEnds z B.low B.high
  (d.2 ^ 2 / (2 * B.cold), d.1 ^ 2 / (2 * B.hot))
/-- Exponent heights for the original input row (every intermediate is just an
integer translation, maximum, square, inverse, or product of these rational cells). -/
theorem addressed_height {B : Box} {b H : ℕ} (lo : RFit B.low H) (hi : RFit B.high H)
    (tl : RFit B.cold H) (tu : RFit B.hot H) (i : Sites b) :
    let W := 2 * (H + b + 1) + (1 + H)
    RFit (addressed B (site i)).1 W ∧ RFit (addressed B (site i)).2 W :=
  by
  have si : (site i).natAbs ≤ b := by
    cases i with
    | none => simp [site]
    | some v =>
      obtain ⟨j, k⟩ := v
      cases k
      · change (-((j.val : ℤ) + 1)).natAbs ≤ b
        rw [Int.natAbs_neg, ← Int.natCast_add_one, Int.natAbs_natCast]; exact j.isLt
      · change ((j.val : ℤ) + 1).natAbs ≤ b
        rw [← Int.natCast_add_one, Int.natAbs_natCast]; exact j.isLt
  have z : RFit (site i : ℚ) b :=
    by
    simp only [RFit, Rat.num_intCast, Rat.den_intCast]
    exact ⟨si.trans (Nat.lt_two_pow_self (n := b)).le, Nat.one_le_pow _ _ (by decide)⟩
  have zl : RFit ((site i : ℚ) - B.low) (H + b + 1) := by
    simpa [Nat.add_comm b H] using z.sub lo
  have zu : RFit ((site i : ℚ) - B.high) (H + b + 1) := by
    simpa [Nat.add_comm b H] using z.sub hi
  have ll := lo.sub z
  have zr : RFit 0 (H + b + 1) := by
    refine ⟨by simp, ?_⟩
    exact Nat.one_le_pow _ _ (by decide)
  have d1 := zr.max (ll.max zu)
  have d2 := zl.abs.max zu.abs
  have two : RFit 2 1 := by unfold RFit; decide
  have dl := (d2.mul d2).mul ((two.mul tl).inv)
  have du := (d1.mul d1).mul ((two.mul tu).inv)
  simpa only [addressed, distEnds, pow_two, div_eq_mul_inv, two_mul] using And.intro dl du
end C200.Coding.Resource
