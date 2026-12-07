/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153PoissonRounding

/-! # A factorial-ratio bound for Poisson asymmetry
Pair the masses at offsets `d` and `-d` from a positive integer mean. Pairing
the factors in their factorial ratio gives a direct product bound.
-/

@[expose] public section

open scoped NNReal BigOperators Nat

namespace C153.PoissonRounding

/-- Poisson mass at positive offset (d) from its integer mean (l). -/
noncomputable def upperMass (l d : ℕ) : ℝ := mass l (l+d)

/-- Poisson mass at negative offset (-d) from its integer mean (l).
The count has no support below zero. -/
noncomputable def lowerMass (l d : ℕ) : ℝ := if d ≤ l then mass l (l-d) else 0

private theorem mass_recurrence (r : ℝ≥0) (k : ℕ) :
    ((k : ℝ) + 1) * mass r (k+1) = (r : ℝ) * mass r k := by
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hk' : ((k : ℝ)+1) ≠ 0 := by positivity
  unfold mass
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private noncomputable def pairProduct (l d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, (1 - ((j : ℝ)/(l : ℝ))^2)

private theorem pairProduct_bounds {l d : ℕ} (hl : 0 < l) (hd : d ≤ l) :
    0 ≤ pairProduct l d ∧ pairProduct l d ≤ 1 ∧
      1 - pairProduct l d ≤ ∑ j ∈ Finset.range d, ((j : ℝ)/(l : ℝ))^2 := by
  induction d with
  | zero => simp [pairProduct]
  | succ d ih =>
    have hld : 0 < (l : ℝ) := by exact_mod_cast hl
    have hj : (d : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show d ≤ l by omega)
    have hx0 : 0 ≤ (d : ℝ)/(l : ℝ) := by positivity
    have hx1 : (d : ℝ)/(l : ℝ) ≤ 1 := (div_le_iff₀ hld).2 (by simpa using hj)
    have hsq := pow_le_pow_left₀ hx0 hx1 (2 : ℕ)
    simp only [one_pow] at hsq
    obtain ⟨hB0, hB1, hBs⟩ := ih (by omega)
    unfold pairProduct at *
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    refine ⟨mul_nonneg hB0 (sub_nonneg.mpr hsq), ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hB0).trans (by simpa)
    · have hMul := mul_le_mul_of_nonneg_right hB1 (sq_nonneg ((d : ℝ)/(l : ℝ)))
      nlinarith

private theorem sum_sq_range_le (d : ℕ) :
    ∑ j ∈ Finset.range d, (j : ℝ)^2 ≤ (d : ℝ)^3/3 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := Nat.cast_nonneg (α := ℝ) d
    nlinarith [sq_nonneg (d : ℝ)]

private theorem pairProduct_sub_le {l d : ℕ} (hl : 0 < l) (hd : d ≤ l) :
    1 - pairProduct l d ≤ (d : ℝ)^3 / (3*(l : ℝ)^2) := by
  refine (pairProduct_bounds hl hd).2.2.trans ?_
  simp only [div_pow]
  rw [← Finset.sum_div]
  have hp : 0 ≤ (l : ℝ)^2 := sq_nonneg _
  calc
    (∑ j ∈ Finset.range d, (j : ℝ)^2) / (l : ℝ)^2
      ≤ ((d : ℝ)^3 / 3) / (l : ℝ)^2 := div_le_div_of_nonneg_right (sum_sq_range_le d) hp
    _ = _ := by ring

/-- Paired factors in the exact positive- and negative-offset Poisson mass ratio. -/
private theorem pair_mass_formula {l d : ℕ} (hl : 0 < l) (hd : d ≤ l) :
    lowerMass l d = upperMass l d * ((1 + (d : ℝ)/(l : ℝ)) * pairProduct l d) := by
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  induction d with
  | zero => simp [upperMass, lowerMass, pairProduct]
  | succ d ih =>
    have hd' : d ≤ l := by omega
    have hplus : ((l : ℝ) + d + 1) * upperMass l (d+1) =
        (l : ℝ) * upperMass l d := by
      simpa only [upperMass, Nat.add_assoc, Nat.cast_add, NNReal.coe_natCast] using
        mass_recurrence (l : ℝ≥0) (l+d)
    have hminus : ((l : ℝ) - d) * lowerMass l d =
        (l : ℝ) * lowerMass l (d+1) := by
      rw [lowerMass, ite_eq_left hd', lowerMass, ite_eq_left hd]
      have hh : l-(d+1)+1 = l-d := by omega
      have he : ((l-(d+1) : ℕ) : ℝ) = (l : ℝ) - ((d : ℝ) + 1) := by
        rw [Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
      simpa only [hh, he, sub_add_cancel, sub_add_eq_sub_sub, NNReal.coe_natCast] using
        mass_recurrence (l : ℝ≥0) (l-(d+1))
    have hminus' : lowerMass l (d+1) = ((l : ℝ) - d) * lowerMass l d / l :=
      (eq_div_iff_mul_eq hlr.ne').2 (by simpa only [mul_comm] using hminus.symm)
    rw [hminus', ih hd']
    have hplus' : upperMass l d = ((l : ℝ) + d + 1) * upperMass l (d+1) / l :=
      (eq_div_iff_mul_eq hlr.ne').2 (by simpa only [mul_comm] using hplus.symm)
    have hProd : pairProduct l (d+1) =
        pairProduct l d * (1 - ((d : ℝ)/l)^2) := by
      unfold pairProduct
      exact Finset.prod_range_succ _ _
    rw [hplus', hProd, Nat.cast_succ]
    field_simp
    ring

/-- Pointwise asymmetry control. The right-hand side uses only positive-offset masses. -/
theorem weighted_mass_gap_le {l : ℕ} (hl : 0 < l) (d : ℕ) :
    (d : ℝ) * |upperMass l d - lowerMass l d| ≤
      upperMass l d * ((d : ℝ)^2 / l + (d : ℝ)^4 / (3*(l : ℝ)^2)) := by
  have hld : 0 < (l : ℝ) := by exact_mod_cast hl
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ upperMass l d := mass_nonneg _ _
  by_cases hd : d ≤ l
  · have ⟨hB0, hB1, _⟩ := pairProduct_bounds hl hd
    have hBs := pairProduct_sub_le hl hd
    let x : ℝ := (d : ℝ) / l
    have hx : 0 ≤ x := div_nonneg hd0 hld.le
    have hU : (1+x) * pairProduct l d ≤ 1+x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hB1 (by linarith : 0 ≤ 1+x)
    have hL : pairProduct l d ≤ (1+x) * pairProduct l d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1+x) hB0
    have hAbs : |1 - (1+x) * pairProduct l d| ≤ x + (d : ℝ)^3 / (3*(l : ℝ)^2) := by
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ (d : ℝ)^3 / (3*(l : ℝ)^2) by positivity]
    rw [pair_mass_formula hl hd, ← mul_one_sub, abs_mul, abs_of_nonneg hp]
    calc
      (d : ℝ) * (upperMass l d * |1 - (1+x) * pairProduct l d|) ≤
          (d : ℝ) * (upperMass l d * (x + (d : ℝ)^3 / (3*(l : ℝ)^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAbs hp) hd0
      _ = _ := by
        dsimp [x]
        ring
  · rw [lowerMass, ite_eq_right hd, sub_zero, abs_of_nonneg hp, mul_comm (d : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hp
    have hdl : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show l ≤ d by omega)
    have hs : (d : ℝ) ≤ (d : ℝ)^2 / l := (le_div_iff₀ hld).2 (by nlinarith)
    have ht : 0 ≤ (d : ℝ)^4 / (3*(l : ℝ)^2) := by positivity
    linarith

end C153.PoissonRounding
