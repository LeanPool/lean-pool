/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Potential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Elementary lemmas for `potential_integrable`

Source: Part V, Lemma 3.1 and Section 3.1 (Lemma 3.1). Deterministic and real-variable inputs of the
proof:
the potential is covariant under the edge shift (the supremum is reindexed by `z ↦ z + v`); it is
measurable in the
configuration; the supporting form and the norm are comparable with the `ℓ¹` size of a lattice
point; `C R^{7/8} ≤ κ R`
for large `R`; and `R exp(-c R^{1/4})` is summable over the lattice `ℤ²`
(`R exp(-c R^{1/4}) ≤ M (1 + R)^{-4}` and `(1 + R)^2 ≥ (1 + |a|)(1 + |b|)`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PotentialIntegrableAux

/-- The `ℓ¹` size `|z₁| + |z₂|` of a lattice point. -/
def l1 (z : ℤ × ℤ) : ℕ := z.1.natAbs + z.2.natAbs

theorem l1_cast (z : ℤ × ℤ) : (l1 z : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  simp [l1, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]

theorem toPlane_add (a b : ℤ × ℤ) : toPlane (a + b) = toPlane a + toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem toPlane_zero : toPlane (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Covariance of the potential under the edge shift (deterministic). -/
theorem potential_shift (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (v x : ℤ × ℤ) :
    potential h n (ω ∘ Bridge.edgeShift v) x = potential h n ω (x + v) := by
  unfold potential
  refine Eq.trans ?_ ((Equiv.addRight v).iSup_comp
    (g := fun y => ENNReal.ofReal
      (tilt n * h (toPlane y - toPlane (x + v)) - (passageTime ω (x + v) y : ℝ))))
  refine iSup_congr fun z => ?_
  have h1 : toPlane (z + v) - toPlane (x + v) = toPlane z - toPlane x := by
    rw [toPlane_add, toPlane_add]
    abel
  simp only [Bridge.passageTime_comp_edgeShift, Equiv.coe_addRight, h1]

/-- The potential is measurable in the configuration. -/
theorem measurable_potential (h : Plane →L[ℝ] ℝ) (n : ℕ+) (x : ℤ × ℤ) :
    Measurable fun ω : Config => potential h n ω x := by
  unfold potential
  exact Measurable.iSup fun z => ENNReal.measurable_ofReal.comp
    (measurable_const.sub (Shape.measurable_passageTime_real x z))

/-- A continuous linear form is bounded by its norm times the `ℓ¹` size. -/
theorem abs_apply_toPlane_le (h : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) :
    |h (toPlane z)| ≤ ‖h‖ * (l1 z : ℝ) := by
  have h1 : ‖toPlane z‖ ≤ (l1 z : ℝ) := by
    have hsq : ‖toPlane z‖ ^ 2 = ((z.1 : ℝ)) ^ 2 + ((z.2 : ℝ)) ^ 2 := by
      rw [Convex.norm_sq_eq]
      simp [toPlane]
    rw [l1_cast]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hsq]
    nlinarith [sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ), abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  calc |h (toPlane z)| = ‖h (toPlane z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖h‖ * ‖toPlane z‖ := h.le_opNorm _
    _ ≤ ‖h‖ * (l1 z : ℝ) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- A norm is bounded below by a constant times the `ℓ¹` size of a lattice point. -/
theorem lower_l1_le (μ : PlaneNorm) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℤ × ℤ, c₀ * (l1 z : ℝ) ≤ μ.val (toPlane z) := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le (μ := μ.val) μ.property
  refine ⟨c / 2, half_pos hc, fun z => ?_⟩
  have h0 : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane] using Convex.abs_apply_le_norm (toPlane z) 0
  have h1 : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane] using Convex.abs_apply_le_norm (toPlane z) 1
  have h2 : (l1 z : ℝ) ≤ 2 * ‖toPlane z‖ := by rw [l1_cast]; linarith
  have := hcμ (toPlane z)
  nlinarith

/-- `C R^{7/8} ≤ κ R` for large `R`. -/
theorem exists_rpow_le {C κ : ℝ} (hκ : 0 < κ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → C * (R : ℝ) ^ (7 / 8 : ℝ) ≤ κ * R := by
  have ht : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (C / κ))
  refine ⟨R₀, fun R hR => ?_⟩
  have h1 := hR₀ R hR
  have h2 : (R : ℝ) = (R : ℝ) ^ (7 / 8 : ℝ) * (R : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add' (Nat.cast_nonneg R) (by norm_num)]
    norm_num
  have h3 : 0 ≤ (R : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg R) _
  rw [div_le_iff₀ hκ] at h1
  calc C * (R : ℝ) ^ (7 / 8 : ℝ) ≤ ((R : ℝ) ^ (1 / 8 : ℝ) * κ) * (R : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ = κ * ((R : ℝ) ^ (7 / 8 : ℝ) * (R : ℝ) ^ (1 / 8 : ℝ)) := by ring
    _ = κ * R := by rw [← h2]

theorem pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 0 ≤ q) :
    q ^ 20 * Real.exp (-(c * q)) ≤ (Nat.factorial 20 : ℝ) / c ^ 20 := by
  have h := Real.pow_div_factorial_le_exp (c * q) (by positivity) 20
  have hf : (0 : ℝ) < (Nat.factorial 20 : ℝ) := by positivity
  have hexp : 0 < Real.exp (c * q) := Real.exp_pos _
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp (by positivity)]
  nlinarith

/-- `y exp(-c y^{1/4}) ≤ M (1 + y)^{-4}` for `y ≥ 0`. -/
theorem mul_exp_le {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 ≤ y) :
    y * Real.exp (-(c * y ^ (1 / 4 : ℝ))) ≤
      (16 * (1 + (Nat.factorial 20 : ℝ) / c ^ 20)) / (1 + y) ^ 4 := by
  have hfc : (0 : ℝ) ≤ (Nat.factorial 20 : ℝ) / c ^ 20 := by positivity
  have h1y : (0 : ℝ) < (1 + y) ^ 4 := by positivity
  rw [le_div_iff₀ h1y]
  have hexp1 : Real.exp (-(c * y ^ (1 / 4 : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.rpow_nonneg hy (1 / 4 : ℝ)
    nlinarith
  rcases le_total y 1 with hy1 | hy1
  · have h2 : (1 + y) ^ 4 ≤ 16 := by
      have : 1 + y ≤ 2 := by linarith
      calc (1 + y) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) this 4
        _ = 16 := by norm_num
    have h3 : y * Real.exp (-(c * y ^ (1 / 4 : ℝ))) ≤ 1 := by
      calc y * Real.exp (-(c * y ^ (1 / 4 : ℝ))) ≤ 1 * 1 :=
            mul_le_mul hy1 hexp1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have h4 : 0 ≤ y * Real.exp (-(c * y ^ (1 / 4 : ℝ))) := mul_nonneg hy (Real.exp_pos _).le
    nlinarith
  · set q := y ^ (1 / 4 : ℝ) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg hy _
    have hq4 : q ^ 4 = y := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num
    have hq20 := pow_mul_exp_neg_le hc hq0
    have h5 : (1 + y) ^ 4 ≤ 16 * q ^ 16 := by
      have : 1 + y ≤ 2 * y := by linarith
      calc (1 + y) ^ 4 ≤ (2 * y) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
        _ = 16 * y ^ 4 := by ring
        _ = 16 * q ^ 16 := by rw [← hq4]; ring
    have h6 : y * (1 + y) ^ 4 ≤ 16 * q ^ 20 := by
      calc y * (1 + y) ^ 4 ≤ y * (16 * q ^ 16) := mul_le_mul_of_nonneg_left h5 hy
        _ = 16 * q ^ 20 := by rw [← hq4]; ring
    have hE := Real.exp_pos (-(c * q))
    calc y * Real.exp (-(c * q)) * (1 + y) ^ 4 = (y * (1 + y) ^ 4) * Real.exp (-(c * q)) := by ring
      _ ≤ (16 * q ^ 20) * Real.exp (-(c * q)) := mul_le_mul_of_nonneg_right h6 hE.le
      _ = 16 * (q ^ 20 * Real.exp (-(c * q))) := by ring
      _ ≤ 16 * ((Nat.factorial 20 : ℝ) / c ^ 20) := mul_le_mul_of_nonneg_left hq20 (by norm_num)
      _ ≤ 16 * (1 + (Nat.factorial 20 : ℝ) / c ^ 20) := by linarith

theorem summable_one_div_one_add_abs_sq :
    Summable fun a : ℤ => 1 / (1 + |(a : ℝ)|) ^ 2 := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h0 : Summable fun m : ℕ => 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have h : Summable fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ)) ^ 2 := (summable_nat_add_iff 1).2 h0
  constructor
  · refine h.congr fun m => ?_
    simp [add_comm]
  · refine h.congr fun m => ?_
    simp [add_comm]

/-- `R exp(-c R^{1/4})` is summable over the lattice. -/
theorem summable_l1_mul_exp {c : ℝ} (hc : 0 < c) :
    Summable fun z : ℤ × ℤ => (l1 z : ℝ) * Real.exp (-(c * (l1 z : ℝ) ^ (1 / 4 : ℝ))) := by
  have hs := summable_one_div_one_add_abs_sq
  have hprod : Summable fun z : ℤ × ℤ =>
      (1 / (1 + |(z.1 : ℝ)|) ^ 2) * (1 / (1 + |(z.2 : ℝ)|) ^ 2) :=
    Summable.mul_of_nonneg hs hs (fun a => by positivity) (fun a => by positivity)
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_)
    (hprod.mul_left (16 * (1 + (Nat.factorial 20 : ℝ) / c ^ 20)))
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  · refine (mul_exp_le hc (Nat.cast_nonneg (l1 z))).trans ?_
    have hM : (0 : ℝ) ≤ 16 * (1 + (Nat.factorial 20 : ℝ) / c ^ 20) := by positivity
    have ha := abs_nonneg (z.1 : ℝ)
    have hb := abs_nonneg (z.2 : ℝ)
    have h2 : (1 + |(z.1 : ℝ)|) * (1 + |(z.2 : ℝ)|) ≤ (1 + (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) ^ 2 := by
      nlinarith [mul_nonneg ha hb]
    have h4 : (1 + |(z.1 : ℝ)|) ^ 2 * (1 + |(z.2 : ℝ)|) ^ 2 ≤
        (1 + (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) ^ 4 :=
      calc (1 + |(z.1 : ℝ)|) ^ 2 * (1 + |(z.2 : ℝ)|) ^ 2
          = ((1 + |(z.1 : ℝ)|) * (1 + |(z.2 : ℝ)|)) ^ 2 := by ring
        _ ≤ ((1 + (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2 2
        _ = (1 + (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) ^ 4 := by ring
    have key : 1 / (1 + (l1 z : ℝ)) ^ 4 ≤
        1 / (1 + |(z.1 : ℝ)|) ^ 2 * (1 / (1 + |(z.2 : ℝ)|) ^ 2) := by
      rw [one_div_mul_one_div, l1_cast]
      exact one_div_le_one_div_of_le (by positivity) h4
    calc 16 * (1 + (Nat.factorial 20 : ℝ) / c ^ 20) / (1 + (l1 z : ℝ)) ^ 4
        = 16 * (1 + (Nat.factorial 20 : ℝ) / c ^ 20) * (1 / (1 + (l1 z : ℝ)) ^ 4) := by ring
      _ ≤ 16 * (1 + (Nat.factorial 20 : ℝ) / c ^ 20) *
          (1 / (1 + |(z.1 : ℝ)|) ^ 2 * (1 / (1 + |(z.2 : ℝ)|) ^ 2)) :=
        mul_le_mul_of_nonneg_left key hM

end AhlbergHoffman.Strict.Improvement.PotentialIntegrableAux
