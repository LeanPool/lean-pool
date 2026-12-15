/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapted from CutoffRigidity/Riemann/DiffLap1.lean for Lean Pool.

module

public import LeanPool.CutoffRigidity.Friedrichs.Resolvent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Laplace transform of the semigroup: `R_λ g = ∫₀^∞ e^{-λ s} T_s g ds`

Proof: with `g' = (1+(λ-1)R)⁻¹ g` and `w = R g' = R_λ g`, the function
`Ψ(s) = e^{-λ s} T_s w` is continuous on `[0,∞)`, tends to `0`, and has derivative
`-e^{-λ s} T_s g` for `s > 0`; hence `∫₀^∞ e^{-λ s} T_s g = Ψ(0) = w`.
-/

public section

open Filter Topology Set MeasureTheory
open scoped NNReal InnerProductSpace

namespace CutoffRigidity.Riemann.Diff

namespace FormData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (S : FormData H)

private theorem norm_weighted_semigroup_le (lam t : ℝ) (g : H) :
    ‖Real.exp (-lam * t) • S.semigroup t.toNNReal g‖ ≤ Real.exp (-lam * t) * ‖g‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    (norm_cfcSemigroup_apply_le S.R_unitOp t.toNNReal g) (Real.exp_pos _).le

/-- The exponentially damped contraction orbit is integrable over positive time. -/
lemma integrableOn_laplace {lam : ℝ} (hlam : 0 < lam) (g : H) :
    IntegrableOn (fun s : ℝ => Real.exp (-lam * s) • S.semigroup s.toNNReal g) (Ioi 0) := by
  have hWeight : Continuous fun s : ℝ => Real.exp (-lam * s) := by fun_prop
  have hOrbit := (S.continuous_semigroup_apply g).comp continuous_real_toNNReal
  exact ((exp_neg_integrableOn_Ioi 0 hlam).mul_const ‖g‖).mono'
    (hWeight.smul hOrbit).aestronglyMeasurable (ae_of_all _ fun s =>
      S.norm_weighted_semigroup_le lam s g)

/-- The Friedrichs resolvent is the Laplace transform of its semigroup. -/
theorem resolvent_eq_laplace {lam : ℝ} (hlam : 0 < lam) (g : H) :
    S.resolvent lam g = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) • S.semigroup s.toNNReal g := by
  set g' : H := cfc (fun r : ℝ => 1 / (1 + (lam - 1) * r)) S.R g with hg'
  have hgg : ((lam - 1) • S.R + 1) g' = g := by
    have := congrArg (fun T : H →L[ℝ] H => T g) (S.M_mul_inv hlam)
    simpa [hg'] using this
  set w : H := S.R g' with hw
  have hwr : S.resolvent lam g = w := by
    rw [S.resolvent_eq_R_mul hlam]; rfl
  have hgw : lam • w + (g' - w) = g := by
    have h : ((lam - 1) • S.R + 1) g' = (lam - 1) • w + g' := by simp [hw]
    rw [← hgg, h, sub_smul, one_smul]
    abel
  let Ψ : ℝ → H := fun s => Real.exp (-lam * s) • S.semigroup s.toNNReal w
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Ψ
      (-(Real.exp (-lam * t) • S.semigroup t.toNNReal g)) t := by
    intro t ht
    have ht' : 0 < t := ht
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
      have := ((hasDerivAt_id t).const_mul (-lam)).exp
      simpa using this
    have h2 := S.hasDerivAt_semigroup ht' g'
    have h3 := h1.smul h2
    convert h3 using 1
    rw [← hgw, map_add, map_sub, ← hw]
    simp only [map_smul, smul_add, smul_neg, smul_sub, mul_smul, neg_smul]
    abel
  have hcont : ContinuousWithinAt Ψ (Ici 0) 0 := by
    have h1 : Continuous fun s : ℝ => S.semigroup s.toNNReal w :=
      (S.continuous_semigroup_apply w).comp continuous_real_toNNReal
    exact (by fun_prop : Continuous Ψ).continuousWithinAt
  have hlim : Tendsto Ψ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hExp : Tendsto (fun s : ℝ => Real.exp (-lam * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have hb : Tendsto (fun s : ℝ => Real.exp (-lam * s) * ‖w‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hExp.mul_const ‖w‖
    exact squeeze_zero (fun _ => norm_nonneg _) (fun s =>
      S.norm_weighted_semigroup_le lam s w) hb
  have hint := S.integrableOn_laplace hlam g
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint.neg hlim
  have h0 : Ψ 0 = w := by simp [Ψ, S.semigroup_zero]
  rw [h0, zero_sub, integral_neg] at key
  rw [hwr]
  exact (neg_injective (by simpa using key)).symm

/-- The scalar Laplace formula obtained by pairing with a test vector. -/
theorem inner_resolvent_eq_laplace {lam : ℝ} (hlam : 0 < lam) (g φ : H) :
    ⟪S.resolvent lam g, φ⟫_ℝ =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) * ⟪S.semigroup s.toNNReal g, φ⟫_ℝ := by
  rw [S.resolvent_eq_laplace hlam g, real_inner_comm]
  change (innerSL ℝ φ) (∫ s in Ioi (0 : ℝ),
    Real.exp (-lam * s) • S.semigroup s.toNNReal g) = _
  rw [← (innerSL ℝ φ).integral_comp_comm (S.integrableOn_laplace hlam g)]
  simp [innerSL_apply_apply, real_inner_comm]

end FormData

end CutoffRigidity.Riemann.Diff
