/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Exterior

/-! # The flux against radial cutoffs only sees exterior energy -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
variable {R S T ε : ℝ} {a : F} {v : Lp ℝ 2 μ} {χ : X → ℝ} {U V : Set X}

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem flux_scalar (q a b : ℝ) (i : 0 ≤ a) (j : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ exp q * a + exp (-q) * b := by
  have t := sq_nonneg (exp q * Real.sqrt a - Real.sqrt b)
  rw [exp_neg]
  apply le_of_mul_le_mul_left _ (exp_pos q)
  rw [mul_add,← mul_assoc (exp q) (exp q)⁻¹,mul_inv_cancel₀ (exp_pos q).ne']
  nlinarith [Real.sq_sqrt i,Real.sq_sqrt j,
    mul_nonneg (sq_nonneg (exp q)) i,
    congrArg (fun r : ℝ => (exp q)^2*r) (Real.sq_sqrt i)]

omit [μ.IsOpenPosMeasure] in
include m in
theorem flux_cutoff (o : X) (p : 0 < R) (q : ℝ) {w : F}
    (i : ⇑(D.j w) =ᵐ[μ] LiYau.cutoff o R 1) (e : ⇑(D.j a) =ᵐ[μ] f) :
    |D.energy a w| ≤ exp q * (∫ x in (ball o R)ᶜ, h.localGamma d f x ∂μ) +
      exp (-q) * (μ (ball o (R+2))).toReal := by
  let ψ := LiYau.cutoff o R 1
  have hs : tsupport ψ ⊆ ball o (R+2) :=
    (tsupport_cutoff p one_pos).trans (closedBall_subset_ball (by linarith))
  have k : LipschitzWith 1 ψ := by simpa [ψ] using cutoff_lip (o := o) (r := R) one_pos
  have z := (h.intrinsic_rademacher d m isOpen_univ k.lipschitzOnWith).2
  simp only [Measure.restrict_univ,NNReal.coe_one,one_pow] at z
  have t := h.gamma_vanish d (χ := ψ) isOpen_ball (c := 1) (fun _ hx => cutoff_one hx)
  have r := h.gamma_vanish d (χ := ψ) (isClosed_tsupport ψ).isOpen_compl (c := 0)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨b,hb⟩ := h.localGamma_energy d e
  obtain ⟨j,hj⟩ := h.localBilin_mass d e i
  have hfin : μ (ball o (R+2)) ≠ ⊤ := by
    exact (h.intrinsic_ball_finite d m o _).ne
  have l := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (C := (1:ℝ)) hfin)
  have g := b.indicator (measurableSet_ball (x := o) (ε := R)).compl
  rw [← hj,← show (∫ x, (ball o (R+2)).indicator (fun _ => (1:ℝ)) x ∂μ) =
    (μ (ball o (R+2))).toReal from integral_indicator_one measurableSet_ball,
    ← integral_indicator measurableSet_ball.compl,← integral_const_mul,← integral_const_mul,
    ← integral_add (g.const_mul _) (l.const_mul _)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae j.abs ((g.const_mul _).add (l.const_mul _))
  filter_upwards [h.localBilin_cs d f ψ,t,r,z] with x hx ht hr hz
  dsimp only [Pi.add_apply]
  by_cases a1 : x ∈ ball o R
  · rw [ht a1,Real.sqrt_zero,mul_zero] at hx
    apply hx.trans
    rw [indicator_of_notMem (notMem_compl_iff.mpr a1),mul_zero,zero_add]
    exact mul_nonneg (exp_pos _).le (indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [indicator_of_mem (mem_compl a1)]
  apply (hx.trans (flux_scalar q _ _ (h.localGamma_nonneg d _ _) (h.localGamma_nonneg d _ _))).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  by_cases a2 : x ∈ ball o (R+2)
  · rwa [indicator_of_mem a2]
  rw [indicator_of_notMem a2,hr (fun h => a2 (hs h))]

end
end LiYau.FormData.IsDirichlet
