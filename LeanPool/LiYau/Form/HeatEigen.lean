/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SharpDecay
public import LeanPool.LiYau.Form.HeatUniqueness

/-! # Eigenvectors and their continuous representatives -/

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

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r : ℝ}


include h in
omit [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] [SigmaFinite μ] in
theorem heat_eigen_iff : D.HasOperator v (r • v) ↔
    ∀ t > 0, h.heat t v = exp (-r*t) • v := by
  constructor
  · intro l t ht
    let u : ℝ → Lp ℝ 2 μ := fun t => exp (-r*t) • v
    have e : h.heat (t-0) (u 0) = u t := by
      apply h.strong_unique ht (by unfold u;fun_prop)
      intro s _
      refine ⟨exp (-r*s) • r • v,?_,?_⟩
      · rw [h.operator_selfadjoint]
        intro x y g
        unfold u
        rw [real_inner_smul_left,h.operator_symm l g,real_inner_smul_left]
      have d := (((hasDerivAt_id' s).const_mul (-r)).exp).smul_const v
      convert d using 1
      simp only [mul_one,smul_smul,mul_neg,neg_smul]
    simpa [u] using e
  intro l
  rw [← h.generator_iff]
  have d : HasDerivAt (fun t => exp (-r*t) • v) (-(r • v)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-r)).exp).smul_const v
  apply d.hasDerivWithinAt.congr _ (by simp [h.heat_zero])
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with e|e
  · subst t; simp [h.heat_zero]
  exact l t e

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
include K in
theorem continuous_eigen [μ.IsOpenPosMeasure] (e : D.HasOperator v (r • v)) :
    ∃ f : X → ℝ, Continuous f ∧ ⇑v =ᵐ[μ] f ∧
      ∀ t > 0, ∀ x, (∫ y, p t x y * f y ∂μ) = exp (-r*t) * f x := by
  have a := (heat_eigen_iff h).mp e
  let c := exp (-r*1)
  let f := fun x => c⁻¹ * ∫ y, p 1 x y * v y ∂μ
  have j : Continuous f := continuous_const.mul (K.pair_continuous one_pos
    (v:=v) EventuallyEq.rfl)
  have i : ⇑v =ᵐ[μ] f := by
    have b := K.represents 1 one_pos v
    rw [a 1 one_pos] at b
    filter_upwards [b,Lp.coeFn_smul c v] with x hx hy
    exact (inv_mul_cancel_left₀ (exp_pos (-r*1)).ne' (v x)).symm.trans
      (congrArg (c⁻¹ * ·) (hy.symm.trans hx))
  refine ⟨f,j,i,fun t ht x => ?_⟩
  have b := K.heat_version ht v
  rw [a t ht] at b
  have y : (fun x => ∫ y, p t x y * f y ∂μ) =ᵐ[μ] fun x => exp (-r*t) * f x := by
    filter_upwards [b,Lp.coeFn_smul (exp (-r*t)) v,i] with z hz h k
    rw [K.pair_eq ht z i,← hz,h,Pi.smul_apply,smul_eq_mul,k]
  exact congrFun (Measure.eq_of_ae_eq y (K.pair_continuous ht i) (continuous_const.mul j)) x

end Kernel
end
end LiYau.FormData.IsDirichlet
