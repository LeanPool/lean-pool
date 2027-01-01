/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PoincareKernel
public import LeanPool.LiYau.Form.PatchClosed
public import LeanPool.LiYau.L2Version

/-! # Joint versions of kernel slopes and uniform form continuity -/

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

variable {a b : F} {g : X → ℝ}
omit [CompleteSpace X] [μ.IsOpenPosMeasure]

theorem gamma_integral (e : ⇑(D.j a) =ᵐ[μ] f) :
    (∫⁻ x, ENNReal.ofReal (h.localGamma d f x) ∂μ) = ENNReal.ofReal (D.energy a a) := by
  obtain ⟨j,r⟩ := h.localGamma_energy d e
  rw [r,ofReal_integral_eq_lintegral_ofReal j (Eventually.of_forall (h.localGamma_nonneg d f))]

theorem gamma_distance (e : ⇑(D.j a) =ᵐ[μ] f) (j : ⇑(D.j b) =ᵐ[μ] g) :
    (∫⁻ x, ENNReal.ofReal (h.localGamma d (fun x => f x - g x) x) ∂μ) ≤
      ENNReal.ofReal (dist a b ^ 2) := by
  have q : ⇑(D.j (a-b)) =ᵐ[μ] fun x => f x - g x := by
    rw [map_sub]
    filter_upwards [e,j,Lp.coeFn_sub (D.j a) (D.j b)] with x he hj hx
    rw [hx,Pi.sub_apply,he,hj]
  rw [h.gamma_integral d q,dist_eq_norm,h.graph]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

namespace Kernel

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem column_rep (ht : 0 < t) (y : X) :
    ⇑(D.j (K.formRow 0 t y)) =ᵐ[μ] fun x => p t x y :=
  (K.row_rep h ht y).trans (Eventually.of_forall (K.symm _ ht y))

include K in
theorem slope_version (ht : 0 < t) :
    ∃ G : X → X → ℝ, Measurable (Function.uncurry G) ∧
      ∀ y, ∀ᵐ z ∂μ, G z y = Real.sqrt (h.localGamma d (fun w => p t w y) z) := by
  cases isEmpty_or_nonempty X with
  | inl a => exact ⟨fun _ _ => 0,measurable_const,fun y => isEmptyElim y⟩
  | inr a =>
    obtain ⟨u,i,e⟩ := parametric_L2_version
      ((h.formSlope_lipschitz d).continuous.comp (K.formRow_continuous 0 ht))
    refine ⟨fun z y => |u y z|,(i.comp measurable_swap).abs,fun y => ?_⟩
    filter_upwards [e y,h.localGamma_global d (K.column_rep h ht y)] with z hz he
    rw [he,formGamma,Real.sqrt_sq_eq_abs,← hz]
    rfl

include K in
theorem kernel_ucont (ht : 0 < t) {S : Set X} (k : IsCompact S) {ε : ℝ} (pε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ S, ∀ z ∈ S, dist y z < δ →
      (∫⁻ x, ENNReal.ofReal (h.localGamma d (fun x => p t x y - p t x z) x) ∂μ) ≤
        ENNReal.ofReal ε := by
  obtain ⟨δ,pδ,j⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous (K.formRow_continuous 0 ht).continuousOn)
    (Real.sqrt ε) (by positivity)
  refine ⟨δ,pδ,fun y hy z hz i => ?_⟩
  apply (h.gamma_distance d (K.column_rep h ht y) (K.column_rep h ht z)).trans
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ dist_nonneg (j y hy z hz i).le 2).trans_eq
    (Real.sq_sqrt pε.le))

end Kernel
end
end LiYau.FormData.IsDirichlet
