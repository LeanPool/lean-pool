/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.HeatBump
public import LeanPool.LiYau.Group.Mean
public import LeanPool.LiYau.Form.NashData

/-! # Nash smoothing for radial test functions without a kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}
variable [SigmaFinite μ] [μ.IsOpenPosMeasure] [IsIsometricSMul X X]
  {v : Lp ℝ 2 μ} (Z : LeftForm D)
variable [LocallyCompactSpace X] [μ.Regular] (d : h.EnergyDominant)
  (m : h.Intrinsic d) [CompleteSpace X]
open Kernel

/-- A nonnegative square-integrable bump of mass at most one with bounded support and height. -/
def UnitBump (v : Lp ℝ 2 μ) : Prop :=
  Integrable v μ ∧ (∫ x, v x ∂μ) ≤ 1 ∧ (∀ᵐ x ∂μ, 0 ≤ v x) ∧
  (∃ N : ℝ, 0 ≤ N ∧ ∀ᵐ x ∂μ, v x ≤ N) ∧
  ∃ f : X → ℝ, ⇑v =ᵐ[μ] f ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ x y : X, |f x - f y| ≤ M * dist x⁻¹ y⁻¹

include Z h in
omit [IsIsometricSMul X X] [CompleteSpace X] [SecondCountableTopology X]
    [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem shift_heat (v : Lp ℝ 2 μ) (ht : 0 < t) :
    Continuous (fun z : X => Z.shift z (h.heatLift v t)) := by
  refine ((h.heatLift_continuous ht).comp (leftL2_continuous v)).congr ?_
  intro z
  apply h.injective
  simp only [Function.comp_apply,h.j_heatLift _ ht,Z.j_shift,Z.heat (h:=h) z ht.le]

include Z m in
theorem bump_nash (B : UnitBump v) (ht : 0 < t) (hr : 0 < r)
    (hc : 0 ≤ c) (H : RightControl μ r c) :
    ‖h.heat t v‖^2 ≤ r^2 * (c * D.energy (h.heatLift v t) (h.heatLift v t)) +
      2 / (μ (ball 1 r)).toReal := by
  obtain ⟨i,b,p,⟨N,n,j⟩,f,e,M,u,l⟩ := B
  obtain ⟨g,a,q⟩ := continuous_bump (h:=h) Z ht.le u e l
  have k : ∀ᵐ x ∂μ, |g x| ≤ N := by
    filter_upwards [h.heat_ceiling ht.le n j,h.heat_nonneg ht.le _ p,q] with x hx hy hz
    rwa [← hz,abs_of_nonneg hy]
  have c' (x : X) : |g x| ≤ N :=
    closure_minimal Subset.rfl (isClosed_le a.abs continuous_const) (Measure.dense_of_ae k x)
  obtain ⟨I,J⟩ := h.heat_mass ht.le i p
  have G : (∫ x, |g x| ∂μ) ≤ 1 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (J.trans b)
    filter_upwards [q,h.heat_nonneg ht.le _ p] with x hx hy
    rw [← hx,abs_of_nonneg hy]
  obtain ⟨y,r',_⟩ := h.heat_operator_estimate ht v
  have E := h.j_heatLift v ht
  rw [← E] at r'
  have Q : ⇑(D.j (h.heatLift v t)) =ᵐ[μ] g := E.symm ▸ q
  obtain ⟨A,T⟩ := sq_L2 _ q
  rw [← T]
  have C : AECover μ atTop (fun r : ℝ => ball 1 r) := aecover_ball tendsto_id
  apply le_of_tendsto (C.integral_tendsto_of_countably_generated A)
  refine Eventually.of_forall fun s => ?_
  simpa only [one_pow,mul_one] using form_group_mean_control d m Z r' Q c' a
    (shift_heat (h:=h) Z v ht) (h.intrinsic_ball_finite d m 1 s) hr (I.congr q) G hc H

end
end LiYau.FormData.IsDirichlet
