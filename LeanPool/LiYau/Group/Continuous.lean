/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.FormShift
public import LeanPool.LiYau.Form.HeatCeiling

/-! # A continuous version from essential bounds on increments under translations -/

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
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]

theorem continuous_of_left_bound (b : Measurable f) (p : 0 ≤ M)
    (e : ∀ z : X, ∀ᵐ x ∂μ, |f (z*x)-f x| ≤ M * dist (z*x)⁻¹ x⁻¹) :
    ∃ g : X → ℝ, Continuous g ∧ f =ᵐ[μ] g := by
  have q : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, |f (z*x)-f x| ≤ M * dist (z*x)⁻¹ x⁻¹ := by
    apply (Measure.ae_ae_comm (μ:=μ) (ν:=μ) (p:=fun z x =>
      |f (z*x)-f x| ≤ M * dist (z*x)⁻¹ x⁻¹) (measurableSet_le (by fun_prop) (by fun_prop))).mp
    exact Eventually.of_forall e
  let S := {x : X | ∀ᵐ y ∂μ, |f y-f x| ≤ M * dist y⁻¹ x⁻¹}
  have s : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [q] with x hx
    change ∀ᵐ y ∂μ, _
    filter_upwards [(quasiMeasurePreserving_mul_right μ x⁻¹).ae hx] with y hy
    simpa only [inv_mul_cancel_right] using hy
  have h (x y : X) (hx : x ∈ S) (hy : y ∈ S) :
      |f x - f y| ≤ M * dist x⁻¹ y⁻¹ := by
    have t : ∀ᵐ z ∂μ, |f x-f y| ≤ M * dist z⁻¹ x⁻¹ + M * dist z⁻¹ y⁻¹ := by
      filter_upwards [hx,hy] with z ha hb
      exact (abs_sub_le _ (f z) _).trans (add_le_add ((abs_sub_comm _ _).trans_le ha) hb)
    have l := closure_minimal Subset.rfl
      (isClosed_le (f:=fun _ : X => |f x-f y|)
        (g:=fun z : X => M * dist z⁻¹ x⁻¹ + M * dist z⁻¹ y⁻¹)
        continuous_const (by fun_prop)) (Measure.dense_of_ae t x)
    simpa using l
  have i : LipschitzOnWith ⟨M,p⟩ (fun x : X => f x⁻¹) (Inv.inv ⁻¹' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq,inv_inv] using! h x⁻¹ y⁻¹ hx hy
  obtain ⟨g,c,j⟩ := i.extend_real
  refine ⟨fun x => g x⁻¹,c.continuous.comp continuous_inv,?_⟩
  filter_upwards [s] with x hx
  have a : x⁻¹ ∈ Inv.inv ⁻¹' S := by simpa
  simpa only [inv_inv] using j a

end
end LiYau.FormData.IsDirichlet
