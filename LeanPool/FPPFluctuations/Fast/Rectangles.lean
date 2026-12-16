/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SetVersion
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation
import Mathlib.Analysis.Convex.Measure

/-! # Favorable events in finite families of rectangles -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Slab
open scoped ENNReal

namespace FPPFluctuations.Fast

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

theorem fast_isClosed_rectE1 (s b : ℝ) : IsClosed (rectE1 s b) :=
  (isClosed_le continuous_const Pt.continuous_lon).inter
    ((isClosed_le Pt.continuous_lon continuous_const).inter
      (isClosed_le (Infra.Slab.continuous_tr_apply 0).abs continuous_const))

theorem fast_convex_rectE1 (s b : ℝ) : Convex ℝ (rectE1 s b) := by
  intro x hx y hy a c ha hc hac
  change 0 ≤ Pt.lon x ∧ Pt.lon x ≤ s ∧ |Pt.tr x 0| ≤ b at hx
  change 0 ≤ Pt.lon y ∧ Pt.lon y ≤ s ∧ |Pt.tr y 0| ≤ b at hy
  change 0 ≤ Pt.lon (a • x + c • y) ∧ Pt.lon (a • x + c • y) ≤ s ∧
    |Pt.tr (a • x + c • y) 0| ≤ b
  rw [Pt.lon_add, Pt.lon_smul, Pt.lon_smul, Pt.tr_add_apply, Pt.tr_smul_apply, Pt.tr_smul_apply]
  have hlin {l v w u : ℝ} (hv : v ∈ Icc l u) (hw : w ∈ Icc l u) :
      a * v + c * w ∈ Icc l u := by
    constructor
    · calc
        l = a * l + c * l := by rw [← add_mul, hac, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hv.1 ha) (mul_le_mul_of_nonneg_left hw.1 hc)
    · calc
        a * v + c * w ≤ a * u + c * u :=
          add_le_add (mul_le_mul_of_nonneg_left hv.2 ha) (mul_le_mul_of_nonneg_left hw.2 hc)
        _ = u := by rw [← add_mul, hac, one_mul]
  exact ⟨(hlin ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩).1,
    (hlin ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩).2,
    abs_le.mpr (hlin (abs_le.mp hx.2.2) (abs_le.mp hy.2.2))⟩

private theorem fast_rect_endpoints {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (0 : Pt 1) ∈ rectE1 s b ∧ s • (e₁ : Pt 1) ∈ rectE1 s b := by
  constructor
  · simpa only [rectE1, mem_ofPred_eq, trv, Pt.lon_zero, Pt.tr_zero_apply, abs_zero, le_refl,
      true_and] using And.intro hs hb
  · have he : Pt.tr (e₁ : Pt 1) 0 = 0 := rfl
    simp only [rectE1, mem_ofPred_eq, trv, Pt.lon_smul, Pt.lon_e₁, mul_one, le_refl,
      Pt.tr_smul_apply, he, mul_zero, abs_zero, hs, hb, and_self]

/-- Condition (S) gives an interior-measurable event with a pathwise free-time upper bound a.e. -/
theorem exists_fast_rectangle_event (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M)
    (hS : CondS X M) :
    ∃ s b k : ℝ, 0 < s ∧ 0 < b ∧ 0 < k ∧
      ∃ G : Set X.Ω, MeasurableSet[X.info (rectE1 s b)] G ∧ 0 < X.P G ∧
        ∀ᵐ ω ∂X.P, ω ∈ G → X.passTime ω 0 (s • e₁) ≤ (1 - k) * s := by
  obtain ⟨s, b, k, hs, hb, hk, hp⟩ := hS
  have hc := fast_isClosed_rectE1 s b
  have hv := fast_convex_rectE1 s b
  obtain ⟨h0, h1⟩ := fast_rect_endpoints hs.le hb.le
  obtain ⟨V, _, _, hV, hVae⟩ := Infra.Slab.exists_setTime_version X hM hc hv
  let G : Set X.Ω := {ω | V ω (0, s • e₁) < (1 - k) * s}
  have hG : MeasurableSet[X.info (interior (rectE1 s b))] G :=
    measurableSet_lt ((measurable_pi_apply _).comp hV) measurable_const
  refine ⟨s, b, k, hs, hb, hk, G, X.info_mono interior_subset _ hG, ?_, ?_⟩
  · refine (measure_congr ?_).trans_gt hp
    filter_upwards [hVae] with ω hω
    simp only [G, mem_ofPred_eq, hω 0 h0 (s • e₁) h1]
  · filter_upwards [hVae] with ω hω hmem
    have hh : V ω (0, s • e₁) < (1 - k) * s := hmem
    rw [hω 0 h0 (s • e₁) h1] at hh
    exact (X.passTime_le_setTime hM hc hv ω h0 h1).trans hh.le

/-- A positive-probability rectangle event transports under an orientation-preserving motion. -/
theorem fast_rectangle_event_move (X : Setting.{u} 1) {s b c : ℝ} {G : Set X.Ω}
    (hG : MeasurableSet[X.info (rectE1 s b)] G) (hp : 0 < X.P G)
    (hc : ∀ᵐ ω ∂X.P, ω ∈ G → X.passTime ω 0 (s • e₁) ≤ c)
    (g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1) (hg : IsProperRigidMotion g.symm) :
    ∃ A : Set X.Ω, MeasurableSet[X.info (g '' rectE1 s b)] A ∧ 0 < X.P A ∧
      ∀ᵐ ω ∂X.P, ω ∈ A → X.passTime ω (g 0) (g (s • e₁)) ≤ c := by
  have himg : g.symm '' (g '' rectE1 s b) = rectE1 s b := by
    rw [image_image]
    simp
  have hmp := X.measurePreserving_act g.symm hg
  refine ⟨X.act g.symm ⁻¹' G, Proofs.Gain.measurableSet_info_preimage_act X hg (himg.symm ▸ hG),
    ?_, ?_⟩
  · rwa [hmp.measure_preimage ((X.info_le _) _ hG).nullMeasurableSet]
  · filter_upwards [hmp.quasiMeasurePreserving.ae hc] with ω hω hmem
    have h := hω hmem
    exact (Infra.TimeConstant.setting_passTime_covariant X g.symm hg ω (g 0) (g (s • e₁))).ge.trans
      (by simpa only [AffineIsometryEquiv.symm_apply_apply] using h)

/-- The finite intersection of favorable events in pairwise interior-disjoint closed convex sets. -/
theorem fast_intersection_pos (X : Setting.{u} 1) {ι : Type} [Finite ι]
    (R : ι → Set (Pt 1)) (hclosed : ∀ i, IsClosed (R i)) (hconv : ∀ i, Convex ℝ (R i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => interior (R i)))
    (A : ι → Set X.Ω) (hA : ∀ i, MeasurableSet[X.info (R i)] (A i))
    (hp : ∀ i, 0 < X.P (A i)) :
    0 < X.P (⋂ i, A i) := by
  let := Fintype.ofFinite ι
  rw [(X.iIndep_info ι R (fun i => (hclosed i).measurableSet)
    (fun i => (hconv i).addHaar_frontier volume) hdisj).meas_iInter hA]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne')

end FPPFluctuations.Fast
