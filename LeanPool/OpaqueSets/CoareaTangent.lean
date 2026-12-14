/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-! Local Hausdorff area of a nonlinear immersion. A strictly differentiable
chart with injective derivative distorts every sufficiently small patch by
its tangent Jacobian up to an arbitrarily small multiplicative error. Both
the domain dimension and ambient codimension are arbitrary. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Function
open scoped ENNReal NNReal Topology

/-- A comparison of pairwise distances between two parametrizations gives
a comparison of Hausdorff measures, including for nonmeasurable patches. -/
theorem hmeasure_image_le_of_dist_le {X : Type*} [Nonempty X] {n p : ℕ}
    (k : ℕ) {T : Set X} (f : X → Space n) (g : X → Space p) {C : ℝ≥0}
    (h : ∀ x ∈ T, ∀ y ∈ T, dist (f x) (f y) ≤ C * dist (g x) (g y)) :
    hmeasure k (f '' T) ≤ (C : ℝ≥0∞) ^ k * hmeasure k (g '' T) := by
  classical
  let F : Space p → Space n := fun z => f (invFunOn g T z)
  have hF : LipschitzOnWith C F (g '' T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [F, invFunOn_eq hu, invFunOn_eq hv] using
      h _ (invFunOn_mem hu) _ (invFunOn_mem hv)
  have him : F '' (g '' T) = f '' T := by
    rw [Set.image_image]
    apply Set.image_congr
    intro x hx
    apply dist_le_zero.mp
    simpa only [F, invFunOn_apply_eq (f := g) hx, dist_self, mul_zero] using
      h (invFunOn g T (g x)) (invFunOn_apply_mem hx) x hx
  rw [← him]
  simp only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm ((C : ℝ≥0∞) ^ k)]
  apply mul_le_mul_of_nonneg_left _ bot_le
  simpa only [ENNReal.rpow_natCast] using hF.hausdorffMeasure_image_le (Nat.cast_nonneg k)

/-- Tangent-area estimates on *all subsets* of a neighborhood of an
immersed point. In particular the constants can be taken arbitrarily close
to one. A continuously differentiable immersion has a strict derivative
at every point. No surface-area or coarea identity is assumed. -/
theorem local_area_of_strict_immersion {k n : ℕ} (f : Space k → Space n)
    {x : Space k} (A : Space k →L[ℝ] Space n) (hf : HasStrictFDerivAt f A x)
    (hinj : Function.Injective A) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ T ⊆ U,
      hmeasure k (f '' T) ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ k *
        (ENNReal.ofReal A.toLinearMap.normDet * volume T) ∧
      ENNReal.ofReal A.toLinearMap.normDet * volume T ≤
        ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ k * hmeasure k (f '' T) := by
  obtain ⟨K, hK, hanti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj
  let q : ℝ≥0 := ε / (1 + ε)
  let c : ℝ≥0 := q / K
  have hc : 0 < c := by dsimp [c, q]; positivity
  have hck : (c : ℝ) * K = q := by exact_mod_cast div_mul_cancel₀ q hK.ne'
  have hq : (1 + (ε : ℝ)) * (q : ℝ) = ε := by
    dsimp [q]
    field_simp [show 1 + (ε : ℝ) ≠ 0 by positivity]
  have hqe : (q : ℝ) ≤ ε := by
    dsimp [q]
    exact div_le_self ε.coe_nonneg (by linarith [ε.coe_nonneg])
  obtain ⟨U, hxU, happ⟩ := hf.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨U, hxU, ?_⟩
  intro T hT
  have hdist (u : Space k) (hu : u ∈ T) (v : Space k) (hv : v ∈ T) :
      dist (f u) (f v) ≤ (1 + (ε : ℝ)) * dist (A u) (A v) ∧
      dist (A u) (A v) ≤ (1 + (ε : ℝ)) * dist (f u) (f v) := by
    have herr : ‖f u - f v - A (u - v)‖ ≤ (q : ℝ) * ‖A (u - v)‖ := by
      calc
        _ ≤ (c : ℝ) * ‖u - v‖ := happ u (hT hu) v (hT hv)
        _ ≤ (c : ℝ) * ((K : ℝ) * ‖A (u - v)‖) :=
          mul_le_mul_of_nonneg_left (A.bound_of_antilipschitz hanti _) c.coe_nonneg
        _ = _ := by rw [← mul_assoc, hck]
    have hup := (norm_le_norm_add_norm_sub' (f u - f v) (A (u - v))).trans
      (add_le_add le_rfl herr)
    have hlo := (norm_le_norm_add_norm_sub (f u - f v) (A (u - v))).trans
      (add_le_add le_rfl herr)
    have hscale := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1 + (ε : ℝ) by positivity)
    rw [mul_add, ← mul_assoc, hq] at hscale
    simp only [dist_eq_norm, ← A.map_sub]
    constructor
    · calc
        _ ≤ ‖A (u - v)‖ + (q : ℝ) * ‖A (u - v)‖ := hup
        _ ≤ ‖A (u - v)‖ + (ε : ℝ) * ‖A (u - v)‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hqe (norm_nonneg _))
        _ = _ := by ring
    · linarith
  have hA : hmeasure k (A '' T) = ENNReal.ofReal A.toLinearMap.normDet * volume T := by
    change hmeasure k (A.toLinearMap '' T) = _
    simpa only [hmeasure, finrank_euclideanSpace_fin] using
      A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume T
  rw [← hA]
  constructor
  · apply hmeasure_image_le_of_dist_le k f A
    intro u hu v hv
    simpa only [NNReal.coe_add, NNReal.coe_one] using (hdist u hu v hv).1
  · apply hmeasure_image_le_of_dist_le k A f
    intro u hu v hv
    simpa only [NNReal.coe_add, NNReal.coe_one] using (hdist u hu v hv).2

end OpaqueSets
