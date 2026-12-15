/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Rectangles
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.CubeGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.BridgeGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean

/-! # A favorable chain along one segment -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set Metric
open FPPFluctuations.Strip FPPFluctuations.Slab
open scoped ENNReal Pointwise BigOperators

namespace FPPFluctuations.Fast

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The closed width-`b` neighborhood of a segment, given by a Minkowski sum. -/
def fastSegmentTube (a d : Pt 1) (b : ℝ) : Set (Pt 1) :=
  segment ℝ a d + closedBall 0 b

theorem fast_isCompact_segmentTube (a d : Pt 1) (b : ℝ) :
    IsCompact (fastSegmentTube a d b) := by
  have hc : IsCompact (segment ℝ a d) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  exact hc.add (isCompact_closedBall _ _)

theorem fast_convex_segmentTube (a d : Pt 1) (b : ℝ) :
    Convex ℝ (fastSegmentTube a d b) :=
  (convex_segment a d).add (convex_closedBall _ _)

theorem fast_passTime_le_dist (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M)
    (ω : X.Ω) (a d : Pt 1) : X.passTime ω a d ≤ M * dist a d := by
  obtain ⟨m, _, hm, h⟩ := X.bounds
  simpa only [Setting.passTime, ← Infra.TimeConstant.passage_eq_surface] using
    (Infra.TimeConstant.passage_bounds hm.le (fun x => ⟨(h ω x).1, hM ω x⟩) a d).2

theorem fast_passTime_chain (X : Setting.{u} 1) (ω : X.Ω) (p : ℕ → Pt 1) (n : ℕ)
    (B : ℕ → ℝ) (hB : ∀ i < n, X.passTime ω (p i) (p (i + 1)) ≤ B i) :
    X.passTime ω (p 0) (p n) ≤ ∑ i ∈ Finset.range n, B i := by
  induction n with
  | zero =>
    obtain ⟨_, M, _, hM⟩ := X.bounds
    simpa only [Finset.range_zero, Finset.sum_empty, dist_self, mul_zero] using
      fast_passTime_le_dist X (M := M) (fun ω x => (hM ω x).2) ω (p 0) (p 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (Infra.TimeConstant.setting_passTime_triangle X ω _ _ _).trans
      (add_le_add (ih fun i hi => hB i (Nat.lt_succ_of_lt hi)) (hB n (Nat.lt_succ_self _)))

private theorem fast_proper_symm {g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1} (hg : IsProperRigidMotion g) :
    IsProperRigidMotion g.symm := by
  change LinearMap.det (g.linearIsometryEquiv.toLinearEquiv.symm : Pt 1 →ₗ[ℝ] Pt 1) = 1
  rw [LinearEquiv.det_coe_symm]
  change (LinearMap.det (g.linear : Pt 1 →ₗ[ℝ] Pt 1))⁻¹ = 1
  rw [show LinearMap.det (g.linear : Pt 1 →ₗ[ℝ] Pt 1) = 1 from hg, inv_one]

private theorem fast_proper_shift_trans (g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1)
    (hg : IsProperRigidMotion g) (v : Pt 1) :
    IsProperRigidMotion ((AffineIsometryEquiv.constVAdd ℝ (Pt 1) v).trans g) := hg

private theorem fast_inter_disjoint_of_lon {A B : Set (Pt 1)} {a : ℝ}
    (hA : ∀ x ∈ A, Pt.lon x ≤ a) (hB : ∀ x ∈ B, a ≤ Pt.lon x) :
    Disjoint (interior A) (interior B) :=
  Proofs.Gain.Bridge.disjoint_interior_of_null_inter
    (measure_mono_null (fun x hx => le_antisymm (hA x hx.1) (hB x hx.2))
      (Proofs.Gain.Bridge.volume_lon_eq a))

private theorem fast_axis_dist (a d : ℝ) :
    dist (a • (e₁ : Pt 1)) (d • (e₁ : Pt 1)) = |a - d| :=
  Infra.TimeConstant.dist_smul_e₁ a d

private theorem fast_axis_residual (x : Pt 1) :
    ‖x - Pt.lon x • (e₁ : Pt 1)‖ ≤ |trv x| := by
  suffices h : ‖x - Pt.lon x • (e₁ : Pt 1)‖ ≤ Real.sqrt (↑(1 : ℕ)) * |trv x| by
    simpa only [Nat.cast_one, Real.sqrt_one, one_mul] using h
  apply Proofs.Profiles.norm_le_of_lon_zero (abs_nonneg _)
  · rw [Pt.lon_sub, Pt.lon_smul, Pt.lon_e₁, mul_one, sub_self]
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj, Pt.tr_sub_apply, Pt.tr_smul_apply, Pt.tr_e₁_apply, mul_zero, sub_zero]
    exact le_rfl

/-- A finite chain of end-to-end favorable rectangles gives a favorable event
in a fixed-width tube, with a single rectangle length of additive error. -/
theorem exists_fast_segment_event (X : Setting.{u} 1) {M s b k : ℝ}
    (hM : X.IsUpperBound M) (hM0 : 0 ≤ M) (hs : 0 < s) (hk : k ≤ 1)
    {G : Set X.Ω} (hG : MeasurableSet[X.info (rectE1 s b)] G) (hp : 0 < X.P G)
    (hc : ∀ᵐ ω ∂X.P, ω ∈ G → X.passTime ω 0 (s • e₁) ≤ (1 - k) * s)
    (a d : Pt 1) :
    ∃ A : Set X.Ω, MeasurableSet[X.info (fastSegmentTube a d b)] A ∧ 0 < X.P A ∧
      ∀ᵐ ω ∂X.P, ω ∈ A → X.passTime ω a d ≤ (1 - k) * dist a d + M * s := by
  classical
  let L := dist a d
  let n := ⌊L / s⌋₊
  have hns : (n : ℝ) * s ≤ L := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hsL : L < ((n : ℝ) + 1) * s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (L / s))
  obtain ⟨g, hg, ha, hd⟩ := Proofs.Profiles.exists_properRigidMotion (m := 1) le_rfl a d
  let f (i : ℕ) : Pt 1 := g (((i : ℝ) * s) • e₁)
  let t (i : Fin n) : Pt 1 ≃ᵃⁱ[ℝ] Pt 1 :=
    (AffineIsometryEquiv.constVAdd ℝ (Pt 1) (((i : ℝ) * s) • e₁)).trans g
  let R (i : Fin n) : Set (Pt 1) := t i '' rectE1 s b
  have ht (i : Fin n) (x : Pt 1) : t i x = g (((i : ℝ) * s) • e₁ + x) := rfl
  have hfa : f 0 = a := by simpa only [f, Nat.cast_zero, zero_mul, zero_smul] using ha
  have hstart (i : Fin n) : t i 0 = f i := by rw [ht, add_zero]
  have hend (i : Fin n) : t i (s • e₁) = f (i + 1) := by
    rw [ht, ← add_smul]
    simp only [f, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hR_sub (i : Fin n) : R i ⊆ fastSegmentTube a d b := by
    rintro y ⟨x, ⟨hx0, hxs, hxb⟩, rfl⟩
    let l := (i : ℝ) * s + Pt.lon x
    have hl0 : 0 ≤ l := add_nonneg (by positivity) hx0
    have hlL : l ≤ L := by
      calc
        l ≤ ((i : ℝ) + 1) * s := by dsimp [l]; linarith
        _ ≤ (n : ℝ) * s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hs.le
        _ ≤ L := hns
    let z := g (l • e₁)
    have hz : z ∈ segment ℝ a d := by
      have himage := image_segment ℝ g.toAffineEquiv.toAffineMap (0 : Pt 1) (L • e₁)
      change g '' segment ℝ 0 (L • e₁) = segment ℝ (g 0) (g (L • e₁)) at himage
      rw [← ha, ← hd, ← himage]
      refine ⟨l • e₁, ?_, rfl⟩
      by_cases hL : L = 0
      · have : l = 0 := le_antisymm (hL ▸ hlL) hl0
        rw [this, zero_smul]
        exact left_mem_segment ℝ _ _
      · rw [segment_eq_image_lineMap]
        refine ⟨l / L, ⟨div_nonneg hl0 dist_nonneg, (div_le_one (lt_of_le_of_ne dist_nonneg
          (Ne.symm hL))).mpr hlL⟩, ?_⟩
        rw [AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul,
          div_mul_cancel₀ _ hL]
    refine ⟨z, hz, t i x - z, ?_, add_sub_cancel _ _⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, ht, show z = g (l • e₁) from rfl,
      g.isometry.dist_eq, dist_eq_norm]
    have heq : (((i : ℝ) * s) • (e₁ : Pt 1) + x) - l • e₁ = x - Pt.lon x • e₁ := by
      dsimp [l]
      rw [add_smul]
      abel
    rw [heq]
    exact (fast_axis_residual x).trans hxb
  have hR_closed (i : Fin n) : IsClosed (R i) :=
    (t i).toHomeomorph.isClosedMap _ (fast_isClosed_rectE1 s b)
  have hR_conv (i : Fin n) : Convex ℝ (R i) :=
    (fast_convex_rectE1 s b).affine_image (t i).toAffineEquiv.toAffineMap
  have hR_disj : Pairwise (Function.onFun Disjoint fun i => interior (R i)) := by
    suffices h : ∀ i j : Fin n, i < j → Disjoint (interior (R i)) (interior (R j)) by
      intro i j hij
      exact (lt_or_gt_of_ne hij).elim (h i j) fun hji => (h j i hji).symm
    intro i j hij
    let Q (i : Fin n) : Set (Pt 1) := (fun x : Pt 1 => ((i : ℝ) * s) • e₁ + x) '' rectE1 s b
    have hQ (i : Fin n) : R i = g '' Q i := by
      rw [image_image]
      rfl
    have he (i : Fin n) : interior (R i) = g '' interior (Q i) := by
      rw [hQ]
      exact (g.toHomeomorph.image_interior _).symm
    rw [he, he]
    apply disjoint_image_of_injective g.injective
    refine fast_inter_disjoint_of_lon (a := (j : ℝ) * s) ?_ ?_
    · rintro x ⟨y, ⟨_, hy, _⟩, rfl⟩
      rw [Pt.lon_add, Pt.lon_smul, Pt.lon_e₁, mul_one]
      have h := mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ (j : ℝ) by exact_mod_cast hij) hs.le
      linarith
    · rintro x ⟨y, ⟨hy, _, _⟩, rfl⟩
      rw [Pt.lon_add, Pt.lon_smul, Pt.lon_e₁, mul_one]
      exact le_add_of_nonneg_right hy
  choose A hA hpos hcost using fun i : Fin n => fast_rectangle_event_move X hG hp hc (t i)
    (fast_proper_symm (fast_proper_shift_trans g hg _))
  refine ⟨⋂ i, A i, MeasurableSet.iInter (fun i => X.info_mono (hR_sub i) _ (hA i)),
    fast_intersection_pos X R hR_closed hR_conv hR_disj A hA hpos, ?_⟩
  filter_upwards [ae_all_iff.mpr hcost] with ω hω hmem
  have hstep (i : ℕ) (hi : i < n) :
      X.passTime ω (f i) (f (i + 1)) ≤ (1 - k) * s := by
    let j : Fin n := ⟨i, hi⟩
    have h := hω j (mem_iInter.mp hmem j)
    rwa [hstart, hend] at h
  have hfirst := fast_passTime_chain X ω f n (fun _ => (1 - k) * s) hstep
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hfa] at hfirst
  have hlast : X.passTime ω (f n) d ≤ M * s := by
    apply (fast_passTime_le_dist X hM _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ hM0
    rw [← hd, show f n = g (((n : ℝ) * s) • e₁) from rfl, g.isometry.dist_eq,
      fast_axis_dist, abs_of_nonpos (sub_nonpos.mpr hns)]
    linarith only [hsL]
  refine (Infra.TimeConstant.setting_passTime_triangle X ω a (f n) d).trans
    ((add_le_add hfirst hlast).trans ?_)
  rw [← mul_assoc, mul_comm (n : ℝ) (1 - k), mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hns (sub_nonneg.mpr hk)) le_rfl

end FPPFluctuations.Fast
