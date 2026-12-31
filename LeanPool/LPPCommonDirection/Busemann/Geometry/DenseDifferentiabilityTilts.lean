/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.ProbabilityBasics.Analysis.DenseConcaveDifferentiability
public import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.ShapeProfileCalculus
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeCoordinateTilts
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportIdentities
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Dense differentiability directions

Every open interval of interior directions contains a differentiability point of the shape. We
select a countable dense family and identify its supporting tilts with negative gradients, as in
Theorem 2.1(i) of arXiv:1510.00860v1.
-/

@[expose] public section
open Set LPPDifferentiability
open scoped NNReal

namespace LPP.Busemann

/-- Every open interval of interior directions contains a point where the shape,
extended to the plane, is differentiable. This gives the dense directions in
the proof of Theorem 2.1(i) of arXiv:1510.00860v1. -/
theorem exists_differentiable_direction_between
    (g : Quadrant → ℝ)
    (hconc : ∀ (x y : Quadrant) (r s : ℝ≥0), r + s = 1 →
      (r : ℝ) * g x + (s : ℝ) * g y ≤ g (r • x + s • y))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ ξ : InteriorDirection, (ξ.val.1 : ℝ) ∈ Ioo a b ∧
      DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion ξ.val) := by
  have hc := concaveOn_quadrantExtension_profile g hconc 0
  have hc' : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => quadrantExtension g (t, 1 - t)) := by
    simpa only [neg_zero, zero_add, sub_zero] using hc
  obtain ⟨t, ht, hdiff⟩ := exists_differentiableAt_of_concaveOn_Icc _ hc' a b ha hb hab
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 hb
  let ξ : InteriorDirection := ⟨(Real.toNNReal t, Real.toNNReal (1 - t)), by
    constructor
    · exact Real.toNNReal_pos.mpr ht0
    constructor
    · exact Real.toNNReal_pos.mpr (sub_pos.mpr ht1)
    · rw [Real.coe_toNNReal _ ht0.le, Real.coe_toNNReal _ (sub_nonneg.mpr ht1.le)]
      ring⟩
  refine ⟨ξ, ?_, ?_⟩
  · simpa only [ξ, Real.coe_toNNReal _ ht0.le] using ht
  · have hshift : DifferentiableAt ℝ
        (fun h : ℝ => quadrantExtension g (t + h, 1 - t - h)) 0 := by
      have htrans : DifferentiableAt ℝ (fun h : ℝ => t + h) 0 :=
        differentiableAt_id.const_add t
      have hdiff' : DifferentiableAt ℝ
          (fun t : ℝ => quadrantExtension g (t, 1 - t)) (t + 0) := by
        simpa only [add_zero] using hdiff
      have h := hdiff'.comp (0 : ℝ) htrans
      change DifferentiableAt ℝ
        (fun x : ℝ => quadrantExtension g (t + x, 1 - (t + x))) 0 at h
      have heq : (fun x : ℝ => quadrantExtension g (t + x, 1 - (t + x))) =
          (fun x : ℝ => quadrantExtension g (t + x, 1 - t - x)) := by
        funext x
        apply congrArg (quadrantExtension g)
        apply Prod.ext
        · rfl
        · ring
      rw [heq] at h
      exact h
    have hambient := (differentiableAt_profile_iff_quadrantExtension g hhom t ht0 ht1).1 hshift
    have hpoint : quadrantInclusion ξ.val = (t, 1 - t) := by
      change quadrantInclusion (toQuadrant (t, 1 - t)) = (t, 1 - t)
      exact quadrantInclusion_toQuadrant (t, 1 - t) ht0.le (sub_nonneg.mpr ht1.le)
    rw [hpoint]
    exact hambient

/-- There is a countable dense sequence of directions where the shape extended
to the plane is differentiable. This is the dense subset of differentiability
directions used in the proof of Theorem 2.1(i) of arXiv:1510.00860v1. -/
theorem exists_dense_differentiability_directions
    (g : Quadrant → ℝ)
    (hconc : ∀ (x y : Quadrant) (r s : ℝ≥0), r + s = 1 →
      (r : ℝ) * g x + (s : ℝ) * g y ≤ g (r • x + s • y))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z) :
    ∃ D : ℕ → InteriorDirection, DenseRange D ∧
      ∀ n, DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion (D n).val) := by
  classical
  let e := directionCoordinateHomeomorph
  let S : Set (Set.Ioo (0 : ℝ) 1) := {t |
    DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion (e.symm t).val)}
  let : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  have hDense : Dense S := by
    apply dense_of_exists_between
    intro a b hab
    obtain ⟨ξ, hξ, hdiff⟩ := exists_differentiable_direction_between
      g hconc hhom a.val b.val a.property.1.le b.property.2.le hab
    refine ⟨e ξ, ?_, ?_, ?_⟩
    · change DifferentiableAt ℝ (quadrantExtension g)
        (quadrantInclusion (e.symm (e ξ)).val)
      rw [e.symm_apply_apply]
      exact hdiff
    · exact hξ.1
    · exact hξ.2
  obtain ⟨T, hTS, hCount, hTDense⟩ := hDense.exists_countable_dense_subset
  obtain ⟨f, hf⟩ := hCount.exists_eq_range hTDense.nonempty
  have hFDense : DenseRange f := by
    change Dense (Set.range f)
    rw [← hf]
    exact hTDense
  refine ⟨e.symm ∘ f, e.symm.surjective.denseRange.comp hFDense e.symm.continuous, ?_⟩
  intro n
  have hfn : f n ∈ T := hf.symm ▸ Set.mem_range_self n
  exact hTS hfn

/-- At a direction where the shape extended to the plane is differentiable,
every supporting tilt equals its negative gradient. This routine identification
uses the differentiability and gradient notation of Section 2.3 of arXiv:1510.00860v1. -/
theorem supporting_tilt_eq_negative_fderiv
    (g : Quadrant → ℝ)
    (hconc : ∀ (x y : Quadrant) (r s : ℝ≥0), r + s = 1 →
      (r : ℝ) * g x + (s : ℝ) * g y ≤ g (r • x + s • y))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z)
    (ξ : InteriorDirection)
    (hdiff : DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion ξ.val))
    (h : SupportTilt g) (hh : SupportsAt g ξ h.val) :
    h.val = (-((fderiv ℝ (quadrantExtension g) (quadrantInclusion ξ.val)) ((1 : ℝ), 0)),
      -((fderiv ℝ (quadrantExtension g) (quadrantInclusion ξ.val)) (0, (1 : ℝ)))) := by
  let a : ℝ := (ξ.val.1 : ℝ)
  let U1 : ℝ → ℝ := fun t => quadrantExtension g (a + t, 1 - a)
  let U2 : ℝ → ℝ := fun t => quadrantExtension g (a, 1 - a + t)
  let F := fderiv ℝ (quadrantExtension g) (quadrantInclusion ξ.val)
  have hpoint : quadrantInclusion ξ.val = (a, 1 - a) := by
    apply Prod.ext
    · rfl
    · change (ξ.val.2 : ℝ) = 1 - a
      dsimp only [a]
      linarith only [ξ.property.2.2]
  have hF : HasFDerivAt (quadrantExtension g) F (a, 1 - a) := by
    rw [← hpoint]
    exact hdiff.hasFDerivAt
  have hU1 : HasDerivAt U1 (F ((1 : ℝ), 0)) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ => (a + t, 1 - a)) ((1 : ℝ), 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add a).prodMk (hasDerivAt_const 0 (1 - a))
    have hBase : (a, 1 - a) = (a + 0, 1 - a) := by simp only [add_zero]
    exact hF.comp_hasDerivAt_of_eq 0 hcurve hBase
  have hU2 : HasDerivAt U2 (F (0, (1 : ℝ))) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ => (a, 1 - a + t)) (0, (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 a).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (1 - a))
    have hBase : (a, 1 - a) = (a, 1 - a + 0) := by simp only [add_zero]
    exact hF.comp_hasDerivAt_of_eq 0 hcurve hBase
  have hd1L := hU1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)
  have hd1R := hU1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hd2L := hU2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)
  have hd2R := hU2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hExt := coordinate_extreme_tilts_support_and_order g hconc hhom ξ
  change SupportsAt g ξ (-derivWithin U1 (Iio 0) 0, -derivWithin U2 (Ioi 0) 0) ∧
    SupportsAt g ξ (-derivWithin U1 (Ioi 0) 0, -derivWithin U2 (Iio 0) 0) ∧
    ∀ k : ℝ × ℝ, SupportsAt g ξ k →
      -derivWithin U1 (Iio 0) 0 ≤ k.1 ∧ k.1 ≤ -derivWithin U1 (Ioi 0) 0 at hExt
  rw [hd1L, hd1R, hd2L, hd2R] at hExt
  exact supporting_tilts_eq_of_first_coord_eq g ξ h.val
    (-F ((1 : ℝ), 0), -F (0, (1 : ℝ))) hhom hh hExt.1
    (le_antisymm (hExt.2.2 h.val hh).2 (hExt.2.2 h.val hh).1)

end LPP.Busemann
