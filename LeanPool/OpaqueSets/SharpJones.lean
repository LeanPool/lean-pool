/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.AffinePlanarGap
public import LeanPool.OpaqueSets.NearTriangle
public import LeanPool.OpaqueSets.PlanarExplicitFour
public import LeanPool.OpaqueSets.QuantitativeFour
public import LeanPool.OpaqueSets.PlanarAffineNormalization
public import LeanPool.OpaqueSets.PlanarWidthFactor
public import LeanPool.OpaqueSets.PolytopeLimit
public import LeanPool.OpaqueSets.SharpUpper

/-! Quantitative planar strictness and the matching John-axis bounds. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory PlanarOpaqueSets
open scoped ENNReal

/-- A common explicit excess for all planar convex bodies between the unit
disk and the concentric disk of radius two. -/
theorem normalized_planar_explicit_gap {K : Set (Space 2)} (hK : FullBody K)
    (hin : closedBall (0 : Space 2) 1 ⊆ K) (hout : K ⊆ closedBall 0 2) :
    (1 : ℝ) / 10 ^ 700 ≤ planarJonesGap K := by
  rcases quantitative_contact_dichotomy hK.1 hin hout with hnear | hfour
  · obtain ⟨a, ha, b, hb, c, hc, _, hclose⟩ := hnear
    have hsub : convexHull ℝ ({a, b, c} : Set (Space 2)) ⊆ K :=
      convexHull_min (by simpa only [insert_subset_iff, singleton_subset_iff] using
        (show a ∈ K ∧ b ∈ K ∧ c ∈ K from ⟨ha, hb, hc⟩)) hK.2.1
    apply normalized_near_triangle_gap hK hin hout a b c hsub
    intro x hx
    obtain ⟨y, hy, hd⟩ := hclose x hx
    exact ⟨y, hy, hd.trans (by norm_num [contactScale])⟩
  · obtain ⟨x, hc, hd⟩ := hfour
    have h := four_localized_contacts_explicit_gap hK.1 hK.2.1 hin hout x hc hd
    have hf := (finite_planar_costs hK.1 (hK.2.2.mono interior_subset) hK.2.1).1
    have hb := (ENNReal.ofReal_le_iff_le_toReal hf).mp h
    have hp := planar_cauchy_real_of_polytopes polygon_cauchy_perimeter hK
    have hscale : contactScale ^ 35 = (1 : ℝ) / 10 ^ 700 := by
      rw [contactScale, div_pow, one_pow, ← pow_mul]
    rw [hscale] at hb
    unfold planarJonesGap
    apply (le_sub_iff_add_le).2
    rw [add_comm]
    exact (add_le_add (div_le_div_of_nonneg_right hp zero_le_two) le_rfl).trans hb

/-- The width/diameter estimate holds for every rectifiable planar barrier
of finite Hausdorff measure; no segment or enclosure hypothesis is imposed. -/
theorem planarWidth_unconditional : PlanarWidthEstimate (1 / 10 ^ 700) := by
  intro K B hK hr hf hop
  obtain ⟨e, Q, himage, hQ, hin, hout, _⟩ := planar_affine_normalization hK
  obtain ⟨s, hs, hmin, hfactor⟩ := planar_width_transport_factor e hin hout
  have hgap := normalized_planar_explicit_gap hQ hin hout
  have ht := unrestricted_affine_jones_transport hQ e hs hmin
  have hmul : 0 ≤ s ^ 3 / |e.linear.toLinearMap.det| := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hgap hmul
  have hconstant : 0 ≤ (1 : ℝ) / 10 ^ 700 :=
    div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  have h₂ := mul_le_mul_of_nonneg_right hfactor hconstant
  rw [← himage] at ht h₂
  have hb := ENNReal.toReal_mono hf (barrierInf_le_measure hr hop)
  change (barrierInf K).toReal ≤ (hmeasure 1).real B at hb
  have hgapK := (h₂.trans h₁).trans ht
  change (planeWidth K) ^ 2 / (8 * diam K) * ((1 : ℝ) / 10 ^ 700) ≤
    (barrierInf K).toReal - (hmeasure 1).real (frontier K) / 2 at hgapK
  generalize (1 : ℝ) / 10 ^ 700 = gap at hgapK ⊢
  calc
    _ = (planeWidth K) ^ 2 / (8 * diam K) * gap := by ring
    _ ≤ _ := hgapK.trans (sub_le_sub_right hb _)

/-- The manuscript's shape-dependent lower bound holds for every full
compact convex body and every ordered list of its John semiaxes. -/
theorem sharpLower_unconditional : SharpLowerClaim :=
  sharpLower_of_planarWidth planarWidth_unconditional

/-- The lower bound and prescribed-axis construction have the same shape dependence. -/
theorem matching_jones_shape_bounds : SharpLowerClaim ∧ MatchingConeClaim :=
  ⟨sharpLower_unconditional, matchingCone_unconditional⟩

end OpaqueSets
