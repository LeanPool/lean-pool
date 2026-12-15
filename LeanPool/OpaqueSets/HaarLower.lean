/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConvexSurface
public import LeanPool.OpaqueSets.HaarFrame
public import LeanPool.OpaqueSets.RadialProfile

/-! The sharp lower reduction with a fixed Haar law and explicit offset
ellipsoids. The charts and their gauges are chosen once for a body. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

/-- The body-dependent geometric estimates for offsets measured from the John
center. The gauge identifies the projected ellipsoid with the unit ball. The
width estimate is needed only within that ellipsoid. -/
structure HaarSectionGeometry {m : ℕ} (K : Set (Space (m + 2))) (a : Fin (m + 2) → ℝ) where
  /-- The planar chart associated with an orientation and an offset. -/
  chart : FrameOrthogonal (m + 2) → Space m → PlaneChart m
  /-- Linear coordinates identifying the projected ellipsoid with a unit ball. -/
  gauge : FrameOrthogonal (m + 2) → Space m ≃L[ℝ] Space m
  /-- A lower bound on the volume of the projected ellipsoid. -/
  projected_volume : ∀ᵐ Q ∂orthogonalHaar (m + 2),
    unitVolume m * longProduct a * haarSliceMinor m Q ≤
      volume.real ((gauge Q) ⁻¹' closedBall (0 : Space m) 1)
  /-- The section width bound at offsets within the projected ellipsoid. -/
  width : ∀ᵐ Q ∂orthogonalHaar (m + 2), ∀ᵐ y ∂(volume : Measure (Space m)),
    ‖gauge Q y‖ ≤ 1 →
      2 * shortest a * Real.sqrt (1-‖gauge Q y‖ ^ 2) ≤ planeWidth ((chart Q y) ⁻¹' K)
  /-- The section diameter bound weighted by the relevant minor. -/
  diameter : ∀ᵐ Q ∂orthogonalHaar (m + 2), ∀ᵐ y ∂(volume : Measure (Space m)),
    FullBody ((chart Q y) ⁻¹' K) →
      diam ((chart Q y) ⁻¹' K) * haarSliceMinor m Q ≤ 2 * ((m : ℝ) + 2) * penultimate a

private theorem empty_plane_width : planeWidth (∅ : Set (Space 2)) = 0 := by
  obtain ⟨v, hv⟩ := exists_norm_eq (Space 2) (zero_le_one' ℝ)
  have hs : {w : ℝ | ∃ u : Space 2, ‖u‖ = 1 ∧ w =
      sSup ((fun x : Space 2 => ⟪u, x⟫_ℝ) '' ∅) -
      sInf ((fun x : Space 2 => ⟪u, x⟫_ℝ) '' ∅)} = {0} := by
    ext w
    constructor
    · rintro ⟨u, hu, h⟩
      simpa using h
    · intro h
      exact ⟨v, hv, by simpa using h⟩
  rw [planeWidth, hs, csInf_singleton]

private theorem profile_nonnegative {r : ℝ} (hr : 0 ≤ r) : 0 ≤ squaredSectionScale r := by
  by_cases h : r ≤ 1
  · rw [squaredSectionScale, Set.indicator_of_mem (show r ∈ Iic (1 : ℝ) from h)]
    exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hr h 2)
  · rw [squaredSectionScale, Set.indicator_of_notMem (show r ∉ Iic (1 : ℝ) from h)]

private theorem width_profile_bound {r s w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : r ≤ 1 → 2 * s * Real.sqrt (1 - r ^ 2) ≤ w) :
    4 * s ^ 2 * squaredSectionScale r ≤ w ^ 2 := by
  by_cases h : r ≤ 1
  · have hnon : 0 ≤ 1 - r ^ 2 :=
      sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hr h 2)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * s * Real.sqrt (1 - r ^ 2)) (hw h) 2
    rw [mul_pow, Real.sq_sqrt hnon] at hsq
    rw [squaredSectionScale, Set.indicator_of_mem (show r ∈ Iic (1 : ℝ) from h)]
    nlinarith only [hsq]
  · rw [squaredSectionScale, Set.indicator_of_notMem (show r ∉ Iic (1 : ℝ) from h), mul_zero]
    exact sq_nonneg _

/-- The exact offset integral and Haar second moment supply the mass and
moment fields of the slicing inequality. Empty sections have zero profile by
the width estimate. -/
noncomputable def haarSliceData {m : ℕ} {K B : Set (Space (m + 2))} {a : Fin (m + 2) → ℝ}
    (hK : FullBody K) (hshort : 0 < shortest a) (hfin : hmeasure (m + 1) B ≠ ∞)
    (G : HaarSectionGeometry K a)
    (F : FixedBodyCoarea (orthogonalHaar (m + 2)) G.chart K B) :
    SliceData (FrameOrthogonal (m + 2)) (orthogonalHaar (m + 2)) K B a where
  chart := G.chart
  minor := haarSliceMinor m
  profile := fun Q y => squaredSectionScale ‖G.gauge Q y‖
  factor := F.factor
  factor_pos := F.pos
  factor_le_one := F.le_one
  minor_nonneg := haarSliceMinor_nonneg m
  profile_nonneg := by
    intro Q y
    exact profile_nonnegative (norm_nonneg _)
  barrier_finite := hfin
  boundary_finite := fullBody_surface_finite hK
  sections := by
    filter_upwards [F.regular, G.width, G.diameter] with Q hreg hwidth hdiam
    filter_upwards [hreg, hwidth, hdiam] with y hy hw hd
    have hs := width_profile_bound (norm_nonneg _) hshort.le hw
    rcases hy with ⟨hempty, hfinite⟩ | ⟨hbody, hr, hfinite, hpos⟩
    · refine Or.inl ⟨hempty, le_antisymm ?_ (profile_nonnegative (norm_nonneg _)), hfinite⟩
      apply nonpos_of_mul_nonpos_right (a := 4 * (shortest a) ^ 2) _ (by positivity)
      simpa only [hempty, empty_plane_width, zero_pow (by decide : 2 ≠ 0)] using hs
    · exact Or.inr ⟨hbody, hr, hfinite, hpos, hs, hd hbody⟩
  profile_mass := by
    filter_upwards [G.projected_volume] with Q hvol
    rw [ellipsoid_profile_mass]
    calc
      (2 / ((m : ℝ) + 2) * unitVolume m * longProduct a) * haarSliceMinor m Q =
          (2 / ((m : ℝ) + 2)) * (unitVolume m * longProduct a * haarSliceMinor m Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)
  minor_moment := haarSliceMinor_moment m
  inner_integrable := F.inner_integrable
  outer_integrable := F.outer_integrable
  coarea := F.coarea

/-- The quantitative lower bound reduces to the planar theorem, geometric
bounds for one family of projected ellipsoids for each body, and ordinary
coarea for the finite competitors in those same charts. -/
theorem sharpLower_of_haar_geometry_and_coarea
    (hplane : PlanarWidthEstimate (1 / 10 ^ 700))
    (hgeom : ∀ (m : ℕ) (K : Set (Space (m + 2))) (a : Fin (m + 2) → ℝ),
      FullBody K → JohnAxes K a →
      ∃ G : HaarSectionGeometry K a, ∀ B : Set (Space (m + 2)),
        Rectifiable (m + 1) B → BlocksLines K B → hmeasure (m + 1) B ≠ ∞ →
        Nonempty (FixedBodyCoarea (orthogonalHaar (m + 2)) G.chart K B)) : SharpLowerClaim := by
  apply sharpLower_of_planar_and_sections (fun m => ↥(FrameOrthogonal (m + 2)))
    (fun m => orthogonalHaar (m + 2)) hplane
  intro m K B a hK hJ hr hb hf
  obtain ⟨G, hcoarea⟩ := hgeom m K a hK hJ
  obtain ⟨F⟩ := hcoarea B hr hb hf
  exact ⟨haarSliceData hK (hJ.2.1 _) hf G F⟩

end OpaqueSets
