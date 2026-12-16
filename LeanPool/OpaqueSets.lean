/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Reduction
public import LeanPool.OpaqueSets.AffineExcess
public import LeanPool.OpaqueSets.MinorMoment
public import LeanPool.OpaqueSets.Uniform
public import LeanPool.OpaqueSets.EllipsoidSection
public import LeanPool.OpaqueSets.PlanarTriangles
public import LeanPool.OpaqueSets.FixedBody
public import LeanPool.OpaqueSets.NormalizedBodies
public import LeanPool.OpaqueSets.SharpUpper
public import LeanPool.OpaqueSets.ConvexSurface
public import LeanPool.OpaqueSets.CoareaFlat
public import LeanPool.OpaqueSets.CoareaNull
public import LeanPool.OpaqueSets.CoareaPlane
public import LeanPool.OpaqueSets.RadialProfile
public import LeanPool.OpaqueSets.HaarLower
public import LeanPool.OpaqueSets.CoareaImmersion
public import LeanPool.OpaqueSets.CoareaSingular
public import LeanPool.OpaqueSets.CoareaTransverse
public import LeanPool.OpaqueSets.CoareaNormal
public import LeanPool.OpaqueSets.FiniteLineCover
public import LeanPool.OpaqueSets.InnerPolytopes
public import LeanPool.OpaqueSets.PrismBarrier
public import LeanPool.OpaqueSets.PlanarCrofton
public import LeanPool.OpaqueSets.EquilateralInfimum
public import LeanPool.OpaqueSets.PolytopeLimit
public import LeanPool.OpaqueSets.JonesStrict
public import LeanPool.OpaqueSets.SharpJones

/-!
# A sharp shape-dependent Jones bound for opaque barriers

Source: url:https://github.com/vltanh/lean4-opaque-sets/blob/8cbd0aefbf6ed1a0d1a6f15d7679f8f3d9e0063f/docs/paper/main.pdf
Authors: The-Anh Vu-Le
Status: verified
Main declarations: `OpaqueSets.Palomar.sharp_jones_lower`, `OpaqueSets.Palomar.matching_cone`,
  `OpaqueSets.Palomar.fixed_body_gap`, `OpaqueSets.Palomar.planar_width_bound`,
  `OpaqueSets.Palomar.finite_rectangle_infimum`, `OpaqueSets.Palomar.unit_equilateral_bound`
Tags: opaque barriers, convex geometry, geometric measure theory
MSC: 52A38, 28A75, 52A40
-/


public section

open MeasureTheory Set Metric
open scoped ENNReal BigOperators InnerProductSpace

namespace OpaqueSets

namespace Palomar

/-- Under a positive coordinate stretch the integrated incidence excess is multiplied by at least
the small semiaxis squared divided by the large semiaxis. -/
theorem affine_incidence_excess {s S : ℝ} (hs : 0 < s) (horder : s ≤ S) (K B : Set (ℝ × ℝ)) :
    ENNReal.ofReal (s ^ 2 / S) * lineMass (incidenceExcess K B) ≤
      lineMass (incidenceExcess (stretchPoint s S '' K) (stretchPoint s S '' B)) := by
  exact stretchIncidenceExcess hs horder K B

/-- The lateral surface alone meets every line through the solid cone. -/
theorem lateral_surface_blocks (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BlocksLines (unitSolidCone E) (unitConeLateral E) := by
  exact coneLateral_blocksLines E

/-- For a Euclidean base of dimension k+1 the stated axial ellipsoid maximizes the semiaxis product
among inscribed axially symmetric ellipsoids. The formula applies to normed bases with a unit
vector. -/
theorem optimal_axial_ellipsoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (he : ‖e‖ = 1) (k : ℕ) :
    let b : ℝ := 1 / ((k : ℝ) + 3)
    let R := Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 3))
    coneAxialEllipsoid E R b b ⊆ unitSolidCone E ∧
      ∀ r h d : ℝ, 0 ≤ r → 0 ≤ h → coneAxialEllipsoid E r h d ⊆ unitSolidCone E →
        h * r ^ (k + 1) ≤ b * R ^ (k + 1) := by
  exact inscribed_cone_axis_product e he k

/-- There exists an orthogonally invariant probability on orthonormal two-frames, and each squared
coordinate minor has mean one over the binomial coefficient. -/
theorem coordinate_minor_moment (m : ℕ) :
    ∃ μ : Measure ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)), IsProbabilityMeasure μ ∧
      (∀ R : Matrix.unitaryGroup (Fin (m + 2)) ℝ,
        MeasurePreserving (fun p : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) =>
          (R.val.mulVec p.1, R.val.mulVec p.2)) μ μ) ∧
      (∀ᵐ p ∂μ, (∑ i, (p.1 i) ^ 2) = 1 ∧ (∑ i, (p.2 i) ^ 2) = 1 ∧
        (∑ i, p.1 i * p.2 i) = 0) ∧
      ∀ i j : Fin (m + 2), i ≠ j →
        (∫ p, (p.1 i * p.2 j - p.1 j * p.2 i) ^ 2 ∂μ) = 1 / ((m + 2).choose 2 : ℝ) := by
  exact exists_invariant_frame_law m

/-- If open regions cover a barrier of a compact target and each has its own barrier, finitely many
of these local barriers already block every target line. -/
theorem finite_line_cover {d : ℕ} {ι : Type*} {K B : Set (Space d)}
    (hK : IsCompact K) (hb : BlocksLines K B) (U F : ι → Set (Space d))
    (ho : ∀ i, IsOpen (U i)) (hcover : B ⊆ ⋃ i, U i)
    (hlocal : ∀ i, BlocksLines (U i) (F i)) :
    ∃ I : Finset ι, BlocksLines K (⋃ i ∈ I, F i) := by
  exact finite_local_barriers hK hb U F ho hcover hlocal

/-- An affine section of an ellipsoid is a translate of a homothetic central section. The formula
includes tangency. -/
theorem ellipsoid_section {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
    (T : E ≃ₗ[ℝ] E) (P : Submodule ℝ E) (y : E) :
    ∃ c : E, y - c ∈ P ∧
      (∀ v ∈ P, ‖T (c + v)‖^2 = ‖T c‖^2 + ‖T v‖^2) ∧
      (‖T c‖ ≤ 1 → {v : E | v ∈ P ∧ ‖T (c + v)‖ ≤ 1} =
        (fun v : E => Real.sqrt (1-‖T c‖^2) • v) '' {v : E | v ∈ P ∧ ‖T v‖ ≤ 1}) := by
  exact ellipsoid_section_homothety T P y

/-- Every nonempty compact convex set in dimension at least two has rectifiable boundary of finite
surface measure. -/
theorem convex_boundary {m : ℕ} {K : Set (Space (m + 2))}
    (hK : IsCompact K) (hN : K.Nonempty) (hC : Convex ℝ K) :
    Rectifiable (m + 1) (frontier K) ∧ hmeasure (m + 1) (frontier K) ≠ ∞ := by
  exact compact_convex_frontier_measure hK hN hC

/-- Pointwise planar strictness and the stated averaged section formula give a common positive gap
for all barriers of a fixed full-dimensional compact convex body. -/
theorem conditional_fixed_body_gap {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set (Space (m + 2))}
    (hK : FullBody K)
    (hstrict : ∀ L : Set (Space 2), FullBody L → 0 < planarJonesGap L)
    (hcharts : ∀ c : Space (m + 2), ∃ chart : Ω → Space m → PlaneChart m,
      (∀ ω y, dist (chart ω y 0) c ≤ ‖y‖) ∧
      ∀ B : Set (Space (m + 2)), Rectifiable (m + 1) B → BlocksLines K B →
        hmeasure (m + 1) B ≠ ⊤ → Nonempty (FixedBodyCoarea μ chart K B)) :
    ∃ g : ℝ, 0 < g ∧
      hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  exact fixedBodyGap_of_strict_planar_slices μ hK hstrict hcharts

/-- The planar width estimate and section data for each finite competitor imply the quantitative
unrestricted lower bound. -/
theorem conditional_sharp_lower (Ω : ℕ → Type*) [∀ m, MeasurableSpace (Ω m)]
    (μ : ∀ m, Measure (Ω m)) (hplane : PlanarWidthEstimate (1 / 10 ^ 700))
    (hsections : ∀ (m : ℕ) (K B : Set (Space (m + 2))) (a : Fin (m + 2) → ℝ),
      FullBody K → JohnAxes K a → Rectifiable (m + 1) B → BlocksLines K B →
      hmeasure (m + 1) B ≠ ∞ → Nonempty (SliceData (Ω m) (μ m) K B a)) : SharpLowerClaim := by
  exact sharpLower_of_planar_and_sections Ω μ hplane hsections

/-- Any rectifiable barrier strictly below a cost ceiling admits a finite rectangular all-line
competitor below that same ceiling. -/
theorem finite_rectangular_approximation {m : ℕ} {K B : Set (Space (m + 2))}
    (hK : IsCompact K) (hB : Rectifiable (m + 1) B) (hblock : BlocksLines K B)
    {b : ℝ≥0∞} (hb : hmeasure (m + 1) B < b) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set (Space (m + 2))), BlocksLines K (⋃ i, F i) ∧
      (∀ i, ∃ (f : Space (m + 1) → Space (m + 2)) (w : Fin (m + 1) → ℝ),
        Isometry f ∧ F i = f '' coordinateRectangle w) ∧ (∑ i, hmeasure (m + 1) (F i)) < b := by
  exact finite_rectangular_barrier_below hK hB hblock hb

/-- For compact targets the infimum of summed finite rectangular costs equals the unrestricted
Hausdorff barrier infimum. -/
theorem finite_rectangle_infimum {m : ℕ} {K : Set (Space (m + 2))}
    (hK : IsCompact K) : rectangleInf K = barrierInf K := by
  exact rectangleInf_eq_barrierInf hK

/-- The unrestricted Hausdorff barrier infimum of the unit equilateral triangle is at least
1.500166. -/
theorem unit_equilateral_bound :
    ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ barrierInf (convexHull ℝ
      ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]} : Set (Space 2))) := by
  exact unit_equilateral_length_lower

/-- One planar width estimate implies the quantitative lower bound in every dimension. -/
theorem sharp_lower_from_planar_width (hplane : PlanarWidthEstimate
  (1 / 10 ^ 700)) : SharpLowerClaim := by
  exact sharpLower_of_planarWidth hplane

/-- Every full-dimensional compact convex planar body has positive unrestricted half-perimeter
excess. -/
theorem planar_gap (K : Set (Space 2)) (hK : FullBody K) : 0 < planarJonesGap K := by
  exact planarJonesGap_positive K hK

/-- Every fixed compact convex body with interior in every dimension at least two has a strictly
positive additive gap in the unrestricted Jones inequality. -/
theorem fixed_body_gap {m : ℕ} {K : Set (Space (m + 2))} (hK : FullBody K) :
    ∃ g : ℝ, 0 < g ∧ hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  exact fixedBodyJonesGap hK

/-- All convex bodies between the concentric disks of radii one and two have unrestricted Jones
excess of at least ten to the power minus seven hundred. -/
theorem normalized_planar_gap {K : Set (Space 2)} (hK : FullBody K)
    (hin : closedBall (0 : Space 2) 1 ⊆ K) (hout : K ⊆ closedBall 0 2) :
    (1:ℝ) / 10 ^ 700 ≤ planarJonesGap K := by
  exact normalized_planar_explicit_gap hK hin hout

/-- Every finite-cost planar barrier has the stated excess in terms of minimum width and diameter.
-/
theorem planar_width_bound : PlanarWidthEstimate (1 / 10 ^ 700) := by
  exact planarWidth_unconditional

/-- The unrestricted barrier infimum exceeds half the boundary measure by the stated explicit John-
axis correction. -/
theorem sharp_jones_lower : SharpLowerClaim := by
  exact sharpLower_unconditional

/-- The lower estimate in every dimension and the upper construction for every positive ordered
axis list have the same shape dependence. -/
theorem matching_jones_bounds : SharpLowerClaim ∧ MatchingConeClaim := by
  exact matching_jones_shape_bounds

/-- For every positive ordered list of axes, an actual full-dimensional cone with those John
semiaxes attains the asserted order of upper excess. -/
theorem matching_cone : MatchingConeClaim := by
  exact matchingCone_unconditional

end Palomar

end OpaqueSets
