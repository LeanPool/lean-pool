/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Definitions for rectifiable opaque barriers and the independent Challenge. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal BigOperators InnerProductSpace

namespace OpaqueSets

-- BEGIN SHARED DEFINITIONS
/-- Every line through a point of the target meets the barrier. -/
def BlocksLines {V : Type*} [AddCommGroup V] [Module ℝ V] (K B : Set V) : Prop :=
  ∀ p ∈ K, ∀ v : V, v ≠ 0 → ∃ t : ℝ, p + t • v ∈ B

/-- Solid unit cone over the closed norm ball. -/
def unitSolidCone (E : Type*) [NormedAddCommGroup E] : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ ‖p.1‖ + p.2 ≤ 1}

/-- Lateral surface, including the rim and the apex. -/
def unitConeLateral (E : Type*) [NormedAddCommGroup E] : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ ‖p.1‖ + p.2 = 1}

/-- Euclidean coordinate space with its Euclidean norm. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Normalized Hausdorff measure. -/
noncomputable abbrev hmeasure (k : ℕ) {d : ℕ} : Measure (Space d) :=
  Measure.euclideanHausdorffMeasure k

/-- Measurable for Hausdorff measure and countably Lipschitz-covered up to a null remainder. -/
def Rectifiable (k : ℕ) {d : ℕ} (B : Set (Space d)) : Prop :=
  NullMeasurableSet B (hmeasure k) ∧
  ∃ (D : ℕ → Set (Space k)) (f : ℕ → Space k → Space d),
    (∀ i, ∃ M : NNReal, LipschitzOnWith M (f i) (D i)) ∧
    hmeasure k (B \ ⋃ i, f i '' D i) = 0

/-- A compact convex set with nonempty interior. -/
def FullBody {d : ℕ} (K : Set (Space d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Extended-real infimum over all admissible all-line barriers. -/
noncomputable def barrierInf {d : ℕ} (K : Set (Space d)) : ℝ≥0∞ :=
  sInf {z | ∃ B : Set (Space d), Rectifiable (d - 1) B ∧
    BlocksLines K B ∧ hmeasure (d - 1) B = z}

/-- Volume of the closed unit ball. -/
noncomputable def unitVolume (d : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : Space d) 1)

/-- Product of the first m semiaxes in dimension m+2. -/
noncomputable def longProduct {m : ℕ} (a : Fin (m + 2) → ℝ) : ℝ :=
  ∏ i : Fin m, a (Fin.castLE (Nat.le_add_right m 2) i)

/-- Second-shortest ordered semiaxis. -/
def penultimate {m : ℕ} (a : Fin (m + 2) → ℝ) : ℝ := a (Fin.last m).castSucc

/-- Shortest ordered semiaxis. -/
def shortest {m : ℕ} (a : Fin (m + 2) → ℝ) : ℝ := a (Fin.last (m + 1))

/-- John-axis scale of the additive excess. -/
noncomputable def shape {m : ℕ} (a : Fin (m + 2) → ℝ) : ℝ :=
  longProduct a * (shortest a) ^ 2 / penultimate a

/-- Ordered semiaxes of an inscribed ellipsoid of maximal volume among all inscribed ellipsoids. -/
def JohnAxes {d : ℕ} (K : Set (Space d)) (a : Fin d → ℝ) : Prop :=
  Antitone a ∧ (∀ i, 0 < a i) ∧
  ∃ (c : Space d) (U : Space d ≃ₗᵢ[ℝ] Space d),
    let E := {x : Space d | ∑ i, (((U (x - c)) i) / a i) ^ 2 ≤ 1}
    E ⊆ K ∧ ∀ (T : Space d ≃ₗ[ℝ] Space d) (p : Space d),
      let E' := (fun z => p + T z) '' Metric.closedBall (0 : Space d) 1
      E' ⊆ K → volume E' ≤ volume E

/-- The dimension-dependent slicing coefficient for planar constant C. -/
noncomputable def coefficient (m : ℕ) (C : ℝ) : ℝ :=
  C * unitVolume m / (2 * ((m : ℝ) + 2) ^ 2 * ((m + 2).choose 2 : ℝ))

/-- The paper’s unrestricted lower bound for the actual Hausdorff barrier infimum. -/
def SharpLowerClaim : Prop :=
  ∀ (m : ℕ) (K : Set (Space (m + 2))) (a : Fin (m + 2) → ℝ),
    FullBody K → JohnAxes K a →
      hmeasure (m + 1) (frontier K) / 2 +
        ENNReal.ofReal (coefficient m (1 / 10 ^ 700) * shape a) ≤ barrierInf K

/-- The upper bound attained by an affine cone for each prescribed axis list. -/
def MatchingConeClaim : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a : Fin (m + 2) → ℝ,
    Antitone a → (∀ i, 0 < a i) →
    ∃ (T : (Space (m + 1) × ℝ) ≃ₗ[ℝ] Space (m + 2)) (p : Space (m + 2)),
      let K := (fun z => p + T z) '' unitSolidCone (Space (m + 1))
      FullBody K ∧ JohnAxes K a ∧
        barrierInf K ≤ hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal (C * shape a)

/-- Minimum directional width in the Euclidean plane. -/
noncomputable def planeWidth (L : Set (Space 2)) : ℝ :=
  sInf {w | ∃ u : Space 2, ‖u‖ = 1 ∧
    w = sSup ((fun x => ⟪u, x⟫_ℝ) '' L) - sInf ((fun x => ⟪u, x⟫_ℝ) '' L)}

/-- The quantitative lower estimate required for finite planar barriers. -/
def PlanarWidthEstimate (C : ℝ) : Prop :=
  ∀ L T : Set (Space 2), FullBody L → Rectifiable 1 T →
    hmeasure 1 T ≠ ⊤ → BlocksLines L T →
    C * (planeWidth L) ^ 2 / (8 * Metric.diam L) ≤
      (hmeasure 1).real T - (hmeasure 1).real (frontier L) / 2

/-- Affine isometric parametrization of a two-plane. -/
abbrev PlaneChart (m : ℕ) := Space 2 →ᵃⁱ[ℝ] Space (m + 2)

/-- Sectional barrier length less half the sectional perimeter. -/
noncomputable def sectionExcess {m : ℕ} (K B : Set (Space (m + 2)))
    (e : PlaneChart m) : ℝ :=
  (hmeasure 1).real (e ⁻¹' B) - (hmeasure 1).real (frontier (e ⁻¹' K)) / 2

/-- Explicit regularity, width, diameter, integration and coarea hypotheses for one ambient
competitor. -/
structure SliceData {m : ℕ} (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (K B : Set (Space (m + 2))) (a : Fin (m + 2) → ℝ) where
  /-- Section chart for each orientation and offset. -/
  chart : Ω → Space m → PlaneChart m
  /-- Magnitude of the orientation minor used in the diameter estimate. -/
  minor : Ω → ℝ
  /-- Squared-width profile supplied by the inner ellipsoid. -/
  profile : Ω → Space m → ℝ
  /-- The coefficient relating averaged section excess to ambient excess. -/
  factor : ℝ
  /-- The coarea coefficient is positive. -/
  factor_pos : 0 < factor
  /-- The coarea coefficient is at most one. -/
  factor_le_one : factor ≤ 1
  /-- Orientation minors have nonnegative magnitude. -/
  minor_nonneg : ∀ ω, 0 ≤ minor ω
  /-- The section profile is nonnegative. -/
  profile_nonneg : ∀ ω y, 0 ≤ profile ω y
  /-- The ambient competitor has finite Hausdorff measure. -/
  barrier_finite : hmeasure (m + 1) B ≠ ⊤
  /-- The body has finite boundary measure. -/
  boundary_finite : hmeasure (m + 1) (frontier K) ≠ ⊤
  /-- Almost every section is either empty or has the stated diameter and width estimates. -/
  sections : ∀ᵐ ω ∂μ, ∀ᵐ y ∂(volume : Measure (Space m)),
    let L := (chart ω y) ⁻¹' K
    let T := (chart ω y) ⁻¹' B
    (L = ∅ ∧ profile ω y = 0 ∧ hmeasure 1 T ≠ ⊤) ∨
      (FullBody L ∧ Rectifiable 1 T ∧ hmeasure 1 T ≠ ⊤ ∧ 0 < Metric.diam L ∧
       4 * (shortest a) ^ 2 * profile ω y ≤ (planeWidth L) ^ 2 ∧
       Metric.diam L * minor ω ≤ 2 * ((m : ℝ) + 2) * penultimate a)
  /-- The offset integral of the section profile controls the orientation minor. -/
  profile_mass : ∀ᵐ ω ∂μ,
    (2 / ((m : ℝ) + 2) * unitVolume m * longProduct a) * minor ω ≤
      ∫ y, profile ω y
  /-- The normalized second moment of the orientation minor. -/
  minor_moment : (∫ ω, (minor ω) ^ 2 ∂μ) = 1 / ((m + 2).choose 2 : ℝ)
  /-- The section excess is integrable over offsets almost everywhere. -/
  inner_integrable : ∀ᵐ ω ∂μ, Integrable (fun y => sectionExcess K B (chart ω y))
  /-- The offset-integrated excess is integrable over orientations. -/
  outer_integrable : Integrable (fun ω => ∫ y, sectionExcess K B (chart ω y)) μ
  /-- The averaged excess equals the coarea coefficient times the ambient excess. -/
  coarea : (∫ ω, (∫ y, sectionExcess K B (chart ω y)) ∂μ) =
    factor * ((hmeasure (m + 1)).real B - (hmeasure (m + 1)).real (frontier K) / 2)

/-- Averaged coarea, integrability, and almost-everywhere regularity of the actual sections of one
competitor. -/
structure FixedBodyCoarea {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (chart : Ω → Space m → PlaneChart m)
    (K B : Set (Space (m + 2))) where
  /-- The coefficient in the averaged coarea identity. -/
  factor : ℝ
  /-- The coefficient is positive. -/
  pos : 0 < factor
  /-- The coefficient is at most one. -/
  le_one : factor ≤ 1
  /-- Almost every section is empty or a full planar body with a finite rectifiable section. -/
  regular : ∀ᵐ ω ∂μ, ∀ᵐ y ∂(volume : Measure (Space m)),
    let L := (chart ω y) ⁻¹' K
    let T := (chart ω y) ⁻¹' B
    (L = ∅ ∧ hmeasure 1 T ≠ ⊤) ∨
      (FullBody L ∧ Rectifiable 1 T ∧ hmeasure 1 T ≠ ⊤ ∧ 0 < Metric.diam L)
  /-- The planar excess is integrable over offsets almost everywhere. -/
  inner_integrable : ∀ᵐ ω ∂μ, Integrable (fun y => sectionExcess K B (chart ω y))
  /-- The offset-integrated excess is integrable over orientations. -/
  outer_integrable : Integrable (fun ω => ∫ y, sectionExcess K B (chart ω y)) μ
  /-- The averaged excess equals the scaled ambient excess. -/
  coarea : (∫ ω, (∫ y, sectionExcess K B (chart ω y)) ∂μ) =
    factor * ((hmeasure (m + 1)).real B - (hmeasure (m + 1)).real (frontier K) / 2)

/-- The planar barrier infimum less half the boundary length. -/
noncomputable def planarJonesGap (K : Set (Space 2)) : ℝ :=
  (barrierInf K).toReal - (hmeasure 1).real (frontier K) / 2

/-- Euclidean line-space density in the slope chart. -/
noncomputable def slopeWeight (m : ℝ) : ℝ := 1 / ((1 + m ^ 2) * Real.sqrt (1 + m ^ 2))

/-- Nonnegative line integral in slope and intercept. -/
noncomputable def lineMass (f : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ m : ℝ, ENNReal.ofReal (slopeWeight m) * ∫⁻ b : ℝ, f m b

/-- Line with equation x + m y = b. -/
def slopeLine (m b : ℝ) : Set (ℝ × ℝ) := {p | p.1 + m * p.2 = b}

/-- Coordinate stretch by the two supplied factors. -/
noncomputable def stretchPoint (s S : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (s * p.1, S * p.2)

/-- Truncated intersection count minus the target-line incidence indicator. -/
noncomputable def incidenceExcess (K B : Set (ℝ × ℝ)) (m b : ℝ) : ℝ≥0∞ := by
  classical
  exact ((B ∩ slopeLine m b).encard : ℝ≥0∞) - (if (K ∩ slopeLine m b).Nonempty then 1 else 0)

/-- Closed coordinate rectangle with the supplied half-widths. -/
def coordinateRectangle {k : ℕ} (w : Fin k → ℝ) : Set (Space k) :=
  {x | ∀ i, |x i| ≤ w i}

/-- Infimum of summed face areas over finite opaque rectangular families. -/
noncomputable def rectangleInf {m : ℕ} (K : Set (Space (m + 2))) : ℝ≥0∞ :=
  sInf {z | ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set (Space (m + 2))),
    BlocksLines K (⋃ i, F i) ∧
    (∀ i, ∃ (f : Space (m + 1) → Space (m + 2)) (w : Fin (m + 1) → ℝ),
      Isometry f ∧ F i = f '' coordinateRectangle w) ∧
    ∑ i, hmeasure (m + 1) (F i) = z}

/-- Ellipsoid with axial center and equal horizontal semiaxes, parametrized by a unit ball. -/
def coneAxialEllipsoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r h d : ℝ) : Set (E × ℝ) :=
  (fun p : E × ℝ => (r • p.1, d + h * p.2)) ''
    {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1}
-- END SHARED DEFINITIONS

end OpaqueSets
