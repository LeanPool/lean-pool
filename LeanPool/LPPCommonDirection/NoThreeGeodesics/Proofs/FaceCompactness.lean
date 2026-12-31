/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointSequenceBounds
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceSupportInequality
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.ShapeProfileCalculus
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.RayFaceIntervalBounds
import Mathlib.Tactic

/-!
# Compact interior gradient faces

Each gradient face is a compact interval with interior endpoints. These endpoint bounds force
both coordinates of every face-directed ray to tend to infinity. This supports Lemma 3.2(b) and
Theorem 3.5(g) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open Filter
open scoped NNReal
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- Every gradient face is the compact interval between two interior endpoints, under the
absolute-moment assumption (Lemma 3.2(b)). -/
theorem gFace_compact_endpoint_maps
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∃ left right : Direction → Direction,
      (∀ ξ : Direction, IsCompact (gFace g ξ)) ∧
      ∀ ξ η : Direction,
        η ∈ gFace g ξ ↔
          (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 := by
  classical
  have hContact := gFace_support_inequality_of_absolute_moment μ hμ hmoment g hShape
  have hEndpoints (ξ : Direction) : ∃ faceLeft faceRight : Direction,
      IsCompact (gFace g ξ) ∧ ∀ η : Direction,
        η ∈ gFace g ξ ↔ faceLeft.val.1 ≤ η.val.1 ∧ η.val.1 ≤ faceRight.val.1 := by
    let D := shapeGradient g ξ
    let f : ℝ → ℝ := fun s => quadrantExtension g.val (s, 1 - s)
    let K : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ f s = D (s, 1 - s)}
    have hPoint (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        quadrantInclusion (toQuadrant (s, 1 - s)) = (s, 1 - s) :=
      quadrantInclusion_toQuadrant _ hs.1 (sub_nonneg.mpr hs.2)
    have hClosedDirection (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        toQuadrant (s, 1 - s) ∈ closedUnitDirections := by
      change ((s.toNNReal : ℝ≥0) : ℝ) + (((1 - s).toNNReal : ℝ≥0) : ℝ) = 1
      rw [Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
      ring
    -- The contact set is closed in the compact closed direction segment.
    have hFcont : Continuous f := hShape.1.comp
      (continuous_real_toNNReal.prodMk
        (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)))
    have hKclosed : IsClosed K := isClosed_Icc.inter
      (isClosed_eq hFcont (D.continuous.comp
        (continuous_id.prodMk (continuous_const.sub continuous_id))))
    have hKcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed
      (fun _ hs => hs.1)
    have hGradientMajorant (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        f s ≤ D (s, 1 - s) := by
      have h := (hContact ξ _ (hClosedDirection s hs)).1
      rw [hPoint s hs] at h
      exact h
    -- Concavity and the linear majorant make the contact set convex.
    have hKconvex : Convex ℝ K := by
      intro s hs t ht a b ha hb hab
      have hmix := (convex_Icc (0 : ℝ) 1) hs.1 ht.1 ha hb hab
      refine ⟨hmix, le_antisymm (hGradientMajorant _ hmix) ?_⟩
      have hc := (concaveOn_quadrantExtension_profile g.val hShape.2.2.1 0).2
        (by simpa only [neg_zero, sub_zero] using hs.1)
        (by simpa only [neg_zero, sub_zero] using ht.1) ha hb hab
      simp only [zero_add, sub_zero, smul_eq_mul] at hc
      change a * f s + b * f t ≤ f (a • s + b • t) at hc
      rw [hs.2, ht.2] at hc
      have hvec : (a • s + b • t, 1 - (a • s + b • t)) =
          a • (s, 1 - s) + b • (t, 1 - t) := by
        apply Prod.ext
        · rfl
        · change 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t)
          nlinarith only [hab]
      rw [hvec, map_add, map_smul, map_smul]
      exact hc
    -- The contact characterization excludes axes and identifies the same face.
    have hLift (s : ℝ) (hs : s ∈ K) : ∃ η : Direction,
        η ∈ gFace g ξ ∧ (η.val.1 : ℝ) = s := by
      have heq : g.val (toQuadrant (s, 1 - s)) = D
          (quadrantInclusion (toQuadrant (s, 1 - s))) := by
        rw [hPoint s hs.1]
        exact hs.2
      obtain ⟨η, hη, hval⟩ := (hContact ξ _ (hClosedDirection s hs.1)).2.mp heq
      refine ⟨η, hη, ?_⟩
      have hfirst := congrArg (fun q : Quadrant => (q.1 : ℝ)) hval
      exact hfirst.trans (Real.coe_toNNReal _ hs.1.1)
    have hMem (η : Direction) : (η.val.1 : ℝ) ∈ K ↔ η ∈ gFace g ξ := by
      have hsum := η.property.2.2
      have hfirst : 0 ≤ (η.val.1 : ℝ) := NNReal.coe_nonneg _
      have hsecond : 0 ≤ (η.val.2 : ℝ) := NNReal.coe_nonneg _
      have hs : (η.val.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hfirst, by linarith only [hsum, hsecond]⟩
      have hvec : ((η.val.1 : ℝ), 1 - (η.val.1 : ℝ)) = quadrantInclusion η.val := by
        apply Prod.ext
        · rfl
        · change 1 - (η.val.1 : ℝ) = (η.val.2 : ℝ)
          linarith only [hsum]
      have hF : f (η.val.1 : ℝ) = g.val η.val := by
        dsimp only [f]
        rw [hvec, quadrantExtension_quadrantInclusion]
      constructor
      · intro hη
        have heq : g.val η.val = D (quadrantInclusion η.val) := by
          simpa only [hF, hvec] using hη.2
        obtain ⟨ζ, hζFace, hval⟩ := (hContact ξ η.val η.property.2.2).2.mp heq
        exact (Subtype.ext hval : ζ = η) ▸ hζFace
      · intro hη
        refine ⟨hs, ?_⟩
        rw [hF, hvec]
        exact (hContact ξ η.val η.property.2.2).2.mpr ⟨η, hη, rfl⟩
    have hImage : (fun η : Direction => (η.val.1 : ℝ)) '' gFace g ξ = K := by
      ext s
      constructor
      · rintro ⟨η, hη, rfl⟩
        exact (hMem η).mpr hη
      · intro hs
        obtain ⟨η, hη, hfirst⟩ := hLift s hs
        exact ⟨η, hη, hfirst⟩
    have hEmbedding : Topology.IsEmbedding (fun η : Direction => (η.val.1 : ℝ)) := by
      have hSubtype : Topology.IsEmbedding (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) :=
        Topology.IsEmbedding.subtypeVal
      exact hSubtype.comp Busemann.directionCoordinateHomeomorph.isEmbedding
    have hCompact : IsCompact (gFace g ξ) := hEmbedding.isCompact_iff.mpr
      (by rw [hImage]; exact hKcompact)
    -- Take the extrema of this very contact set; convexity fills the interval.
    have hNonempty : K.Nonempty := ⟨(ξ.val.1 : ℝ), (hMem ξ).mpr rfl⟩
    obtain ⟨a, ha, hMin⟩ := hKcompact.exists_isMinOn hNonempty continuous_id.continuousOn
    obtain ⟨b, hb, hMax⟩ := hKcompact.exists_isMaxOn hNonempty continuous_id.continuousOn
    obtain ⟨faceLeft, _hLeft, haEq⟩ := hLift a ha
    obtain ⟨faceRight, _hRight, hbEq⟩ := hLift b hb
    refine ⟨faceLeft, faceRight, hCompact, ?_⟩
    intro η
    constructor
    · intro hη
      have hs := (hMem η).mpr hη
      constructor
      · have h := hMin hs
        rw [← haEq] at h
        exact_mod_cast h
      · have h := hMax hs
        rw [← hbEq] at h
        exact_mod_cast h
    · rintro ⟨hleft, hright⟩
      apply (hMem η).mp
      apply hKconvex.ordConnected.out ha hb
      constructor
      · rw [← haEq]
        exact_mod_cast hleft
      · rw [← hbEq]
        exact_mod_cast hright
  choose faceLeft faceRight hCompact hInterval using hEndpoints
  exact ⟨faceLeft, faceRight, hCompact, hInterval⟩

/-- Both coordinates of a ray directed into an interior gradient face tend to infinity. Every
fixed pair of sites can therefore reach all sufficiently late vertices, as needed for the
passage limits in Theorem 3.5(g) and `eq:Api`. -/
theorem faceDirectedRay_coordinates_tendsto
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (x : Lattice) (π : ℕ → Lattice)
    (hStart : π 0 = x) (hRay : IsUpRightRay π)
    (hDirected : IsFaceDirectedRay g ξ π) :
    Tendsto (fun n => (π n).1) atTop atTop ∧
      Tendsto (fun n => (π n).2) atTop atTop := by
  -- Compact face endpoints bound the ray's normalized horizontal coordinate.
  obtain ⟨faceLeft, faceRight, _hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  change GeodesicGeometry.IsDirectedInto π
    (Subtype.val '' gFace g ξ) at hDirected
  have hRatio := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    x π hStart hRay (gFace g ξ) (faceLeft ξ) (faceRight ξ)
    (fun η hη => by
      have h := (hInterval ξ η).mp hη
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
    hDirected
  let a : ℕ → ℝ := fun n =>
    (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)
  have hRatioLower : (faceLeft ξ).val.1 ≤ liminf a atTop := by
    simpa only [a] using hRatio.1
  have hRatioUpper : limsup a atTop ≤ (faceRight ξ).val.1 := by
    simpa only [a] using hRatio.2
  -- Encode each ray endpoint by its natural displacement from the anchor.
  let d : ℕ → ℕ × ℕ := fun n => natDisplacement x (π n)
  have hOrdered (n : ℕ) : x ≤ π n := by
    simpa only [hStart] using hRay.monotone (Nat.zero_le n)
  have hEndpoint (n : ℕ) :
      x + (((d n).1 : ℤ), ((d n).2 : ℤ)) = π n := by
    simpa only [d] using add_cast_natDisplacement x (π n) (hOrdered n)
  have hFirst (n : ℕ) : ((d n).1 : ℤ) = (π n).1 - x.1 := by
    have h := congrArg Prod.fst (hEndpoint n)
    simp only [Prod.fst_add] at h
    omega
  have hSecond (n : ℕ) : ((d n).2 : ℤ) = (π n).2 - x.2 := by
    have h := congrArg Prod.snd (hEndpoint n)
    simp only [Prod.snd_add] at h
    omega
  have hLength (n : ℕ) : (d n).1 + (d n).2 = n := by
    have hLevel := hRay.level n
    rw [hStart] at hLevel
    have hLengthCast : (((d n).1 + (d n).2 : ℕ) : ℤ) = (n : ℤ) := by
      rw [Nat.cast_add, hFirst, hSecond]
      omega
    omega
  have hRatioEq :
      (fun n : ℕ => ((d n).1 : ℝ) / (((d n).1 + (d n).2 : ℕ) : ℝ)) = a := by
    funext n
    have hFirstReal : ((d n).1 : ℝ) = (((π n).1 - x.1 : ℤ) : ℝ) := by
      exact_mod_cast hFirst n
    rw [hLength n, hFirstReal]
  have hApproaches : approachesFaceInterval d (faceLeft ξ) (faceRight ξ) := by
    refine ⟨?_, ?_⟩
    · have hLevel : (fun n : ℕ => (d n).1 + (d n).2) = id := by
        funext n
        simpa only [id_eq] using hLength n
      rw [hLevel]
      exact tendsto_id
    · rw [hRatioEq]
      exact ⟨hRatioLower, hRatioUpper⟩
  -- Interior face endpoints force both displacement coordinates to escape.
  have hDCoordinates := Busemann.approachesFaceInterval_tendsto_coordinates
    d (faceLeft ξ) (faceRight ξ) hApproaches
  have hFirstEndpoint (n : ℕ) :
      (π n).1 = x.1 + ((d n).1 : ℤ) := by
    have h := congrArg Prod.fst (hEndpoint n)
    simpa only [Prod.fst_add] using h.symm
  have hSecondEndpoint (n : ℕ) :
      (π n).2 = x.2 + ((d n).2 : ℤ) := by
    have h := congrArg Prod.snd (hEndpoint n)
    simpa only [Prod.snd_add] using h.symm
  have hFirstNat : Tendsto (fun n : ℕ => (d n).1) atTop atTop :=
    hDCoordinates.1
  have hSecondNat : Tendsto (fun n : ℕ => (d n).2) atTop atTop :=
    hDCoordinates.2
  have hFirstEscape : Tendsto (fun n : ℕ => (π n).1) atTop atTop := by
    have hCast : Tendsto (fun n : ℕ => ((d n).1 : ℤ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hFirstNat
    have hTranslate := tendsto_atTop_add_const_left atTop x.1 hCast
    exact hTranslate.congr' <|
      Filter.Eventually.of_forall fun n => (hFirstEndpoint n).symm
  have hSecondEscape : Tendsto (fun n : ℕ => (π n).2) atTop atTop := by
    have hCast : Tendsto (fun n : ℕ => ((d n).2 : ℤ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hSecondNat
    have hTranslate := tendsto_atTop_add_const_left atTop x.2 hCast
    exact hTranslate.congr' <|
      Filter.Eventually.of_forall fun n => (hSecondEndpoint n).symm
  exact ⟨hFirstEscape, hSecondEscape⟩

end LPP.NoThreeGeodesics
