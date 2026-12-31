/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
public import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointTranslation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.LatticeNormalization
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Reachability of face-directed target sequences

Both coordinates of a sequence directed into an interior gradient face tend to infinity.
Converting signed targets to natural displacements preserves their tail and limiting face, also
after a fixed translation. This supports Theorem 3.4 of *Geodesics with a common direction in
the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private def normalizedBox : Set (ℝ × ℝ) :=
  Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

/-- A scalar first-coordinate cluster value lifts to a pair cluster value. -/
private theorem clusterPair_of_clusterFst
    (p : ℕ → ℝ × ℝ) (a : ℕ → ℝ) (c : ℝ)
    (hcoord : ∀ n, a n = (p n).1)
    (hbox : ∀ n, p n ∈ normalizedBox)
    (hcluster : MapClusterPt c atTop a) :
    ∃ η, MapClusterPt η atTop p ∧ η.1 = c := by
  -- Extract a subsequence realizing the scalar cluster value.
  obtain ⟨φ, hscalar, hφ⟩ := MapClusterPt.exists_seq_tendsto hcluster
  -- Compactness of the normalized box gives a convergent pair subsequence.
  obtain ⟨η, _hηbox, ψ, hψ, hpair⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun k => p (φ k)) (fun k => hbox (φ k))
  have hψTop : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hindices : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.comp hψTop
  have hfstPair : Tendsto (fun k => (p (φ (ψ k))).1) atTop (𝓝 η.1) := by
    simpa only [Function.comp_def] using hpair.fst_nhds
  have hfstScalar : Tendsto (fun k => (p (φ (ψ k))).1) atTop (𝓝 c) := by
    have h := hscalar.comp hψTop
    simpa only [Function.comp_def, hcoord] using h
  have hcoordEq : η.1 = c := tendsto_nhds_unique hfstPair hfstScalar
  have hpairCluster : MapClusterPt η atTop p := by
    apply MapClusterPt.of_comp hindices
    simpa only [Function.comp_def] using hpair.mapClusterPt
  exact ⟨η, hpairCluster, hcoordEq⟩

private theorem clusterPair_of_clusterSnd
    (p : ℕ → ℝ × ℝ) (a : ℕ → ℝ) (c : ℝ)
    (hcoord : ∀ n, a n = (p n).2)
    (hbox : ∀ n, p n ∈ normalizedBox)
    (hcluster : MapClusterPt c atTop a) :
    ∃ η, MapClusterPt η atTop p ∧ η.2 = c := by
  -- Swap coordinates so the first-coordinate compactness argument applies.
  have hswapBox (n : ℕ) : (p n).swap ∈ normalizedBox := by
    rcases hbox n with ⟨hfirst, hsecond⟩
    exact ⟨hsecond, hfirst⟩
  obtain ⟨η, hη, hηfirst⟩ := clusterPair_of_clusterFst
    (fun n => (p n).swap) a c (fun n => by simpa using hcoord n) hswapBox hcluster
  have hswapContinuous : Continuous (fun q : ℝ × ℝ => q.swap) := by fun_prop
  have hηOriginal : MapClusterPt η.swap atTop p := by
    have h := hη.continuousAt_comp hswapContinuous.continuousAt
    simpa only [Function.comp_def, Prod.swap_swap] using h
  exact ⟨η.swap, hηOriginal, by simpa using hηfirst⟩

/-- Face endpoints bound the liminf and limsup of normalized target coordinates. -/
private theorem normalized_face_coordinate_liminf_bounds
    (g : DifferentiableShape) (ξ : Direction) (v : ℕ → Lattice)
    (hDirected : IsFaceDirectedSequence g ξ v)
    (faceLeft faceRight : Direction → Direction)
    (hInterval : ∀ ζ : Direction, ζ ∈ gFace g ξ ↔
      (faceLeft ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (faceRight ξ).val.1) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·)
        (fun n => (normalizedLatticePoint (v n)).1) ∧
      (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·)
        (fun n => (normalizedLatticePoint (v n)).2) ∧
      (((faceLeft ξ).val.1 : ℝ) ≤
          liminf (fun n => (normalizedLatticePoint (v n)).1) atTop ∧
        limsup (fun n => (normalizedLatticePoint (v n)).1) atTop ≤
          ((faceRight ξ).val.1 : ℝ)) ∧
      ((faceRight ξ).val.2 : ℝ) ≤
        liminf (fun n => (normalizedLatticePoint (v n)).2) atTop := by
  rcases hDirected with ⟨_, hFaces⟩
  let p : ℕ → ℝ × ℝ := fun n => normalizedLatticePoint (v n)
  let r₁ : ℕ → ℝ := fun n => (p n).1
  let r₂ : ℕ → ℝ := fun n => (p n).2
  have hpBox (n : ℕ) : p n ∈ normalizedBox := by
    simpa [normalizedBox] using normalizedLatticePoint_mem_box (v n)
  have hClusterBounds (η : ℝ × ℝ)
      (hη : MapClusterPt η atTop p) :
      ((faceLeft ξ).val.1 : ℝ) ≤ η.1 ∧ η.1 ≤ ((faceRight ξ).val.1 : ℝ) ∧
        ((faceRight ξ).val.2 : ℝ) ≤ η.2 := by
    obtain ⟨q, hq, hqEq⟩ := hFaces η hη
    obtain ⟨ζ, hζ, hζEq⟩ := hq
    have hqFirst : (q.1 : ℝ) = η.1 := by
      have h := congrArg Prod.fst hqEq
      change (q.1 : ℝ) = η.1 at h
      exact h
    have hζFirst : (ζ.val.1 : ℝ) = (q.1 : ℝ) :=
      congrArg (fun w : Quadrant => (w.1 : ℝ)) hζEq
    have hζSecond : (ζ.val.2 : ℝ) = η.2 := by
      have hqSecond : (q.2 : ℝ) = η.2 := by
        have h := congrArg Prod.snd hqEq
        change (q.2 : ℝ) = η.2 at h
        exact h
      have hζqSecond : (ζ.val.2 : ℝ) = (q.2 : ℝ) :=
        congrArg (fun w : Quadrant => (w.2 : ℝ)) hζEq
      exact hζqSecond.trans hqSecond
    have hζBounds := (hInterval ζ).mp hζ
    have hLeft : ((faceLeft ξ).val.1 : ℝ) ≤ (ζ.val.1 : ℝ) := by
      exact_mod_cast hζBounds.1
    have hRightFirst : (ζ.val.1 : ℝ) ≤ ((faceRight ξ).val.1 : ℝ) := by
      exact_mod_cast hζBounds.2
    have hηRight : η.1 ≤ ((faceRight ξ).val.1 : ℝ) := by
      calc
        η.1 = (ζ.val.1 : ℝ) := (hζFirst.trans hqFirst).symm
        _ ≤ ((faceRight ξ).val.1 : ℝ) := hRightFirst
    have hζSum : (ζ.val.1 : ℝ) + (ζ.val.2 : ℝ) = 1 := by
      exact_mod_cast ζ.property.2.2
    have hRightSum : ((faceRight ξ).val.1 : ℝ) +
        ((faceRight ξ).val.2 : ℝ) = 1 := (faceRight ξ).property.2.2
    have hRightSecond : ((faceRight ξ).val.2 : ℝ) ≤ (ζ.val.2 : ℝ) := by
      linarith
    exact ⟨hLeft.trans_eq (hζFirst.trans hqFirst), hηRight,
      hRightSecond.trans_eq hζSecond⟩
  have hBelow₁ : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) r₁ :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n => (hpBox n).1.1)
  have hAbove₁ : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) r₁ :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => (hpBox n).1.2)
  have hBelow₂ : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) r₂ :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n => (hpBox n).2.1)
  have hAbove₂ : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) r₂ :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => (hpBox n).2.2)
  have hInf₁ : MapClusterPt (liminf r₁ atTop) atTop r₁ :=
    MapClusterPt.liminf hAbove₁.isCoboundedUnder_ge hBelow₁
  have hSup₁ : MapClusterPt (limsup r₁ atTop) atTop r₁ :=
    MapClusterPt.limsup hBelow₁.isCoboundedUnder_le hAbove₁
  have hInf₂ : MapClusterPt (liminf r₂ atTop) atTop r₂ :=
    MapClusterPt.liminf hAbove₂.isCoboundedUnder_ge hBelow₂
  obtain ⟨ηInf₁, hηInf₁, hηInf₁Coord⟩ :=
    clusterPair_of_clusterFst p r₁ (liminf r₁ atTop) (fun _ => rfl) hpBox hInf₁
  obtain ⟨ηSup₁, hηSup₁, hηSup₁Coord⟩ :=
    clusterPair_of_clusterFst p r₁ (limsup r₁ atTop) (fun _ => rfl) hpBox hSup₁
  obtain ⟨ηInf₂, hηInf₂, hηInf₂Coord⟩ :=
    clusterPair_of_clusterSnd p r₂ (liminf r₂ atTop) (fun _ => rfl) hpBox hInf₂
  have hliminf₁ : ((faceLeft ξ).val.1 : ℝ) ≤ liminf r₁ atTop := by
    simpa only [hηInf₁Coord] using (hClusterBounds ηInf₁ hηInf₁).1
  have hlimsup₁ : limsup r₁ atTop ≤ ((faceRight ξ).val.1 : ℝ) := by
    simpa only [hηSup₁Coord] using (hClusterBounds ηSup₁ hηSup₁).2.1
  have hliminf₂ : ((faceRight ξ).val.2 : ℝ) ≤ liminf r₂ atTop := by
    simpa only [hηInf₂Coord] using (hClusterBounds ηInf₂ hηInf₂).2.2
  exact ⟨hBelow₁, hBelow₂, ⟨hliminf₁, hlimsup₁⟩, hliminf₂⟩

private theorem tendsto_signed_coordinate_atTop
    (normSeq : ℕ → ℝ) (coord : ℕ → ℤ) (ratio : ℕ → ℝ)
    (hNorm : Tendsto normSeq atTop atTop) (a : ℝ) (ha : 0 < a)
    (hRatio : ∀ᶠ n : ℕ in atTop, a < ratio n)
    (hFactor : ∀ᶠ n : ℕ in atTop,
      (coord n : ℝ) = ratio n * normSeq n) :
    Tendsto coord atTop atTop := by
  -- A positive multiple of the diverging norm is eventually below the coordinate.
  have hScaled : Tendsto (fun n => a * normSeq n) atTop atTop :=
    hNorm.const_mul_atTop ha
  have hNormNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ normSeq n := by
    filter_upwards [tendsto_atTop.1 hNorm 0] with n hn
    exact le_trans (by norm_num) hn
  have hComparison : ∀ᶠ n : ℕ in atTop,
      a * normSeq n ≤ (coord n : ℝ) := by
    filter_upwards [hRatio, hFactor, hNormNonneg] with n hRatioN hFactorN hNormN
    calc
      a * normSeq n ≤ ratio n * normSeq n :=
        mul_le_mul_of_nonneg_right hRatioN.le hNormN
      _ = (coord n : ℝ) := hFactorN.symm
  have hCoordinateReal : Tendsto (fun n => (coord n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hComparison hScaled
  exact (tendsto_intCast_atTop_iff).1 hCoordinateReal

/-- A sequence directed into an interior gradient face has both signed coordinates tending to
infinity (`eq:buslim`). The positive endpoint coordinates force this before natural targets
are formed. -/
theorem faceDirectedSequence_coordinates_tendsto
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (v : ℕ → Lattice)
    (hDirected : IsFaceDirectedSequence g ξ v) :
    Tendsto (fun n => (v n).1) atTop atTop ∧
      Tendsto (fun n => (v n).2) atTop atTop := by
  -- Every cluster point lies in the compact gradient face (`eq:buslim`).
  obtain ⟨faceLeft, faceRight, _hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  obtain ⟨hBelow₁, hBelow₂, ⟨hliminf₁, _hlimsup₁⟩, hliminf₂⟩ :=
    normalized_face_coordinate_liminf_bounds g ξ v hDirected faceLeft faceRight
      (fun ζ => hInterval ξ ζ)
  rcases hDirected with ⟨hNorm, _hFaces⟩
  let r₁ : ℕ → ℝ := fun n => (normalizedLatticePoint (v n)).1
  let r₂ : ℕ → ℝ := fun n => (normalizedLatticePoint (v n)).2
  -- Both face endpoints stay away from the coordinate axes (`eq:buslim`).
  have hleftPos : (0 : ℝ) < ((faceLeft ξ).val.1 : ℝ) := by
    exact_mod_cast (faceLeft ξ).property.1
  have hrightSecondPos : (0 : ℝ) < ((faceRight ξ).val.2 : ℝ) := by
    exact_mod_cast (faceRight ξ).property.2.1
  let a₁ : ℝ := ((faceLeft ξ).val.1 : ℝ) / 2
  let a₂ : ℝ := ((faceRight ξ).val.2 : ℝ) / 2
  have ha₁ : 0 < a₁ := by dsimp [a₁]; linarith
  have ha₂ : 0 < a₂ := by dsimp [a₂]; linarith
  have ha₁lim : a₁ < liminf r₁ atTop := by dsimp [a₁]; linarith
  have ha₂lim : a₂ < liminf r₂ atTop := by dsimp [a₂]; linarith
  have hr₁ : ∀ᶠ n : ℕ in atTop, a₁ < r₁ n :=
    eventually_lt_of_lt_liminf ha₁lim hBelow₁
  have hr₂ : ∀ᶠ n : ℕ in atTop, a₂ < r₂ n :=
    eventually_lt_of_lt_liminf ha₂lim hBelow₂
  -- Undo normalization after the directed levels have become positive.
  have hFactor₁ : ∀ᶠ n : ℕ in atTop,
      ((v n).1 : ℝ) = r₁ n * latticeNorm (v n) := by
    filter_upwards [tendsto_atTop.1 hNorm 1] with n hn
    have hNormPos : 0 < latticeNorm (v n) := lt_of_lt_of_le zero_lt_one hn
    dsimp [r₁, normalizedLatticePoint]
    field_simp [ne_of_gt hNormPos]
  have hFactor₂ : ∀ᶠ n : ℕ in atTop,
      ((v n).2 : ℝ) = r₂ n * latticeNorm (v n) := by
    filter_upwards [tendsto_atTop.1 hNorm 1] with n hn
    have hNormPos : 0 < latticeNorm (v n) := lt_of_lt_of_le zero_lt_one hn
    dsimp [r₂, normalizedLatticePoint]
    field_simp [ne_of_gt hNormPos]
  exact ⟨tendsto_signed_coordinate_atTop
      (fun n => latticeNorm (v n)) (fun n => (v n).1) r₁ hNorm a₁ ha₁ hr₁ hFactor₁,
    tendsto_signed_coordinate_atTop
      (fun n => latticeNorm (v n)) (fun n => (v n).2) r₂ hNorm a₂ ha₂ hr₂ hFactor₂⟩

/-- Targets converted to natural coordinates of any face-directed sequence approach the interval
characterizing its gradient face, and their signed endpoints eventually agree with the
original targets (`eq:buslim`). The sequence keeps its original arbitrary indices. -/
theorem faceDirectedSequence_approachesFaceInterval
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (v : ℕ → Lattice)
    (hDirected : IsFaceDirectedSequence g ξ v) :
    ∃ left right : Direction,
      (∀ η : Direction, η ∈ gFace g ξ ↔
        left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1) ∧
      approachesFaceInterval
          (fun n : ℕ => ((v n).1.toNat, (v n).2.toNat)) left right ∧
        ∀ᶠ n : ℕ in atTop,
          ((v n).1.toNat : ℤ) = (v n).1 ∧
            ((v n).2.toNat : ℤ) = (v n).2 := by
  -- Compact interior endpoints give strict coordinate bounds for every face limit.
  obtain ⟨faceLeft, faceRight, _hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  obtain ⟨_, _, ⟨hliminf₁, hlimsup₁⟩, _hliminf₂⟩ :=
    normalized_face_coordinate_liminf_bounds g ξ v hDirected faceLeft faceRight
      (fun ζ => hInterval ξ ζ)
  have hCoordinateEscape :=
    faceDirectedSequence_coordinates_tendsto μ hμ hmoment g hShape ξ v hDirected
  rcases hDirected with ⟨hNorm, _hFaces⟩
  let p : ℕ → ℝ × ℝ := fun n => normalizedLatticePoint (v n)
  let r₁ : ℕ → ℝ := fun n => (p n).1
  -- Eventual coordinate escape makes conversion to natural coordinates exact on a tail.
  have hFirstNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ (v n).1 :=
    tendsto_atTop.1 hCoordinateEscape.1 0
  have hSecondNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ (v n).2 :=
    tendsto_atTop.1 hCoordinateEscape.2 0
  let targets : ℕ → ℕ × ℕ := fun n => ((v n).1.toNat, (v n).2.toNat)
  have hFirstCast (n : ℕ) (hn : 0 ≤ (v n).1) :
      ((targets n).1 : ℝ) = ((v n).1 : ℝ) := by
    dsimp [targets]
    exact_mod_cast (Int.toNat_of_nonneg hn)
  have hSecondCast (n : ℕ) (hn : 0 ≤ (v n).2) :
      ((targets n).2 : ℝ) = ((v n).2 : ℝ) := by
    dsimp [targets]
    exact_mod_cast (Int.toNat_of_nonneg hn)
  let targetRatio : ℕ → ℝ := fun n =>
    ((targets n).1 : ℝ) / (((targets n).1 + (targets n).2 : ℕ) : ℝ)
  have hTargetLevelEq : ∀ᶠ n : ℕ in atTop,
      (((targets n).1 + (targets n).2 : ℕ) : ℝ) = latticeNorm (v n) := by
    filter_upwards [hFirstNonneg, hSecondNonneg] with n hFirstN hSecondN
    have hFirstN' := hFirstCast n hFirstN
    have hSecondN' := hSecondCast n hSecondN
    have hFirstRealNonneg : 0 ≤ ((v n).1 : ℝ) := by exact_mod_cast hFirstN
    have hSecondRealNonneg : 0 ≤ ((v n).2 : ℝ) := by exact_mod_cast hSecondN
    dsimp [latticeNorm]
    rw [Nat.cast_add, hFirstN', hSecondN', abs_of_nonneg hFirstRealNonneg,
      abs_of_nonneg hSecondRealNonneg]
  have hTargetLevel : Tendsto (fun n : ℕ => (targets n).1 + (targets n).2)
      atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [tendsto_atTop.1 hNorm (K : ℝ), hTargetLevelEq] with n hNormN hLevelEq
    have hLower : (K : ℝ) ≤ (((targets n).1 + (targets n).2 : ℕ) : ℝ) := by
      rw [hLevelEq]
      exact hNormN
    exact_mod_cast hLower
  have hTargetRatioEq : ∀ᶠ n : ℕ in atTop, targetRatio n = r₁ n := by
    filter_upwards [hFirstNonneg, hSecondNonneg, hTargetLevelEq] with n hFirstN hSecondN hLevelEq
    have hFirstN' := hFirstCast n hFirstN
    dsimp [targetRatio, r₁, p, normalizedLatticePoint]
    rw [hFirstN', hLevelEq]
  have hTargetLiminfEq : liminf targetRatio atTop = liminf r₁ atTop :=
    Filter.liminf_congr hTargetRatioEq
  have hTargetLimsupEq : limsup targetRatio atTop = limsup r₁ atTop :=
    Filter.limsup_congr hTargetRatioEq
  have hTargetLiminf : ((faceLeft ξ).val.1 : ℝ) ≤ liminf targetRatio atTop := by
    rw [hTargetLiminfEq]
    exact hliminf₁
  have hTargetLimsup : limsup targetRatio atTop ≤ ((faceRight ξ).val.1 : ℝ) := by
    rw [hTargetLimsupEq]
    exact hlimsup₁
  have hAgreement : ∀ᶠ n : ℕ in atTop,
      ((targets n).1 : ℤ) = (v n).1 ∧ ((targets n).2 : ℤ) = (v n).2 := by
    filter_upwards [hFirstNonneg, hSecondNonneg] with n hFirstN hSecondN
    exact ⟨Int.toNat_of_nonneg hFirstN, Int.toNat_of_nonneg hSecondN⟩
  refine ⟨faceLeft ξ, faceRight ξ, hInterval ξ, ?_, ?_⟩
  · exact ⟨hTargetLevel, hTargetLiminf, hTargetLimsup⟩
  · simpa only [targets] using hAgreement

/-- A fixed signed start turns a face-directed target sequence into natural displacements
approaching the interval characterizing the same gradient face. The translated endpoints
eventually recover the original signed targets (`eq:buslim`). -/
theorem faceDirectedSequence_translated_targets
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (v : ℕ → Lattice)
    (hDirected : IsFaceDirectedSequence g ξ v) (x : Lattice) :
    ∃ left right : Direction,
      (∀ η : Direction, η ∈ gFace g ξ ↔
        left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1) ∧
      let targets : ℕ → ℕ × ℕ := fun n => ((v n).1.toNat, (v n).2.toNat)
      let d : ℕ → ℕ × ℕ := fun n =>
        ((((targets n).1 : ℤ) - x.1).toNat, (((targets n).2 : ℤ) - x.2).toNat)
      approachesFaceInterval d left right ∧
        ∀ᶠ n : ℕ in atTop, x + latticeEndpoint (d n) = v n := by
  -- Normalize once, then reuse the fixed-start translation asymptotics.
  obtain ⟨faceLeft, faceRight, hInterval, hBase, hAgreement⟩ :=
    faceDirectedSequence_approachesFaceInterval
    μ hμ hmoment g hShape ξ v hDirected
  let targets : ℕ → ℕ × ℕ := fun n => ((v n).1.toNat, (v n).2.toNat)
  let d : ℕ → ℕ × ℕ := fun n =>
    ((((targets n).1 : ℤ) - x.1).toNat, (((targets n).2 : ℤ) - x.2).toNat)
  have hAsymptotics :=
    Busemann.approachesFaceInterval_translated_displacement_asymptotics
      targets faceLeft faceRight hBase x
  have hTotal : Tendsto (fun n : ℕ => (d n).1 + (d n).2) atTop atTop := by
    simpa only [d, targets] using hAsymptotics.1
  let baseRatio : ℕ → ℝ := fun n =>
    ((targets n).1 : ℝ) / (((targets n).1 + (targets n).2 : ℕ) : ℝ)
  let translatedRatio : ℕ → ℝ := fun n =>
    ((d n).1 : ℝ) / (((d n).1 + (d n).2 : ℕ) : ℝ)
  let error : ℕ → ℝ := fun n => translatedRatio n - baseRatio n
  have hError : Tendsto error atTop (𝓝 0) := by
    simpa only [error, translatedRatio, baseRatio, d, targets] using hAsymptotics.2
  have hRatioIdentity (n : ℕ) : translatedRatio n = baseRatio n + error n := by
    dsimp [error]
    ring
  -- Both natural ratios stay between zero and one, including zero levels.
  have hBaseBounds (n : ℕ) : 0 ≤ baseRatio n ∧ baseRatio n ≤ 1 := by
    dsimp [baseRatio]
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.le_add_right (targets n).1 (targets n).2
  have hBaseBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) baseRatio :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hBaseBounds n).1)
  have hBaseAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) baseRatio :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hBaseBounds n).2)
  have hBaseLiminf : ((faceLeft.val.1 : ℝ)) ≤ liminf baseRatio atTop := by
    simpa only [baseRatio] using hBase.2.1
  have hBaseLimsup : limsup baseRatio atTop ≤ ((faceRight.val.1 : ℝ)) := by
    simpa only [baseRatio] using hBase.2.2
  have hErrorLiminf : liminf error atTop = 0 := hError.liminf_eq
  have hErrorLimsup : limsup error atTop = 0 := hError.limsup_eq
  have hTranslatedEqSum : translatedRatio =ᶠ[atTop]
      (fun n : ℕ => baseRatio n + error n) :=
    Eventually.of_forall hRatioIdentity
  have hTranslatedLiminf : ((faceLeft.val.1 : ℝ)) ≤ liminf translatedRatio atTop := by
    calc
      ((faceLeft.val.1 : ℝ)) ≤ liminf baseRatio atTop + liminf error atTop := by
        rw [hErrorLiminf]
        simpa using hBaseLiminf
      _ ≤ liminf (fun n : ℕ => baseRatio n + error n) atTop :=
        le_liminf_add hBaseBelow hBaseAbove hError.isBoundedUnder_ge
          hError.isCoboundedUnder_ge
      _ = liminf translatedRatio atTop :=
        (Filter.liminf_congr hTranslatedEqSum).symm
  have hTranslatedLimsup : limsup translatedRatio atTop ≤ ((faceRight.val.1 : ℝ)) := by
    calc
      limsup translatedRatio atTop =
          limsup (fun n : ℕ => baseRatio n + error n) atTop :=
        Filter.limsup_congr hTranslatedEqSum
      _ ≤ limsup baseRatio atTop + limsup error atTop :=
        limsup_add_le hBaseBelow hBaseAbove hError.isCoboundedUnder_le
          hError.isBoundedUnder_le
      _ ≤ ((faceRight.val.1 : ℝ)) := by
        rw [hErrorLimsup]
        simpa using hBaseLimsup
  -- The translated natural endpoint eventually equals the original signed target.
  obtain ⟨Nreach, hReach⟩ :=
    Busemann.approachesFaceInterval_eventually_reaches targets faceLeft faceRight hBase x
  have hEndpointAgreement : ∀ᶠ n : ℕ in atTop,
      x + latticeEndpoint (d n) = v n := by
    filter_upwards [eventually_atTop.2 ⟨Nreach, hReach⟩, hAgreement] with n hn hagree
    have hEndpoint : latticeEndpoint (targets n) = v n := Prod.ext hagree.1 hagree.2
    have hDisplacement := add_cast_natDisplacement x (latticeEndpoint (targets n)) hn.1
    simpa only [d, natDisplacement, latticeEndpoint] using hDisplacement.trans hEndpoint
  refine ⟨faceLeft, faceRight, hInterval, ?_, hEndpointAgreement⟩
  exact ⟨hTotal, hTranslatedLiminf, hTranslatedLimsup⟩

/-- Arbitrary face-directed targets eventually lie northeast of every fixed site (`eq:buslim`).
Both signed coordinate comparisons hold on one tail. -/
theorem faceDirectedSequence_eventually_reaches
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (v : ℕ → Lattice)
    (hDirected : IsFaceDirectedSequence g ξ v) (x : Lattice) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x ≤ v n := by
  -- Coordinate escape holds at the original, arbitrary target indices.
  obtain ⟨hFirst, hSecond⟩ := faceDirectedSequence_coordinates_tendsto
    μ hμ hmoment g hShape ξ v hDirected
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_atTop.1 hFirst) x.1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((tendsto_atTop.1 hSecond) x.2)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  change x.1 ≤ (v n).1 ∧ x.2 ≤ (v n).2
  exact ⟨hN₁ n hn₁, hN₂ n hn₂⟩

end LPP.NoThreeGeodesics
