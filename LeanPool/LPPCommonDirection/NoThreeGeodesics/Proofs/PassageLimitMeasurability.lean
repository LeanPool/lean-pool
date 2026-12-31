/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.LatticeNormalization
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-!
# Measurability of simultaneous passage limits

Countably many finite-target tests express passage convergence along every sequence directed
into a fixed face. This proves measurability of the simultaneous limit event in Theorem 3.4 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private noncomputable def gFaceInRealPlane (g : DifferentiableShape) (ξ : Direction) : Set
    (ℝ × ℝ) :=
  quadrantInclusion '' (Subtype.val '' gFace g ξ)

private noncomputable def faceTargetFilter (g : DifferentiableShape)
    (ξ : Direction) : Filter Lattice :=
  comap latticeNorm atTop ⊓
    comap (fun z => Metric.infDist (normalizedLatticePoint z) (gFaceInRealPlane g ξ)) (𝓝 0)

private instance faceTargetFilter_countablyGenerated (g : DifferentiableShape) (ξ : Direction) :
    (faceTargetFilter g ξ).IsCountablyGenerated := by
  unfold faceTargetFilter
  infer_instance

private theorem faceDirectedSequence_iff_tendsto_targetFilter
    (g : DifferentiableShape) (ξ : Direction)
    (hCompact : IsCompact (gFace g ξ)) (v : ℕ → Lattice) :
    IsFaceDirectedSequence g ξ v ↔ Tendsto v atTop (faceTargetFilter g ξ) := by
  have hContinuous : Continuous (fun η : Direction => quadrantInclusion η.val) := by
    dsimp only [quadrantInclusion]
    fun_prop
  have hK : IsCompact (gFaceInRealPlane g ξ) := by
    simpa only [gFaceInRealPlane, Set.image_image] using hCompact.image hContinuous
  have hNonempty : (gFaceInRealPlane g ξ).Nonempty :=
    ⟨quadrantInclusion ξ.val, ⟨ξ.val, ⟨ξ, rfl, rfl⟩, rfl⟩⟩
  change _ ↔ Tendsto v atTop
    (comap latticeNorm atTop ⊓
      comap (fun z => Metric.infDist (normalizedLatticePoint z) (gFaceInRealPlane g ξ)) (𝓝 0))
  rw [tendsto_inf, tendsto_comap_iff, tendsto_comap_iff]
  constructor
  · rintro ⟨hNorm, hCluster⟩
    refine ⟨hNorm, ?_⟩
    -- The compact ambient box turns the cluster-point condition into approach to the face.
    have hApproach : Tendsto (fun n => normalizedLatticePoint (v n)) atTop
        (𝓝ˢ (gFaceInRealPlane g ξ)) :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_nhdsSet_of_mapClusterPt
        (Eventually.of_forall fun n => normalizedLatticePoint_mem_box (v n))
        (fun η _ hη => hCluster η hη)
    have hSmall := (Metric.tendsto_nhdsSet hK hNonempty).mp hApproach
    exact tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le Metric.infDist_nonneg, fun b hb => hSmall b hb⟩
  · rintro ⟨hNorm, hDistance⟩
    refine ⟨hNorm, ?_⟩
    intro η hη
    -- Every normalized cluster has distance zero from the closed face.
    obtain ⟨φ, hφLimit, hφ⟩ := MapClusterPt.exists_seq_tendsto hη
    have hInfDist := (Metric.continuous_infDist_pt (gFaceInRealPlane g ξ)).tendsto η
    have hZero : Metric.infDist η (gFaceInRealPlane g ξ) = 0 :=
      tendsto_nhds_unique (hInfDist.comp hφLimit) (hDistance.comp hφ)
    exact (hK.isClosed.mem_iff_infDist_zero hNonempty).mpr hZero

/--
Passage convergence along every sequence directed into a fixed face is a measurable property of
the environment (`eq:buslim`). Countably many finite-target tests express this property before
any sequence is selected.
-/
theorem measurableSet_face_directed_passage_limits
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    MeasurableSet {ω : WeightEnvironment | ∀ v : ℕ → Lattice,
      IsFaceDirectedSequence g ξ v → ∀ x y : Lattice,
        Tendsto (fun n => finiteTargetDifference ω v x y n) atTop
          (𝓝 (fixedDirectionBusemann P ξ ω x y))} := by
  obtain ⟨_, _, hCompact, _⟩ := gFace_compact_endpoint_maps μ hμ hmoment g hShape
  let A : Set WeightEnvironment := {ω | ∀ x y : Lattice,
    Tendsto (fun z => finiteTargetDifference ω (fun _ => z) x y 0)
      (faceTargetFilter g ξ) (𝓝 (fixedDirectionBusemann P ξ ω x y))}
  have hAMeas : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro x
    apply MeasurableSet.iInter
    intro y
    have hField : Measurable (fun ω => fixedDirectionBusemann P ξ ω x y) :=
      measurable_branchField_fixed P ξ true x y
    exact measurableSet_tendsto_fun
      (fun z => measurable_finiteTargetDifference (fun _ => z) x y 0) hField
  have hEq : {ω : WeightEnvironment | ∀ v : ℕ → Lattice,
      IsFaceDirectedSequence g ξ v → ∀ x y : Lattice,
        Tendsto (fun n => finiteTargetDifference ω v x y n) atTop
          (𝓝 (fixedDirectionBusemann P ξ ω x y))} = A := by
    ext ω
    constructor
    · intro h x y
      -- Sequential characterization recovers the countable finite-target tests.
      apply Filter.tendsto_iff_seq_tendsto.mpr
      intro v hv
      exact h v ((faceDirectedSequence_iff_tendsto_targetFilter
        g ξ (hCompact ξ) v).mpr hv) x y
    · intro h v hv x y
      exact (h x y).comp ((faceDirectedSequence_iff_tendsto_targetFilter
        g ξ (hCompact ξ) v).mp hv)
  rw [hEq]
  exact hAMeas

end LPP.NoThreeGeodesics
