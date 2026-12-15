/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxMain

/-!
# Helpers for `blockTranslation`: translation of the column and alternative costs

Source: Part V, Sections 9.1, 9.4 and 9.5.

The translation `translateBlockWorld π z kb j` of the master world (Core) preserves the world law
(`BlockWalkCovarianceAux.measurePreserving_translateBlockWorld`). For `toPlane z = kb (n A)`:

* the primary completion of the translated world is the translate `Tg` of the primary completion of
the world, for
  every `kb` and every block shift `j` (`completionWorld_translate_primary`: the retained set of the
  primary
  completion `|ξ₂| ≤ 3s/5` is invariant under translation along `A`);
* almost surely the primary completion of the world corresponds to its translate on `G` and on the
walls
  (`ae_good_primary`: covariance of the road, transferred through `completionWorld_law`), so that
  the column
  cost `Z_{i + kb}(x) = Z_i(T x)` (`BlockWalkCovarianceAux.gCost_translate`).

For `kb = k b` and the shift `k` of the completions, `BlockWalkCovarianceAux.crossingCost_translate`
and
`offerCost_translate` give the second clause. The lattice vector `z` is a multiple of the period
lattice vector of
the admissible road `A` of the pair (`AdmissibleRoad.period_lattice`), so no divisibility of `n` is
needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockTranslationAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
open AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux
open AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The primary completion of the translated master world is the translate of the primary completion
of the master
world, for every translation along `A` and every shift of the completions. -/
theorem completionWorld_translate_primary (π : RoadPair P g n) (L : ℕ) {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (j : ℤ) (x : World π.U BlockLabel) :
    completionWorld π L .primary (translateBlockWorld π z kb j x) =
      Tg π z kb (completionWorld π L .primary x) := by
  classical
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => ?_)
  · have hiff : Bridge.edgeShift z e ∈ retainedEdges g n L .primary ↔
        e ∈ retainedEdges g n L .primary := by
      simp only [retainedEdges, Set.mem_ofPred_eq, edgeMidpoint_edgeShift, abCoord_shift_one hz]
    simp only [completionWorld, Tg, worldTransform, worldShift, relabel, translateBlockWorld,
    Function.comp_apply,
      mixConfig, blockLabelShift_none, complShift]
    by_cases he : e ∈ retainedEdges g n L .primary
    · simp [he, hiff.2 he]
    · have he' : Bridge.edgeShift z e ∉ retainedEdges g n L .primary := fun h => he (hiff.1 h)
      simp [he, he']
  · simp only [completionWorld, Tg, worldTransform, worldShift, relabel, translateBlockWorld,
  gridEquiv_apply,
      blockLabelShift_completionLabel, complShift]

/-- Almost surely the primary completion of the master world corresponds to its translate on `G` and
on the walls.
-/
theorem ae_good_primary
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ kG : ℤ, Good π φ z kb kG (completionWorld π L .primary x)
    := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hmp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_long F hPF p hp hMoment hAtom hμ π hz)]
    with x hx
  obtain ⟨kG, hkG⟩ := hx
  exact ⟨kG, ⟨hkG, fun i => wall_corr F hPF p hp hMoment hAtom hμ π φ hz _ i⟩⟩

/-- The block construction commutes with translation through whole columns, resp. whole blocks. -/
theorem blockTranslation_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (q_s : ℕ) (hq : q_s % 8000 = 1)
    (hg : (g.s : ℝ) = 8000 / (q_s : ℝ)) :
    ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
      letI := worldMeasurableSpace π.U BlockLabel
      (∀ k : ℤ, ∃ T : World π.U BlockLabel → World π.U BlockLabel,
        MeasurePreserving T (worldLaw P π.U BlockLabel) (worldLaw P π.U BlockLabel) ∧
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ i : ℤ,
          crossingCost π L ((a : ℝ) * rowSpacing g) (i + k) x =
            crossingCost π L ((a : ℝ) * rowSpacing g) i (T x)) ∧
      (∀ k : ℤ, ∃ T : World π.U BlockLabel → World π.U BlockLabel,
        MeasurePreserving T (worldLaw P π.U BlockLabel) (worldLaw P π.U BlockLabel) ∧
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
          (∀ i : ℤ, crossingCost π L ((a : ℝ) * rowSpacing g) (i + k * blockLength L) x =
            crossingCost π L ((a : ℝ) * rowSpacing g) i (T x)) ∧
          ∀ (m : ℤ) (c : Fin 4), offerCost π L ((a : ℝ) * rowSpacing g) (m + k) c x =
            offerCost π L ((a : ℝ) * rowSpacing g) m c (T x)) := by
  have _ := hq
  have _ := hg
  refine ⟨1, 1, fun n _ _ π L a _ => ?_⟩
  let := worldMeasurableSpace π.U BlockLabel
  obtain ⟨z₁, hz₁⟩ := π.roadA.period_lattice
  have hlat : ∀ c : ℤ, toPlane (c • z₁) = (c : ℝ) • ((n : ℝ) • directionA g) := fun c => by
    rw [AnchorMeansAux.toPlane_zsmul_lattice, hz₁]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · refine ⟨translateBlockWorld π (k • z₁) k 0, measurePreserving_translateBlockWorld F hPF π _ k 0,
  ?_⟩
    filter_upwards [ae_good_primary F hPF p hp hMoment hAtom hμ π L ((a : ℝ) * rowSpacing g) (hlat
    k)] with x hx i
    obtain ⟨kG, hkG⟩ := hx
    rw [crossingCost_eq_gCost, crossingCost_eq_gCost, completionWorld_translate_primary π L (hlat k)
    0 x]
    exact gCost_translate (hlat k) hkG i
  · have hz : toPlane ((k * blockLength L) • z₁) =
        ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g) := hlat _
    refine ⟨translateBlockWorld π ((k * blockLength L) • z₁) (k * blockLength L) k,
      measurePreserving_translateBlockWorld F hPF π _ _ k, ?_⟩
    filter_upwards [ae_mgood F hPF p hp hMoment hAtom hμ π L ((a : ℝ) * rowSpacing g) hz] with x hx
    exact ⟨fun i => crossingCost_translate hz hx i, fun m c => offerCost_translate hz hx m c⟩

end AhlbergHoffman.Strict.Improvement.BlockTranslationAux
