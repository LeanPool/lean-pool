/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxOffer
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw

/-!
# Helpers for `blockWalk_covariance`: the master world

Source: Part V, Sections 9.4 and 9.5.

`MGood π L φ z kb x`: every completion `κ` of the master world `x` is a grid world on which the
longitudinal road
corresponds to that of its translate (and the walls do). It holds almost surely (`ae_mgood`:
covariance of the road,
transferred to the grid world by `completionWorld_law`, for each of the countably many completions).
Under it, the
completions of the translated master world are the translates of those of `x`
(`completionWorld_translate`), so the column
costs, the selected ends, the alternative costs and the selected walks of block `m + k` in `x` are
those of block `m` in the
translated world, shifted by `kb = k b` and translated by `z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
open AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Every completion of the master world `x` corresponds to its translate on `G` and on the walls.
-/
def MGood (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (z : ℤ × ℤ) (kb : ℤ) (x : World π.U BlockLabel) :
  Prop :=
  ∀ κ : Completion, ∃ kG : ℤ, Good π φ z kb kG (completionWorld π L κ x)

instance : Countable Completion :=
  Function.Injective.countable (f := fun κ : Completion =>
    match κ with
    | .primary => (none : Option (ℤ × Fin 4))
    | .offer m c => some (m, c)) (by
      intro a b h
      cases a <;> cases b <;> simp_all)

/-- Almost surely every completion of the master world corresponds to its translate. -/
theorem ae_mgood
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), MGood π L φ z kb x := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  unfold MGood
  rw [ae_all_iff]
  intro κ
  have hmp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L κ
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_long F hPF p hp hMoment hAtom hμ π hz)] with x
    hx
  obtain ⟨kG, hkG⟩ := hx
  exact ⟨kG, ⟨hkG, fun i => wall_corr F hPF p hp hMoment hAtom hμ π φ hz _ i⟩⟩

/-! ### The translated master world -/

section Master

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {z : ℤ × ℤ} {k : ℤ} {x : World π.U BlockLabel}

theorem crossingCost_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
  directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (i : ℤ) :
    crossingCost π L φ (i + k * blockLength L) x =
      crossingCost π L φ i (translateBlockWorld π z (k * blockLength L) k x) := by
  obtain ⟨kG, hg⟩ := hx .primary
  have hcw : completionWorld π L .primary (translateBlockWorld π z (k * blockLength L) k x) =
      Tg π z (k * blockLength L) (completionWorld π L .primary x) :=
    completionWorld_translate π L hz .primary x
  rw [crossingCost_eq_gCost, crossingCost_eq_gCost, hcw]
  exact gCost_translate hz hg i

theorem endSum_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (h₀ : ℤ) :
    endSum π L φ (h₀ + k * blockLength L) x =
      endSum π L φ h₀ (translateBlockWorld π z (k * blockLength L) k x) := by
  unfold endSum
  have : Finset.Icc (h₀ + k * blockLength L - blockR L) (h₀ + k * blockLength L + blockR L) =
      (Finset.Icc (h₀ - blockR L) (h₀ + blockR L)).map (addRightEmbedding (k * blockLength L)) := by
    rw [Finset.map_add_right_Icc]
    congr 1 <;> ring
  rw [this, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [addRightEmbedding_apply]
  rw [crossingCost_translate hz hx i]

theorem selectedBit_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
  directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (m : ℤ) :
    selectedBit π L φ (m + k) x =
      selectedBit π L φ m (translateBlockWorld π z (k * blockLength L) k x) := by
  unfold selectedBit
  rw [show (m + k) * blockLength L = m * blockLength L + k * blockLength L by ring,
    show m * blockLength L + k * blockLength L + blockShift L =
      (m * blockLength L + blockShift L) + k * blockLength L by ring,
    endSum_translate hz hx, endSum_translate hz hx]

theorem selectedEnd_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
  directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (m : ℤ) :
    selectedEnd π L φ (m + k) x =
      selectedEnd π L φ m (translateBlockWorld π z (k * blockLength L) k x) + k * blockLength L :=
        by
  rw [selectedEnd_eq, selectedEnd_eq, selectedBit_translate hz hx m]
  rw [show (m + k) * blockLength L = m * blockLength L + k * blockLength L by ring]
  ring

theorem selectedPair_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
  directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (m : ℤ) :
    selectedPair π L φ (m + k) x =
      selectedPair π L φ m (translateBlockWorld π z (k * blockLength L) k x) := by
  have h1 := selectedBit_translate hz hx m
  have h2 := selectedBit_translate hz hx (m + 1)
  rw [show m + 1 + k = m + k + 1 by ring] at h2
  apply Fin.ext
  change 2 * selectedBit π L φ (m + k) x + selectedBit π L φ (m + k + 1) x =
    2 * selectedBit π L φ m (translateBlockWorld π z (k * blockLength L) k x) +
      selectedBit π L φ (m + 1) (translateBlockWorld π z (k * blockLength L) k x)
  rw [h1, h2]

theorem offerCost_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA
  g))
    (hx : MGood π L φ z (k * blockLength L) x) (m : ℤ) (c : Fin 4) :
    offerCost π L φ (m + k) c x =
      offerCost π L φ m c (translateBlockWorld π z (k * blockLength L) k x) := by
  obtain ⟨kP, hP⟩ := hx .primary
  obtain ⟨kO, hO⟩ := hx (.offer (m + k) c)
  have hP' : completionWorld π L .primary (translateBlockWorld π z (k * blockLength L) k x) =
      Tg π z (k * blockLength L) (completionWorld π L .primary x) :=
    completionWorld_translate π L hz .primary x
  have hO' : completionWorld π L (.offer m c) (translateBlockWorld π z (k * blockLength L) k x) =
      Tg π z (k * blockLength L) (completionWorld π L (.offer (m + k) c) x) :=
    completionWorld_translate π L hz (.offer m c) x
  unfold offerCost
  congr 1
  rw [offerPrice_eq_gOfferPrice, offerPrice_eq_gOfferPrice, hP', hO', (pairEnds_add L m k c).1,
    (pairEnds_add L m k c).2, gOfferPrice_translate hz hP hO]

theorem columnWalk_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
  directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (i : ℤ) :
    columnWalk π L φ (i + k * blockLength L) x =
      (columnWalk π L φ i (translateBlockWorld π z (k * blockLength L) k x)).map (AnyWalk.translate
        z) := by
  obtain ⟨kG, hg⟩ := hx .primary
  have hcw : completionWorld π L .primary (translateBlockWorld π z (k * blockLength L) k x) =
      Tg π z (k * blockLength L) (completionWorld π L .primary x) :=
    completionWorld_translate π L hz .primary x
  rw [columnWalk_eq_cCol, columnWalk_eq_cCol, hcw]
  exact cCol_translate hz hg i

theorem blockWalk_translate (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA
  g))
    (hx : MGood π L φ z (k * blockLength L) x) (m : ℤ) :
    blockWalk π L φ (m + k) x =
      (blockWalk π L φ m (translateBlockWorld π z (k * blockLength L) k x)).map (AnyWalk.translate
        z) := by
  have hE := selectedEnd_translate hz hx m
  have hE1 : selectedEnd π L φ (m + k + 1) x =
      selectedEnd π L φ (m + 1) (translateBlockWorld π z (k * blockLength L) k x) + k * blockLength
        L := by
    have := selectedEnd_translate hz hx (m + 1)
    rwa [show m + 1 + k = m + k + 1 by ring] at this
  have hS := selectedPair_translate hz hx m
  have hsum : ∑ i ∈ Finset.Ico (selectedEnd π L φ (m + k) x) (selectedEnd π L φ (m + k + 1) x),
        crossingCost π L φ i x =
      ∑ i ∈ Finset.Ico (selectedEnd π L φ m (translateBlockWorld π z (k * blockLength L) k x))
        (selectedEnd π L φ (m + 1) (translateBlockWorld π z (k * blockLength L) k x)),
        crossingCost π L φ i (translateBlockWorld π z (k * blockLength L) k x) := by
    rw [hE, hE1]
    exact sum_Ico_reindex (fun i => crossingCost π L φ i x)
      (fun i => crossingCost π L φ i (translateBlockWorld π z (k * blockLength L) k x)) _ _ _
      (fun j => crossingCost_translate hz hx j)
  unfold blockWalk
  rw [hsum, hS, offerCost_translate hz hx]
  split_ifs with hc
  · unfold primaryBlockWalk
    rw [hE, hE1, add_sub_add_right_eq_sub]
    exact chainWalk_translate z _ (k * blockLength L) (fun i => columnWalk_translate hz hx i) _
  · rw [offerBlockWalk_eq_gOfferWalk, offerBlockWalk_eq_gOfferWalk]
    obtain ⟨kP, hP⟩ := hx .primary
    obtain ⟨kO, hO⟩ := hx (.offer (m + k) (selectedPair π L φ m
      (translateBlockWorld π z (k * blockLength L) k x)))
    have hP' : completionWorld π L .primary (translateBlockWorld π z (k * blockLength L) k x) =
        Tg π z (k * blockLength L) (completionWorld π L .primary x) :=
      completionWorld_translate π L hz .primary x
    have hO' : completionWorld π L (.offer m (selectedPair π L φ m
          (translateBlockWorld π z (k * blockLength L) k x)))
        (translateBlockWorld π z (k * blockLength L) k x) =
        Tg π z (k * blockLength L) (completionWorld π L (.offer (m + k) (selectedPair π L φ m
          (translateBlockWorld π z (k * blockLength L) k x))) x) :=
      completionWorld_translate π L hz (.offer m _) x
    rw [hP', hO', (pairEnds_add L m k _).1, (pairEnds_add L m k _).2]
    exact gOfferWalk_translate hz hP hO _ _

end Master

end AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux
