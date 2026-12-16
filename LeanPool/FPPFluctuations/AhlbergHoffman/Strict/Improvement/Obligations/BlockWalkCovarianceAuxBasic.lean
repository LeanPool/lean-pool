/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxPeriod

/-!
# Helpers for `blockWalk_covariance`: the translation of the master world

Source: Part V, Sections 9.4 and 9.5.

* `blockEquiv kb k`, `gridEquiv kb`: the relabelings of the master labels and of the grid labels
under the translation
  through `k` blocks (walls `W_i ↦ W_{i + kb}`, completions `offer m c ↦ offer (m + k) c`);
  `translateBlockWorld π z kb k = worldTransform π.U z (blockEquiv kb k)`, hence it preserves the
  world law.
* `completionWorld_translate`: the completion `κ` of the translated master world is the translate
`Tg` (the translation
  `worldTransform π.U z (gridEquiv kb)` of the grid worlds) of the completion `complShift k κ` of
  the master world.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Relabelings -/

/-- The relabeling of the grid labels: the wall `W_i` becomes `W_{i + kb}`, the roads `A` keep their
labels.
-/
def gridMap (kb : ℤ) (ℓ : Bool × ℤ) : Bool × ℤ := (ℓ.1, if ℓ.1 then ℓ.2 + kb else ℓ.2)

theorem gridMap_neg (kb : ℤ) (ℓ : Bool × ℤ) : gridMap (-kb) (gridMap kb ℓ) = ℓ := by
  obtain ⟨b, i⟩ := ℓ
  cases b <;> simp [gridMap]

/-- The relabeling of the grid labels as an equivalence. -/
def gridEquiv (kb : ℤ) : (Bool × ℤ) ≃ (Bool × ℤ) where
  toFun := gridMap kb
  invFun := gridMap (-kb)
  left_inv := gridMap_neg kb
  right_inv := fun ℓ => by simpa using gridMap_neg (-kb) ℓ

theorem gridEquiv_apply (kb : ℤ) (ℓ : Bool × ℤ) : gridEquiv kb ℓ = gridMap kb ℓ := rfl

/-- The relabeling of the master labels through `k` blocks. -/
theorem blockLabelShift_neg (kb k : ℤ) (ℓ : BlockLabel) :
    blockLabelShift (-kb) (-k) (blockLabelShift kb k ℓ) = ℓ := by
  obtain ⟨κ, o⟩ := ℓ
  rcases o with _ | ⟨b, i⟩
  · cases κ <;> simp [blockLabelShift]
  · cases κ <;> cases b <;> simp [blockLabelShift]

/-- The relabeling of the master labels through `k` blocks as an equivalence. -/
def blockEquiv (kb k : ℤ) : BlockLabel ≃ BlockLabel where
  toFun := blockLabelShift kb k
  invFun := blockLabelShift (-kb) (-k)
  left_inv := blockLabelShift_neg kb k
  right_inv := fun ℓ => by simpa using blockLabelShift_neg (-kb) (-k) ℓ

/-- The translation of the master world is a translation composed with a relabeling. -/
theorem translateBlockWorld_eq (π : RoadPair P g n) (z : ℤ × ℤ) (kb k : ℤ) :
    translateBlockWorld π z kb k = worldTransform π.U z (blockEquiv kb k) := rfl

/-- The translation of the grid worlds (through `z`, with the walls relabeled by `kb`). -/
def Tg (π : RoadPair P g n) (z : ℤ × ℤ) (kb : ℤ) : World π.U (Bool × ℤ) → World π.U (Bool × ℤ) :=
  worldTransform π.U z (gridEquiv kb)

/-- The translation of the master world preserves the world law. -/
theorem measurePreserving_translateBlockWorld
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (π : RoadPair P g n)
    (z : ℤ × ℤ) (kb k : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    MeasurePreserving (translateBlockWorld π z kb k) (worldLaw P π.U BlockLabel) (worldLaw P π.U
      BlockLabel) := by
  rw [translateBlockWorld_eq]
  exact measurePreserving_worldTransform P F hPF π.U z (blockEquiv kb k)

/-- The shift of the completions. -/
def complShift (k : ℤ) : Completion → Completion
  | .primary => .primary
  | .offer m c => .offer (m + k) c

theorem blockLabelShift_none (kb k : ℤ) (κ : Completion) :
    blockLabelShift kb k (κ, none) = (complShift k κ, none) := by
  cases κ <;> simp [blockLabelShift, complShift]

theorem blockLabelShift_completionLabel (kb k : ℤ) (κ : Completion) (ℓ : Bool × ℤ) :
    blockLabelShift kb k (completionLabel κ ℓ) = completionLabel (complShift k κ) (gridMap kb ℓ) :=
      by
  obtain ⟨b, i⟩ := ℓ
  cases κ with
  | primary => cases b <;> simp [blockLabelShift, completionLabel, complShift, gridMap]
  | offer m c =>
    cases b
    · by_cases h : i = 0 <;> simp [blockLabelShift, completionLabel, complShift, gridMap, h]
    · simp [blockLabelShift, completionLabel, complShift, gridMap]


/-! ### Geometry of the translation -/

theorem s_pos' (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt' (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  push_cast at h
  exact h

theorem one_sub_sq_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  have := s_pos' g
  have := s_lt' g
  nlinarith

theorem frame_directionA' (g : RoadGeometry f) : g.frame (directionA g) = ![1, (g.s : ℝ)] := by
  ext i
  fin_cases i <;> simp [directionA, frameV, frameW]

/-- The `(A, B)` coordinates of a multiple of `A`. -/
theorem abCoord_smul_A (g : RoadGeometry f) (c : ℝ) :
    abCoord g (c • directionA g) 0 = c ∧ abCoord g (c • directionA g) 1 = 0 := by
  have hd := (one_sub_sq_pos g).ne'
  have h := frame_directionA' g
  constructor
  · simp only [abCoord, Matrix.cons_val_zero, map_smul, h, Pi.smul_apply, smul_eq_mul]
    simp only [mul_one, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [div_eq_iff hd]
    ring
  · simp only [abCoord, Matrix.cons_val_one, map_smul, h, Pi.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_fin_one, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.cons_val_zero, mul_one, div_eq_zero_iff]
    left
    ring

/-- The coordinates `u, y` of a multiple of `A`. -/
theorem uyCoord_smul_A (g : RoadGeometry f) (c : ℝ) :
    uyCoord g (c • directionA g) 0 = (1 - (g.s : ℝ) ^ 2) * c ∧ uyCoord g (c • directionA g) 1 =
      (g.s : ℝ) * c := by
  obtain ⟨h0, h1⟩ := abCoord_smul_A g c
  constructor
  · simp [uyCoord, h0]
  · simp [uyCoord, h0, h1]

/-- The translation vector scaled to the unit lattice. -/
theorem scaled_toPlane {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) :
    (1 / (n : ℝ)) • toPlane z = (kb : ℝ) • directionA g := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [hz, smul_smul, smul_smul]
  congr 1
  field_simp

theorem abCoord_shift_zero {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (p : Plane) :
    abCoord g ((1 / (n : ℝ)) • (p + toPlane z)) 0 = abCoord g ((1 / (n : ℝ)) • p) 0 + kb := by
  rw [smul_add, abCoord_add', scaled_toPlane hz, (abCoord_smul_A g _).1]

theorem abCoord_shift_one {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (p : Plane) :
    abCoord g ((1 / (n : ℝ)) • (p + toPlane z)) 1 = abCoord g ((1 / (n : ℝ)) • p) 1 := by
  rw [smul_add, abCoord_add', scaled_toPlane hz, (abCoord_smul_A g _).2, add_zero]

theorem uyCoord_shift_one {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (p : Plane) :
    uyCoord g ((1 / (n : ℝ)) • (p + toPlane z)) 1 = uyCoord g ((1 / (n : ℝ)) • p) 1 + (g.s : ℝ) *
      kb := by
  rw [smul_add, uyCoord_add, scaled_toPlane hz, (uyCoord_smul_A g _).2]

theorem pairEnds_add (L : ℕ) (m k : ℤ) (p : Fin 4) :
    (pairEnds L (m + k) p).1 = (pairEnds L m p).1 + k * blockLength L ∧
      (pairEnds L (m + k) p).2 = (pairEnds L m p).2 + k * blockLength L := by
  simp only [pairEnds]
  constructor <;> ring

/-- Edge shifts through `z` move the retained edges of the completion `κ` to those of `complShift k
κ`.
-/
theorem retainedEdges_shift (L : ℕ) {z : ℤ × ℤ} {k : ℤ}
    (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g)) (κ : Completion) (e
      : Edge) :
    Bridge.edgeShift z e ∈ retainedEdges g n L (complShift k κ) ↔ e ∈ retainedEdges g n L κ := by
  cases κ with
  | primary =>
    simp only [complShift, retainedEdges, Set.mem_ofPred_eq, edgeMidpoint_edgeShift,
      abCoord_shift_one hz]
  | offer m c =>
    obtain ⟨h1, h2⟩ := pairEnds_add L m k c
    have hrow : ∀ x : ℝ, offerRow g (pairEnds L (m + k) c).1 (x + ((k * blockLength L : ℤ) : ℝ)) =
        offerRow g (pairEnds L m c).1 x + (g.s : ℝ) * ((k * blockLength L : ℤ) : ℝ) := by
      intro x
      rw [h1]
      unfold offerRow
      push_cast
      ring
    have hT1 : (((pairEnds L (m + k) c).1 : ℤ) : ℝ) = ((pairEnds L m c).1 : ℝ) + ((k * blockLength
      L : ℤ) : ℝ) := by
      rw [h1]; push_cast; ring
    have hT2 : (((pairEnds L (m + k) c).2 : ℤ) : ℝ) = ((pairEnds L m c).2 : ℝ) + ((k * blockLength
      L : ℤ) : ℝ) := by
      rw [h2]; push_cast; ring
    have e1 : ∀ a t K : ℝ, |a + K - (t + K)| = |a - t| := fun a t K => by congr 1; ring
    simp only [complShift, retainedEdges, Set.mem_ofPred_eq, edgeMidpoint_edgeShift,
      abCoord_shift_zero hz,
      uyCoord_shift_one hz, hT1, hT2, hrow, e1]

/-- The completion `κ` of the translated master world is the translate of the completion `complShift
k κ` of the
master world. -/
theorem completionWorld_translate (π : RoadPair P g n) (L : ℕ) {z : ℤ × ℤ} {k : ℤ}
    (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g)) (κ : Completion)
    (x : World π.U BlockLabel) :
    completionWorld π L κ (translateBlockWorld π z (k * blockLength L) k x) =
      Tg π z (k * blockLength L) (completionWorld π L (complShift k κ) x) := by
  classical
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => ?_)
  · have hiff := retainedEdges_shift L hz κ e
    simp only [completionWorld, Tg, worldTransform, worldShift, relabel, translateBlockWorld,
    Function.comp_apply,
      mixConfig, blockLabelShift_none]
    by_cases he : e ∈ retainedEdges g n L κ
    · simp [he, hiff.2 he]
    · have he' : Bridge.edgeShift z e ∉ retainedEdges g n L (complShift k κ) := fun h => he (hiff.1
    h)
      simp [he, he']
  · simp only [completionWorld, Tg, worldTransform, worldShift, relabel, translateBlockWorld,
  gridEquiv_apply,
      blockLabelShift_completionLabel]

end AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux
