/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRouteWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessGePotentialAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxDefs

/-!
# Vertices of road pieces in the box

Source: Part V, Section 7.2 ("tracking and the crossing parameter error thus give the stated orders
... all these walks lie in
the graph for `T_z`"). For `n` divisible enough the origins of the grid roads are rounded exactly,
so a vertex occurrence
`k` of a tracked grid road with label `ℓ` has `(A,B)` coordinates within `4r/3` of the nominal point
of its clock: the
longitudinal coordinate is the clock, the transverse coordinate is the label `ℓ.2`.

* `Tracks`, `ExactShifts`: the two properties of a grid world used in this module.
* `vertex_ab`: the coordinates of a vertex occurrence of a tracked grid road.
* `piece_mem_box`: the vertices between two occurrences whose clocks lie in a window inside the box
lie in the box.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_A coord_B
  abCoord_le
  s_lt' s_pos')
open AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux (vertex_coord boxVertices
  abCoord_shift_A
  abCoord_shift_B)

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

namespace RouteProof

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The walk of the grid road `ℓ` tracks its nominal line at every occurrence coordinate. -/
def Tracks (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (ℓ : Bool × ℤ) : Prop :=
  ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n 0 ℓ) w) u -
    (1 / (n : ℝ)) • toPlane (gridRoad g n 0 ℓ).shift -
    (copyWalk π (gridRoad g n 0 ℓ) w).val.2 u • copyDirection g (gridRoad g n 0 ℓ))‖ ≤
      (g.s : ℝ) / 1000

/-- The rounding of the origins of all grid roads is exact. -/
def ExactShifts (g : RoadGeometry f) (n : ℕ+) : Prop :=
  (∀ j : ℤ, toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g)) ∧
    ∀ i : ℤ, toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g)

theorem delta_le_one (g : RoadGeometry f) : 4 / 3 * ((g.s : ℝ) / 1000) ≤ 1 := by
  have := s_lt' g
  have := s_pos' g
  linarith

theorem six_delta_le (g : RoadGeometry f) : 6 * ((g.s : ℝ) / 1000) ≤ 1 / 2 := by
  have := s_lt' g
  have := s_pos' g
  linarith

theorem cellCoord_long (b : Bool) (z : ℤ × ℤ) : cellCoord z (cond b 1 0) = (longitudinal b z : ℝ)
  := by
  cases b <;> simp [cellCoord, longitudinal]

theorem cellCoord_trans (b : Bool) (z : ℤ × ℤ) : cellCoord z (cond b 0 1) = (transverse b z : ℝ) :=
  by
  cases b <;> simp [cellCoord, transverse]

/-- The coordinates of a vertex occurrence of a tracked grid road: the longitudinal coordinate is
within `4r/3` of the
clock and the transverse coordinate within `4r/3` of the label. -/
theorem vertex_ab (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (ℓ : Bool × ℤ) (hex : ExactShifts
g n)
    (ht : Tracks π w ℓ) (k : ℤ) :
    |abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 k))
        (cond ℓ.1 1 0) -
        (copyWalk π (gridRoad g n 0 ℓ) w).val.2 k| ≤ 4 / 3 * ((g.s : ℝ) / 1000) ∧
      |abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 k))
          (cond ℓ.1 0 1)
      - ℓ.2| ≤
        4 / 3 * ((g.s : ℝ) / 1000) := by
  obtain ⟨b, j⟩ := ℓ
  cases b
  · have h0 := vertex_coord π _ w ht k 0
    have h1 := vertex_coord π _ w ht k 1
    have hd : copyDirection g (gridRoad g n 0 (false, j)) = directionA g := by
      simp [copyDirection, gridRoad]
    rw [abCoord_shift_A g n j (hex.1 j) 0, hd, coord_A] at h0
    rw [abCoord_shift_A g n j (hex.1 j) 1, hd, coord_A] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, mul_one, mul_zero,
      add_zero] at h0 h1
    exact ⟨h0, h1⟩
  · have h0 := vertex_coord π _ w ht k 0
    have h1 := vertex_coord π _ w ht k 1
    have hd : copyDirection g (gridRoad g n 0 (true, j)) = directionB g := by
      simp [copyDirection, gridRoad]
    rw [abCoord_shift_B g n j (hex.2 j) 0, hd, coord_B] at h0
    rw [abCoord_shift_B g n j (hex.2 j) 1, hd, coord_B] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, mul_one, mul_zero,
      add_zero] at h0 h1
    exact ⟨h1, h0⟩

/-- A vertex occurrence of a tracked grid road lies in the box if its clock lies within `S/2 + 1` of
the longitudinal
coordinate of `z` and its label within `S/2 + 1` of the transverse coordinate. -/
theorem vertex_mem_box (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (ℓ : Bool × ℤ) (hex :
ExactShifts g n)
    (ht : Tracks π w ℓ) (S : ℕ) (z : ℤ × ℤ) (k : ℤ)
    (hl : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 k - (longitudinal ℓ.1 z : ℝ)| ≤
        ((S / 2 : ℕ) : ℝ) +
    1)
    (hτ : |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ ((S / 2 : ℕ) : ℝ) + 1) :
    (copyWalk π (gridRoad g n 0 ℓ) w).val.1 k ∈ boxVertices g n S z := by
  intro i
  obtain ⟨h1, h2⟩ := vertex_ab π w ℓ hex ht k
  have hδ := delta_le_one g
  have hi : i = cond ℓ.1 1 0 ∨ i = cond ℓ.1 0 1 := by
    cases ℓ.1 <;> fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [cellCoord_long]
    rw [abs_le] at h1 hl ⊢
    constructor <;> linarith [h1.1, h1.2, hl.1, hl.2]
  · rw [cellCoord_trans]
    rw [abs_le] at h2 hτ ⊢
    constructor <;> linarith [h2.1, h2.2, hτ.1, hτ.2]

/-- The vertices between two occurrences `a₁ ≤ a₂` of a tracked grid road lie in the box, if the
clocks of `a₁, a₂` lie
in a window inside `[long - S/2 - 1, long + S/2 + 1]`. -/
theorem piece_mem_box (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (ℓ : Bool × ℤ) (hex :
ExactShifts g n)
    (ht : Tracks π w ℓ) (S : ℕ) (z : ℤ × ℤ) {a₁ a₂ : ℤ} {L U : ℝ}
    (hL : L ≤ (copyWalk π (gridRoad g n 0 ℓ) w).val.2 a₁) (hU : (copyWalk π
        (gridRoad g n 0 ℓ) w).val.2
    a₂ ≤ U)
    (hLb : (longitudinal ℓ.1 z : ℝ) - ((S / 2 : ℕ) : ℝ) - 1 ≤ L)
    (hUb : U ≤ (longitudinal ℓ.1 z : ℝ) + ((S / 2 : ℕ) : ℝ) + 1)
    (hτ : |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ ((S / 2 : ℕ) : ℝ) + 1) (k : ℤ) (hk₁ : a₁ ≤ k) (hk₂
    : k ≤ a₂) :
    (copyWalk π (gridRoad g n 0 ℓ) w).val.1 k ∈ boxVertices g n S z := by
  refine vertex_mem_box π w ℓ hex ht S z k ?_ hτ
  have hmono := (copyWalk π (gridRoad g n 0 ℓ) w).property.2.1
  have c1 : (copyWalk π (gridRoad g n 0 ℓ) w).val.2 (a₁ : ℝ) ≤
      (copyWalk π (gridRoad g n 0 ℓ) w).val.2 (k : ℝ) :=
    hmono (by exact_mod_cast hk₁)
  have c2 : (copyWalk π (gridRoad g n 0 ℓ) w).val.2 (k : ℝ) ≤
      (copyWalk π (gridRoad g n 0 ℓ) w).val.2 (a₂ : ℝ) :=
    hmono (by exact_mod_cast hk₂)
  rw [abs_le]
  constructor <;> linarith

end RouteProof

end AhlbergHoffman.Strict.Improvement.AccountingAux
