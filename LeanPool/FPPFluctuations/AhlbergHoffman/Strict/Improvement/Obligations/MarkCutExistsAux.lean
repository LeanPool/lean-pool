/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkCutExistsAuxBasic

/-!
# The terminal arc of a mark meets every tested wall

Deterministic core of `markCut_exists` (Part V, Section 7.3, "Every tested wall for this face
separates the two
endpoints, since `|v(x) - v(b)| ≤ 1` and `4 > 2 + 2r`. The arc stays in the square. … Planar
separation gives a
meeting.").

* `arc_core`: for a road tracked in `(A,B)` coordinates by a wall `w` (in the transverse coordinate
`t`), a slice
  `γ[e, k₀]` of a lattice walk that stays within `H + 1` of the mark `γ(k₀)` in the longitudinal
  coordinate, whose
  signed transverse coordinate `sg · ξ_t` increases by `H = 4(m + 2)` and whose mark lies in the
  cell of `b`, has a
  vertex that is a vertex occurrence of the wall `w = b_t - sg · 4 j`, `1 ≤ j ≤ m`.
* `main`: the four faces `±ξ₁, ±ξ₂`, with the candidate walls `candidateWall b face j`, given the
strips of all grid
  walls.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MarkCutExistsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The terminal arc of a mark meets a wall at distance `4 j` from the cell of the mark (Part V,
Section 7.3).
-/
theorem arc_core (g : RoadGeometry f) (n : ℕ+) (t t' : Fin 2) (htt : t ≠ t') (p : ParametrizedWalk)
  (w : ℝ)
    (hs : ∀ u : ℝ, |abCoord g ((1 / (n : ℝ)) • walkPoint p u) t - w| ≤ 1 ∧
      |abCoord g ((1 / (n : ℝ)) • walkPoint p u) t' - p.val.2 u| ≤ 1)
    {a b : ℤ × ℤ} (γ : grid.Walk a b) (e k₀ : ℕ) (he : e ≤ k₀)
    (ξ : ℕ → Fin 2 → ℝ) (hξ : ∀ k, ξ k = abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k)))
    (m H j : ℕ) (hH : H = 4 * (m + 2)) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (cb cb' sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (hw : w = cb - sg * (4 * j))
    (hcell : cb ≤ ξ k₀ t ∧ ξ k₀ t < cb + 1) (hcell' : cb' ≤ ξ k₀ t' ∧ ξ k₀ t' < cb' + 1)
    (harc : ∀ k, e ≤ k → k ≤ k₀ → |ξ k t' - ξ k₀ t'| ≤ (H : ℝ) + 1)
    (hadv : (H : ℝ) ≤ sg * (ξ k₀ t - ξ e t)) :
    ∃ k, e ≤ k ∧ k ≤ k₀ ∧ ∃ i : ℤ, p.val.1 i = γ.getVert k := by
  obtain ⟨σ, hσ⟩ := exists_subwalk γ he
  have hHr : (H : ℝ) = 4 * ((m : ℝ) + 2) := by rw [hH]; push_cast; ring
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hbox : ∀ y ∈ σ.support, cb' - H - 2 < abCoord g ((1 / (n : ℝ)) • toPlane y) t' ∧
      abCoord g ((1 / (n : ℝ)) • toPlane y) t' < cb' + H + 3 := by
    intro y hy
    obtain ⟨k, hk1, hk2, rfl⟩ := hσ y hy
    rw [← hξ]
    have := abs_le.1 (harc k hk1 hk2)
    constructor <;> linarith [this.1, this.2, hcell'.1, hcell'.2]
  have hends : (abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert e)) t < w - 1 ∧
        w + 1 < abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k₀)) t) ∨
      (abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k₀)) t < w - 1 ∧
        w + 1 < abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert e)) t) := by
    rw [← hξ, ← hξ]
    rcases hsg with rfl | rfl
    · left
      constructor <;> nlinarith [hcell.1, hcell.2]
    · right
      constructor <;> nlinarith [hcell.1, hcell.2]
  obtain ⟨y, hy, i, hi⟩ := meets_wall_gen g n t t' htt w (cb' - H - 2) (cb' + H + 3) p hs σ hbox
    hends
  obtain ⟨k, hk1, hk2, rfl⟩ := hσ y hy
  exact ⟨k, hk1, hk2, i, hi⟩

/-- The terminal arc of a mark meets every tested wall of the entry face, given the tracking of all
grid roads
(Part V, Section 7.3). The four faces are `(face, sg, t)` as in `markCut_exists`. -/
theorem main (g : RoadGeometry f) (n : ℕ+)
    (hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ))
    (W : Bool × ℤ → ParametrizedWalk)
    (htrack : ∀ (ℓ : Bool × ℤ) (u : ℝ),
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (W ℓ) u - (1 / (n : ℝ)) • toPlane (gridRoad g n 0 ℓ).shift
      -
        (W ℓ).val.2 u • copyDirection g (gridRoad g n 0 ℓ))‖ ≤ (g.s : ℝ) / 1000)
    (m H : ℕ) (hm : 4 < m) (hH : H = 4 * (m + 2))
    {a b : ℤ × ℤ} (γ : grid.Walk a b) (e k₀ : ℕ) (he : e ≤ k₀)
    (ξ : ℕ → Fin 2 → ℝ) (hξ : ∀ k, ξ k = abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k)))
    (c : ℤ × ℤ) (face : Face) (sg : ℝ) (t : Fin 2)
    (hface : (face = Face.plusXi₁ ∧ sg = 1 ∧ t = 0) ∨ (face = Face.minusXi₁ ∧ sg = -1 ∧ t = 0) ∨
      (face = Face.plusXi₂ ∧ sg = 1 ∧ t = 1) ∨ (face = Face.minusXi₂ ∧ sg = -1 ∧ t = 1))
    (hcell : ∀ i : Fin 2, cellCoord c i ≤ ξ k₀ i ∧ ξ k₀ i < cellCoord c i + 1)
    (harc : ∀ k, e ≤ k → k ≤ k₀ → ∀ i : Fin 2, |ξ k i - ξ k₀ i| ≤ (H : ℝ) + 1)
    (hadv : (H : ℝ) ≤ sg * (ξ k₀ t - ξ e t)) :
    ∀ j ∈ candidateIndices m, ∃ k, e ≤ k ∧ k ≤ k₀ ∧ ∃ i : ℤ,
      (W (candidateWall c face j)).val.1 i = γ.getVert k := by
  intro j hj
  rw [candidateIndices, Finset.mem_Icc, max_eq_left (by omega : 1 ≤ m)] at hj
  obtain ⟨hj1, hjm⟩ := hj
  have h0 : cellCoord c 0 = (c.1 : ℝ) := by simp [cellCoord]
  have h1 : cellCoord c 1 = (c.2 : ℝ) := by simp [cellCoord]
  rcases hface with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact arc_core g n 0 1 (by decide) _ _
      (fun u => strip_B g n hn _ _ (htrack (true, c.1 - 4 * (j : ℤ))) u) γ e k₀ he ξ hξ m H j hH hj1
      hjm
      (cellCoord c 0) (cellCoord c 1) 1 (Or.inl rfl) (by rw [h0]; push_cast; ring)
      (hcell 0) (hcell 1) (fun k h1 h2 => harc k h1 h2 1) hadv
  · exact arc_core g n 0 1 (by decide) _ _
      (fun u => strip_B g n hn _ _ (htrack (true, c.1 + 4 * (j : ℤ))) u) γ e k₀ he ξ hξ m H j hH hj1
      hjm
      (cellCoord c 0) (cellCoord c 1) (-1) (Or.inr rfl) (by rw [h0]; push_cast; ring)
      (hcell 0) (hcell 1) (fun k h1 h2 => harc k h1 h2 1) hadv
  · exact arc_core g n 1 0 (by decide) _ _
      (fun u => strip_A g n hn _ _ (htrack (false, c.2 - 4 * (j : ℤ))) u) γ e k₀ he ξ hξ m H j hH
      hj1 hjm
      (cellCoord c 1) (cellCoord c 0) 1 (Or.inl rfl) (by rw [h1]; push_cast; ring)
      (hcell 1) (hcell 0) (fun k h1 h2 => harc k h1 h2 0) hadv
  · exact arc_core g n 1 0 (by decide) _ _
      (fun u => strip_A g n hn _ _ (htrack (false, c.2 + 4 * (j : ℤ))) u) γ e k₀ he ξ hξ m H j hH
      hj1 hjm
      (cellCoord c 1) (cellCoord c 0) (-1) (Or.inr rfl) (by rw [h1]; push_cast; ring)
      (hcell 1) (hcell 0) (fun k h1 h2 => harc k h1 h2 0) hadv

end AhlbergHoffman.Strict.Improvement.MarkCutExistsAux
