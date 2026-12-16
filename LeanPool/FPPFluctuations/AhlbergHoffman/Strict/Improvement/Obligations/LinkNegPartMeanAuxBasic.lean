/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAuxBasic

/-!
# Helpers for `link_negPart_mean`: the band of a link lies in one cell neighborhood

Source: Part V, Section 8.1 ("At phase zero let `z` be the unit cell corner containing the nominal
row center on the first
wall. The entire band between the two walls, including its longitudinal margins, lies in `z + [-3K,
3K]²`.").

* `cell g k = (0, ⌊y_k⌋)`: the unit cell corner of the row center `(0, y_k)` of the first wall at
phase zero
  (`(A,B)` coordinates);
* `band_cell`: every vertex of an admissible crossing of column `0` at row `k` lies in `cell g k +
[-3K, 3K]²` in
  `(A,B)` coordinates as soon as `1 ≤ K`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.LinkNegPartMeanAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The unit cell corner (`(A,B)` coordinates) of the nominal center `(0, y_k)` of row `k` on the
first wall.
-/
noncomputable def cell (g : RoadGeometry f) (k : ℤ) : ℤ × ℤ := (0, ⌊rowHeight g k⌋)

/-- The vertices of an admissible crossing of column `0` at row `k` lie in the square of side `3K`
about the cell.
-/
theorem band_cell (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (k : ℤ) {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hγ : IsAdmissibleCrossing g n φ 0 k γ) (K : ℕ) (hK : 1 ≤ K) :
    ∀ v ∈ γ.support, ∀ i : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord (cell g k) i| ≤ 3 * (K : ℝ) := by
  intro v hv i
  obtain ⟨hband, -⟩ := hγ
  obtain ⟨h1, h2, h3⟩ := hband v hv
  obtain ⟨hs0, hs1, hd0, hd1⟩ := LinkLocalityAux.s_facts g
  set X : Plane := (1 / (n : ℝ)) • toPlane v with hX
  set ξ₁ := abCoord g X 0 with hξ₁
  set ξ₂ := abCoord g X 1 with hξ₂
  have hu : uyCoord g X 0 = (1 - (g.s : ℝ) ^ 2) * ξ₁ := by simp [uyCoord, hξ₁]
  have hy : uyCoord g X 1 = ξ₂ + (g.s : ℝ) * ξ₁ := by simp [uyCoord, hξ₂, hξ₁]
  rw [hu] at h2 h3
  rw [hy] at h1
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb : backAllowance g = (g.s : ℝ) / 20 := rfl
  have hbw : bandWidth g = (g.s : ℝ) / 50 := rfl
  rw [hb] at h2 h3
  rw [hbw] at h1
  simp only [Int.cast_zero, zero_mul, zero_sub, zero_add, one_mul] at h2 h3
  have hξ₁lo : -1 ≤ ξ₁ := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    nlinarith
  have hξ₁hi : ξ₁ ≤ 2 := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    nlinarith
  have hfl : (⌊rowHeight g k⌋ : ℝ) ≤ rowHeight g k := Int.floor_le _
  have hfl' : rowHeight g k < (⌊rowHeight g k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' := abs_le.1 h1
  have hc0 : cellCoord (cell g k) 0 = 0 := by simp [cellCoord, cell]
  have hc1 : cellCoord (cell g k) 1 = (⌊rowHeight g k⌋ : ℝ) := by simp [cellCoord, cell]
  fin_cases i
  · change |ξ₁ - cellCoord (cell g k) 0| ≤ 3 * (K : ℝ)
    rw [hc0, abs_le]
    constructor <;> nlinarith
  · change |ξ₂ - cellCoord (cell g k) 1| ≤ 3 * (K : ℝ)
    rw [hc1, abs_le]
    have hsξ : -(1 / 2 : ℝ) ≤ (g.s : ℝ) * ξ₁ ∧ (g.s : ℝ) * ξ₁ ≤ 1 / 2 := by
      constructor <;> nlinarith
    constructor <;> nlinarith [h1'.1, h1'.2]

end AhlbergHoffman.Strict.Improvement.LinkNegPartMeanAux
