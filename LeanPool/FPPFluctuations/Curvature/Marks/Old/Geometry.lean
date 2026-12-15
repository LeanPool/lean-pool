/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! The two faces of the layer containing a box site are separated from the anchors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At the origin the physical channel offset is the offset from the line of intercept zero. -/
theorem old_chanOffset_zero (t : ℝ) (L : ℕ) (z : Vertex 1) :
    chanOffset t L 0 0 z = lineOffset t 0 z := by
  have h : cutSite L 0 0 = 0 := by
    apply Prod.ext
    · change (0 : ℤ) * L = 0
      exact zero_mul _
    · rfl
  rw [chanOffset, h, sub_zero]

/-- Channel divisions have columns equal to the short length times the division index. -/
theorem old_shortCut_column (L ℓ K j : ℕ) :
    shortCut 0 ℓ K j * (L : ℤ) = (j : ℤ) * shortLen L ℓ K := by
  simp only [shortCut, shortLen, zero_add, Nat.cast_mul, mul_assoc]

/-- The box is far enough inside the short interval to connect to both faces of its layer. -/
theorem old_box_layer (t : ℝ) {L ℓ K j : ℕ} (hL : 1 ≤ L)
    (hs : 16 * L ≤ shortLen L ℓ K) (g : ℤ) (w R : ℝ)
    {z : Vertex 1} (hz : z ∈ candidateBox t L 0 0 ℓ K j g w R) :
    ∃ i : ℤ, i * (L : ℤ) ≤ z.1 ∧ z.1 ≤ (i + 1) * (L : ℤ) ∧
      (shortLen L ℓ K : ℝ) / 4 ≤ ((i : ℝ) - shortCut 0 ℓ K j) * L ∧
      (shortLen L ℓ K : ℝ) / 4 ≤ ((shortCut 0 ℓ K (j + 1) : ℝ) - (i + 1)) * L := by
  let i := z.1 / (L : ℤ)
  let s := shortLen L ℓ K
  let a := shortCut 0 ℓ K j
  let b := shortCut 0 ℓ K (j + 1)
  have hLp : 0 < (L : ℤ) := by omega
  have hlo : i * (L : ℤ) ≤ z.1 := Int.ediv_mul_le _ (ne_of_gt hLp)
  have hrem := Int.emod_lt_of_pos z.1 hLp
  have hrem' := Int.emod_add_mul_ediv z.1 (L : ℤ)
  have hcloser : z.1 ≤ (i + 1) * (L : ℤ) := by
    rw [add_mul, one_mul]
    change z.1 % (L : ℤ) + (L : ℤ) * i = z.1 at hrem'
    rw [mul_comm (L : ℤ) i] at hrem'
    omega
  have hdiff : b * (L : ℤ) = a * (L : ℤ) + s := by
    dsimp only [a, b, s]
    rw [old_shortCut_column, old_shortCut_column, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hboxlo : a * (L : ℤ) + ((3 * s / 8 : ℕ) : ℤ) ≤ z.1 := hz.1
  have hboxhi : z.1 ≤ a * (L : ℤ) + ((5 * s / 8 : ℕ) : ℤ) := hz.2.1
  have hleft : (s : ℤ) ≤ 4 * (i * (L : ℤ) - a * (L : ℤ)) := by
    rw [add_mul, one_mul] at hcloser
    omega
  have hright : (s : ℤ) ≤ 4 * (b * (L : ℤ) - (i + 1) * (L : ℤ)) := by
    rw [add_mul, one_mul]
    omega
  refine ⟨i, hlo, hcloser, ?_, ?_⟩
  · have h : (s : ℝ) ≤ 4 * ((i : ℝ) * L - (a : ℝ) * L) := by exact_mod_cast hleft
    change (s : ℝ) / 4 ≤ ((i : ℝ) - a) * L
    rw [sub_mul]
    linarith only [h]
  · have h : (s : ℝ) ≤ 4 * ((b : ℝ) * L - ((i : ℝ) + 1) * L) := by exact_mod_cast hright
    change (s : ℝ) / 4 ≤ ((b : ℝ) - ((i : ℝ) + 1)) * L
    rw [sub_mul]
    linarith only [h]

/-- Rounding the height of the line through a box site changes its offset by at most one half. -/
theorem old_round_cut_offset (t : ℝ) (L : ℕ) (i : ℤ) (z : Vertex 1) :
    |lineOffset t 0 (cutSite L i (round ((z.2 0 : ℝ) - t * (z.1 - i * L)))) -
      lineOffset t 0 z| ≤ 1 / 2 := by
  let y := (z.2 0 : ℝ) - t * (z.1 - i * L)
  have h : lineOffset t 0 (cutSite L i (round y)) - lineOffset t 0 z = (round y : ℝ) - y := by
    simp only [lineOffset, cutSite, vtx, sub_zero, Int.cast_mul, Int.cast_natCast, y]
    ring
  change |lineOffset t 0 (cutSite L i (round y)) - lineOffset t 0 z| ≤ _
  rw [h, abs_sub_comm]
  exact abs_sub_round _

end FPPCurvature
