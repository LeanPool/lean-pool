/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Geometric helpers for `wallSplitIndices`

The arithmetic of the assembly of the split of a regular piece (Part V, Section 8.3), in tracking
strips of width `ρ' = 2r + 1`.

* `index_bounds`: the wall index of the terminal cut exceeds that of the initial cut by at least `K
- 2H - 2ρ' > 0` and by
  at most `2K + 2ρ'`, so the number `q'` of unit wall steps satisfies `1 ≤ q' ≤ ⌈2K⌉ + 3`.
* `clock_wallCenter`, `center_bound`: the nominal level of the center of the row on a wall is within
`3` of the nominal level of
  a cut at distance at most `b_band / 2` from the row (the strip bounds control `ξ₁` and `ξ₂ -
  clock`, and `y = ξ₂ + s ξ₁`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.WallSplitIndicesAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

theorem s_pos_real (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt_real (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  simpa using h

/-- The second `(u, y)` coordinate of a scaled vertex is `ξ₂ + s ξ₁`. -/
theorem uyCoord_one (g : RoadGeometry f) (n : ℕ+) (w : ℤ × ℤ) :
    uyCoord g ((1 / (n : ℝ)) • toPlane w) 1 = abPos g n w 1 + (g.s : ℝ) * abPos g n w 0 := by
  simp [uyCoord, abPos]

/-- The first `(A,B)` coordinate changes by at most the `(A,B)` distance. -/
theorem abPos_sub_le_abDist (g : RoadGeometry f) (n : ℕ+) (z z' : ℤ × ℤ) :
    abPos g n z' 0 - abPos g n z 0 ≤ abDist g n z z' := by
  have h := norm_le_pi_norm (abPos g n z' - abPos g n z) 0
  rw [Real.norm_eq_abs] at h
  exact le_trans (le_abs_self _) (by simpa [abDist] using h)

/-- The clock at the center of the row `k` on the wall `W_j` is its nominal level `y_k - j s`. -/
theorem clock_wallCenter {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) :
    (copyWalk π (gridRoad g n 0 (true, j)) x).val.2 (wallCenter π 0 j k x) =
      rowHeight g k - (j : ℝ) * (g.s : ℝ) - 0 :=
  AhlbergHoffman.Strict.Roads.clock_cutParameter _ _

/-- The wall indices of the cuts of a piece with progress at least `K - 2H` and `(A,B)` displacement
at most `2K`:
`v' = v + q'` with `1 ≤ q' ≤ ⌈2K⌉ + 3`, when both cuts lie within `2r + 1` of their walls. -/
theorem index_bounds (g : RoadGeometry f) (K H : ℕ) (ϱ : ℝ) (hϱ : 0 < ϱ) (hH : 12 * ϱ < (H : ℝ))
    (hK : 20 * H < K) (v v' : ℤ) (A A' : ℝ)
    (hA : |A - (v : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + 1)
    (hA' : |A' - (v' : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + 1)
    (hprog : (K : ℝ) - 2 * (H : ℝ) ≤ A' - A) (hdist : A' - A ≤ 2 * (K : ℝ)) :
    ∃ q' : ℕ, v' = v + (q' : ℤ) ∧ 1 ≤ q' ∧ q' ≤ ⌈2 * (K : ℝ)⌉₊ + 3 := by
  have hs0 := s_pos_real g
  have hs1 := s_lt_real g
  have hH1 : (1 : ℝ) ≤ H := by
    have hH0 : (0 : ℝ) < H := by linarith
    have : 0 < H := by exact_mod_cast hH0
    exact_mod_cast this
  have hK1 : 20 * (H : ℝ) + 1 ≤ K := by exact_mod_cast hK
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA
  obtain ⟨hA1', hA2'⟩ := abs_le.1 hA'
  have hlow : (0 : ℝ) < (v' : ℝ) - v := by linarith
  have hhigh : (v' : ℝ) - v < 2 * (K : ℝ) + 3 := by linarith
  have hlow' : 0 < v' - v := by exact_mod_cast hlow
  have hhigh' : v' - v < 2 * (K : ℤ) + 3 := by exact_mod_cast hhigh
  have hceil : ⌈2 * (K : ℝ)⌉₊ = 2 * K := by
    have : (2 * (K : ℝ)) = ((2 * K : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
  refine ⟨(v' - v).toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hceil]
    omega

/-- The nominal level of the center of the row at a cut: with `|ξ₁ - v| ≤ ρ'`, `|ξ₂ - cu| ≤ ρ'`,
`|ξ₂ + s ξ₁ - y_k| ≤ b/2`,
`ρ' ≤ 11/10`, `b ≤ 1` and the clock `cc = y_k - v s` at the center, `|cc - cu| ≤ 3`. -/
theorem center_bound (s ρ' ξ₁ ξ₂ cu cc yk v b : ℝ) (hs0 : 0 < s) (hs1 : s < 1 / 4) (hρ : ρ' ≤ 11 /
10)
    (h1 : |ξ₁ - v| ≤ ρ') (h2 : |ξ₂ - cu| ≤ ρ') (hy : |ξ₂ + s * ξ₁ - yk| ≤ b / 2) (hb : b ≤ 1)
    (hc : cc = yk - v * s - 0) : |cc - cu| ≤ 3 := by
  have h3 : |s * (ξ₁ - v)| ≤ s * ρ' := by
    rw [abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left h1 hs0.le
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨hya, hyb⟩ := abs_le.1 hy
  have hρ0 : 0 ≤ ρ' := (abs_nonneg _).trans h1
  have hsρ : s * ρ' ≤ ρ' / 4 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

end AhlbergHoffman.Strict.Improvement.WallSplitIndicesAux
