/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCover.Dyadic
public import LeanPool.FPPFluctuations.Lattice.Defs
import Mathlib.Algebra.Order.Round

/-! Ideal binary-tree vertices, their rounded displacements, and terminal coverage. -/

public section

namespace FPPLattice

open CurvatureVariance

/-- All nodes at a depth have the same ideal abscissa. -/
@[expose] noncomputable def powTreeColumn (n : ℝ) (j : ℕ) : ℝ :=
  n - corDyadicScale n j

/-- Index `i` runs over the `2^j` binary choices made up to depth `j`. -/
@[expose] noncomputable def powTreeHeight (n k l u : ℝ) (j i : ℕ) : ℝ :=
  k + powTreeColumn n j * l + corDyadicScale n j * i * (u - l)

/-- A node of the ideal tree rounded coordinatewise. -/
@[expose] noncomputable def powTreeVertex (n : ℕ) (k : ℤ) (l u : ℝ) (j i : ℕ) : Vertex 1 :=
  vtx (round (powTreeColumn n j)) (round (powTreeHeight n k l u j i))

theorem powTree_vertex_zero (n : ℕ) (k : ℤ) (l u : ℝ) :
    powTreeVertex n k l u 0 0 = vtx 0 k := by
  simp [powTreeVertex, powTreeHeight, powTreeColumn, corDyadicScale]

theorem powTree_column_succ (n : ℝ) (j : ℕ) :
    powTreeColumn n (j + 1) - powTreeColumn n j = corDyadicScale n (j + 1) := by
  rw [powTreeColumn, powTreeColumn, corDyadicScale_succ]
  ring

theorem powTree_height_succ (n k l u : ℝ) (j i : ℕ) :
    powTreeHeight n k l u (j + 1) i - powTreeHeight n k l u j (i / 2) =
      corDyadicScale n (j + 1) * (if i % 2 = 0 then l else u) := by
  have hc : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) + ((i % 2 : ℕ) : ℝ) := by
    exact_mod_cast (show i = 2 * (i / 2) + i % 2 by omega)
  have hstep := powTree_column_succ n j
  have hs := corDyadicScale_succ n j
  unfold powTreeHeight
  by_cases h : i % 2 = 0
  · rw [ite_eq_left h]
    rw [h, Nat.cast_zero, add_zero] at hc
    rw [hc]
    linear_combination l * hstep + ((i / 2 : ℕ) : ℝ) * (u - l) * (2 * hs)
  · have h' : i % 2 = 1 := by omega
    rw [ite_eq_right h]
    rw [h', Nat.cast_one] at hc
    rw [hc]
    linear_combination l * hstep + ((i / 2 : ℕ) : ℝ) * (u - l) * (2 * hs)

/-- Rounding either endpoint changes a displacement coordinate by at most one. -/
theorem powTree_abs_round_sub_sub_le (x y : ℝ) :
    |((round x : ℤ) : ℝ) - (round y : ℤ) - (x - y)| ≤ 1 := by
  rw [show ((round x : ℤ) : ℝ) - (round y : ℤ) - (x - y) =
    ((round x : ℤ) : ℝ) - x + (y - (round y : ℤ)) by ring]
  exact (abs_add_le ..).trans (by
    linarith only [abs_sub_round y, abs_sub_comm x ((round x : ℤ) : ℝ) ▸ abs_sub_round x])

theorem powTree_rounded_step (n : ℕ) (k : ℤ) (l u : ℝ) (j i : ℕ) :
    let a := powTreeVertex n k l u j (i / 2)
    let b := powTreeVertex n k l u (j + 1) i
    let s := corDyadicScale n (j + 1)
    |(b.1 : ℝ) - a.1 - s| ≤ 1 ∧
      |(b.2 0 : ℝ) - a.2 0 - s * (if i % 2 = 0 then l else u)| ≤ 1 := by
  constructor
  · have h := powTree_abs_round_sub_sub_le (powTreeColumn n (j + 1)) (powTreeColumn n j)
    rwa [powTree_column_succ] at h
  · have h := powTree_abs_round_sub_sub_le
      (powTreeHeight n k l u (j + 1) i) (powTreeHeight n k l u j (i / 2))
    rwa [powTree_height_succ] at h

/-- Coordinatewise rounding keeps the slope bounded once the ideal step has length eight. -/
theorem powTree_rounded_slope_bound {s v X Y : ℝ} (hs : 8 ≤ s) (hv : |v| ≤ 13 / 8)
    (hX : |X - s| ≤ 1) (hY : |Y - s * v| ≤ 1) :
    2 ≤ X ∧ |Y| ≤ 2 * X ∧ |Y - X * v| ≤ 3 := by
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have hX' := (abs_le.mp hX).1
  have hnorm : |Y| ≤ 1 + s * (13 / 8) := by
    calc
      |Y| = |Y - s * v + s * v| := by ring_nf
      _ ≤ |Y - s * v| + |s * v| := abs_add_le ..
      _ ≤ 1 + s * (13 / 8) := by
        rw [abs_mul, abs_of_nonneg hs₀]
        exact add_le_add hY (mul_le_mul_of_nonneg_left hv hs₀)
  refine ⟨by linarith only [hs, hX'], hnorm.trans (by linarith only [hs, hX']), ?_⟩
  calc
    |Y - X * v| = |(Y - s * v) - (X - s) * v| := by ring_nf
    _ ≤ |Y - s * v| + |(X - s) * v| := abs_sub _ _
    _ ≤ 1 + 1 * (13 / 8) := by
      rw [abs_mul]
      exact add_le_add hY (mul_le_mul hX hv (abs_nonneg _) zero_le_one)
    _ ≤ 3 := by norm_num


theorem powTree_parent_lt {i j : ℕ} (hi : i < 2 ^ (j + 1)) : i / 2 < 2 ^ j := by
  rw [pow_succ] at hi
  omega

/-- At the last real column, the possible heights have mesh one remaining step
times the difference of the two slopes. Including the interval to the right of
the last node handles the upper endpoint of the target window. -/
theorem powTree_terminal_coverage {n k l u y : ℝ} (hn : 0 < n) (hlu : l < u)
    (hy₁ : k + n * l ≤ y) (hy₂ : y ≤ k + n * u) (J : ℕ) :
    ∃ i < 2 ^ J,
      ∃ v ∈ Set.Icc l u, y - powTreeHeight n k l u J i = corDyadicScale n J * v := by
  let m : ℕ := 2 ^ J
  let s := corDyadicScale n J
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : 0 < s := corDyadicScale_pos hn J
  have hsm : s * m = n := by
    dsimp [s, m, corDyadicScale]
    rw [Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity)]
  let d := s * (u - l)
  have hd : 0 < d := mul_pos hs (sub_pos.mpr hlu)
  let r := (y - (k + n * l)) / d
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hy₁) hd.le
  have hrm : r ≤ m := by
    apply (div_le_iff₀ hd).mpr
    calc
      y - (k + n * l) ≤ n * (u - l) := by linarith only [hy₂]
      _ = (m : ℝ) * d := by dsimp [d]; rw [← hsm]; ring
  let i := min ⌊r⌋₊ (m - 1)
  have him : i < m := (min_le_right ..).trans_lt (by omega)
  have hir : (i : ℝ) ≤ r :=
    (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hr₀)
  have hri : r ≤ (i : ℝ) + 1 := by
    unfold i
    rcases le_total ⌊r⌋₊ (m - 1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one r).le
    · rw [min_eq_right h, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
      exact hrm
  have hrlo : 0 ≤ r - i := sub_nonneg.mpr hir
  have hrhi : r - i ≤ 1 := by linarith only [hri]
  have hmul := div_mul_cancel₀ (y - (k + n * l)) hd.ne'
  refine ⟨i, him, l + (r - i) * (u - l), ⟨?_, ?_⟩, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg hrlo (sub_nonneg.mpr hlu.le))
  · have hh := mul_le_mul_of_nonneg_right hrhi (sub_nonneg.mpr hlu.le)
    linarith only [hh]
  · change r * (s * (u - l)) = y - (k + n * l) at hmul
    unfold powTreeHeight powTreeColumn
    change y - (k + (n - s) * l + s * (i : ℝ) * (u - l)) =
      s * (l + (r - i) * (u - l))
    linear_combination -hmul

/-- The tree stops just before the remaining length would drop below eight. -/
theorem powTree_exists_depth {n : ℕ} (hn : 8 ≤ n) :
    ∃ J : ℕ, 8 ≤ corDyadicScale n J ∧ corDyadicScale n J < 16 := by
  have hex : ∃ J : ℕ, n < 16 * 2 ^ J :=
    ⟨n, (Nat.lt_two_pow_self (n := n)).trans_le (Nat.le_mul_of_pos_left _ (by decide))⟩
  let J := Nat.find hex
  have hJ : n < 16 * 2 ^ J := Nat.find_spec hex
  have hlow : 8 * 2 ^ J ≤ n := by
    cases h : J with
    | zero => simpa only [pow_zero, mul_one] using hn
    | succ j =>
        have hj : j < Nat.find hex := by change j < J; omega
        have hmin : 16 * 2 ^ j ≤ n := le_of_not_gt (Nat.find_min hex hj)
        calc
          8 * 2 ^ (j + 1) = 16 * 2 ^ j := by rw [pow_succ]; ring
          _ ≤ n := hmin
  refine ⟨J, ?_, ?_⟩
  · rw [corDyadicScale, le_div_iff₀ (by positivity)]
    exact_mod_cast hlow
  · rw [corDyadicScale, div_lt_iff₀ (by positivity)]
    exact_mod_cast hJ

end FPPLattice
