/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Geometry
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite transverse grid, its coverage and count, and a coloring by disjoint boxes. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- On each partition interval, retain the centers whose entire small band fits
in the large band. The second coordinate indexes the transverse grid. -/
noncomputable def compareGrid (m : ℕ) (T W L : ℝ) : Finset (ℕ × ℤ) := by
  classical
  exact ((Finset.range m) ×ˢ (Finset.Icc (-⌊2 * T / W⌋) ⌊2 * T / W⌋)).filter
    (fun i => |(i.2 : ℝ) * W| + L * W ≤ 2 * T)

theorem compare_mem_grid {m : ℕ} {T W L : ℝ} (hW : 0 < W) (hL : 0 ≤ L)
    (i : ℕ × ℤ) :
    i ∈ compareGrid m T W L ↔ i.1 < m ∧ |(i.2 : ℝ) * W| + L * W ≤ 2 * T := by
  classical
  simp only [compareGrid, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  have hh : |(i.2 : ℝ)| ≤ 2 * T / W := by
    apply (le_div_iff₀ hW).2
    rw [← abs_of_pos hW, ← abs_mul]
    exact (le_add_of_nonneg_right (mul_nonneg hL hW.le)).trans h.2
  obtain ⟨ha, hb⟩ := abs_le.mp hh
  exact ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith only [ha])),
    Int.le_floor.mpr hb⟩

theorem compare_grid_card_le {m : ℕ} {T W L : ℝ} (hW : 0 < W) (hWT : W ≤ T) :
    ((compareGrid m T W L).card : ℝ) ≤ 5 * m * (T / W) := by
  classical
  let k := ⌊2 * T / W⌋
  have hT := hW.trans_le hWT
  have hk : 0 ≤ k := Int.le_floor.mpr (by simpa using div_nonneg (by positivity : 0 ≤ 2 * T) hW.le)
  have hc : ((Finset.Icc (-k) k).card : ℝ) ≤ 5 * (T / W) := by
    rw [Int.card_Icc]
    have hpos : 0 ≤ k + 1 - -k := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
    push_cast
    have hk' : (k : ℝ) ≤ 2 * T / W := Int.floor_le _
    have hR : 1 ≤ T / W := (le_div_iff₀ hW).2 (by simpa using hWT)
    rw [mul_div_assoc] at hk'
    linarith only [hk', hR]
  calc
    _ ≤ (((Finset.range m) ×ˢ (Finset.Icc (-k) k)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ _ := by
      rw [Finset.card_product, Finset.card_range, Nat.cast_mul, mul_comm 5, mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)

theorem compare_grid_covers {m j : ℕ} {T W L z : ℝ} (hj : j < m)
    (hW : 0 < W) (hL : 0 ≤ L) (hTW : (L + 1) * W ≤ T) (hz : |z| ≤ T) :
    ∃ k : ℤ, (j, k) ∈ compareGrid m T W L ∧ |z - (k : ℝ) * W| ≤ W := by
  let k := ⌊z / W⌋
  have hlo : (k : ℝ) * W ≤ z := (le_div_iff₀ hW).1 (Int.floor_le _)
  have hhi : z < ((k : ℝ) + 1) * W := (div_lt_iff₀ hW).1 (Int.lt_floor_add_one _)
  have hdist : |z - (k : ℝ) * W| ≤ W := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith only [hhi]
  refine ⟨k, (compare_mem_grid hW hL _).2 ⟨hj, ?_⟩, hdist⟩
  have hbound : |(k : ℝ) * W| ≤ T + W := by
    have heq : (k : ℝ) * W = z - (z - (k : ℝ) * W) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add hz hdist)
  linarith only [hbound, hTW]

/-- Neighboring boxes in distinct partition intervals are already disjoint.
For one interval, separated grid colors make their transverse bands disjoint. -/
theorem compare_grid_boxes_disjoint {m : ℕ} {cut : ℕ → ℤ}
    (hcut : ∀ j < m, cut j < cut (j + 1))
    {W L t h : ℝ} (hW : 0 < W) {D : ℕ} (hD : 2 * L < D)
    {i j : ℕ × ℤ} (hi : i.1 < m) (hj : j.1 < m) (hij : i ≠ j)
    (hcolor : i.2 % (D : ℤ) = j.2 % (D : ℤ)) :
    Disjoint (bandBox t (h + (i.2 : ℝ) * W) (cut i.1) (cut (i.1 + 1) - cut i.1).toNat (L * W))
      (bandBox t (h + (j.2 : ℝ) * W) (cut j.1) (cut (j.1 + 1) - cut j.1).toNat (L * W)) := by
  have hmono : Monotone (fun k : Fin (m + 1) => cut k) :=
    (Fin.strictMono_iff_lt_succ.mpr fun k => hcut k k.isLt).monotone
  have hend (k : ℕ) (hk : k < m) :
      cut k + ((cut (k + 1) - cut k).toNat : ℤ) = cut (k + 1) := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hcut k hk).le)]
    omega
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · apply compare_bandBox_disjoint_of_columns
    rw [hend _ hi]
    exact hmono (show (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨j.1, by omega⟩ from hlt)
  · apply compare_bandBox_disjoint_of_centers
    have hne : i.2 ≠ j.2 := fun hh => hij (Prod.ext heq hh)
    have hmul : i.2 - j.2 = (D : ℤ) * (i.2 / (D : ℤ) - j.2 / (D : ℤ)) := by
      linarith only [Int.emod_add_mul_ediv i.2 (D : ℤ), Int.emod_add_mul_ediv j.2 (D : ℤ), hcolor]
    have hquot : i.2 / (D : ℤ) - j.2 / (D : ℤ) ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hmul
      exact hne (sub_eq_zero.mp hmul)
    have hsep : (D : ℝ) ≤ |(i.2 : ℝ) - j.2| := by
      rw [← Int.cast_sub, hmul, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (by
      positivity : 0 ≤ (D : ℝ))]
      have hq : (1 : ℝ) ≤ |((i.2 / (D : ℤ) - j.2 / (D : ℤ) : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast (show (1 : ℤ) ≤ |i.2 / (D : ℤ) - j.2 / (D : ℤ)| from
          (Int.add_one_le_iff.mpr (abs_pos.mpr hquot)))
      exact le_mul_of_one_le_right (by positivity) hq
    rw [show h + (j.2 : ℝ) * W - (h + (i.2 : ℝ) * W) =
      ((i.2 : ℝ) - j.2) * (-W) by ring, abs_mul, abs_neg, abs_of_pos hW, ← add_mul]
    exact mul_lt_mul_of_pos_right ((by linarith only [hD] : L + L < D).trans_le hsep) hW
  · symm
    apply compare_bandBox_disjoint_of_columns
    rw [hend _ hj]
    exact hmono (show (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨i.1, by omega⟩ from hgt)

end FPPCurvature
