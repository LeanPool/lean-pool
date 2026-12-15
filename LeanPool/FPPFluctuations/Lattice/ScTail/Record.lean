/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Interval

/-!
# Regular records of the tail parameter

Start with a running maximum and maximize the normalized parameter on the tail
starting there. Decay reduces the second maximization to a finite interval
(`scales.tex`, lines 203–212).
-/

public section

namespace FPPLattice

open Filter Set
open scoped Topology

theorem sc_exists_record (a : ℕ → ℝ) {α : ℝ} (hα : 0 < α) (hpos : ∀ s : ℕ, 1 ≤ s → 0 < a s)
    (hdecay : Tendsto (fun s : ℕ => a s / (s : ℝ) ^ α) atTop (𝓝 0))
    (hunb : ∀ K : ℝ, ∃ s : ℕ, 1 ≤ s ∧ K ≤ a s) :
    ∀ K : ℝ, ∃ n : ℕ, 1 ≤ n ∧ K ≤ a n ∧
      ∀ s : ℕ, 1 ≤ s → a s ≤ a n * max 1 (((s : ℝ) / n) ^ α) := by
  intro K
  obtain ⟨j, hj, hjK⟩ := hunb K
  obtain ⟨L, hL, hLmax⟩ := Finset.exists_max_image (Finset.Icc 1 j) a
    ⟨j, Finset.mem_Icc.mpr ⟨hj, le_rfl⟩⟩
  obtain ⟨hL1, hLj⟩ := Finset.mem_Icc.mp hL
  have hjL : a j ≤ a L := hLmax j (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)
  let r (s : ℕ) := a s / (s : ℝ) ^ α
  have hpow (s : ℕ) (hs : 1 ≤ s) : 0 < (s : ℝ) ^ α :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hrL : 0 < r L := div_pos (hpos L hL1) (hpow L hL1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds hrL))
  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image (Finset.Icc L (max L N)) r
    ⟨L, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  have hLn : L ≤ n := (Finset.mem_Icc.mp hn).1
  have hn1 := hL1.trans hLn
  have hrLn : r L ≤ r n := hnmax L (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  have hrn (s : ℕ) (hLs : L ≤ s) : r s ≤ r n := by
    by_cases h : s ≤ max L N
    · exact hnmax s (Finset.mem_Icc.mpr ⟨hLs, h⟩)
    · exact (hN s ((le_max_right L N).trans (le_of_not_ge h))).le.trans hrLn
  have hrbound (s : ℕ) (hs : 1 ≤ s) (h : r s ≤ r n) :
      a s ≤ a n * (((s : ℝ) / n) ^ α) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_div_assoc]
    exact ((div_le_iff₀ (hpow s hs)).mp h).trans_eq (by dsimp [r]; rw [div_mul_eq_mul_div])
  have haLn : a L ≤ a n := by
    refine (hrbound L hL1 hrLn).trans ?_
    have hquot : (L : ℝ) / n ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hLn)
    have hp : ((L : ℝ) / n) ^ α ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) hquot hα.le
    exact mul_le_of_le_one_right (hpos n hn1).le hp
  refine ⟨n, hn1, hjK.trans (hjL.trans haLn), fun s hs => ?_⟩
  by_cases hLs : L ≤ s
  · exact (hrbound s hs (hrn s hLs)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (hpos n hn1).le)
  · have hsL : s ≤ L := le_of_not_ge hLs
    exact (hLmax s (Finset.mem_Icc.mpr ⟨hs, hsL.trans hLj⟩)).trans
      (haLn.trans (le_mul_of_one_le_right (hpos n hn1).le (le_max_left _ _)))

end FPPLattice
