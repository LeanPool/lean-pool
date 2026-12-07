/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Target
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Real Normality
-/

@[expose] public section

namespace Agafonov
open Filter Topology

/-- The integer discrepancy definition implies the normalized block-frequency limit. -/
theorem IsNormal.scaled_blockFrequency_tendsto {b : ℕ} {x : ℕ → Fin b}
    (hx : IsNormal x) (w : List (Fin b)) :
    Tendsto (fun n : ℕ => (b : ℝ) ^ w.length * (blockCount x w n : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hx w (e + 1) (by omega)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have heR : 0 < (e + 1 : ℝ) := by positivity
  obtain ⟨hu, hl⟩ := hN n hnN
  have huR : (e + 1 : ℝ) * ((b : ℝ) ^ w.length * (blockCount x w n : ℝ)) ≤
      (e + 1 : ℝ) * n + n := by exact_mod_cast hu
  have hlR : (e + 1 : ℝ) * n ≤
      (e + 1 : ℝ) * ((b : ℝ) ^ w.length * (blockCount x w n : ℝ)) + n := by
    exact_mod_cast hl
  have hbound : |(b : ℝ) ^ w.length * (blockCount x w n : ℝ) - n| * (e + 1) ≤ n := by
    rw [← abs_of_pos heR, ← abs_mul, abs_le]
    constructor <;> nlinarith
  have heq : (b : ℝ) ^ w.length * (blockCount x w n : ℝ) / (n : ℝ) - 1 =
      ((b : ℝ) ^ w.length * (blockCount x w n : ℝ) - n) / n := by
    rw [sub_div, div_self (ne_of_gt hnR)]
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hnR]
  apply lt_of_le_of_lt _ he
  apply (div_le_div_iff₀ hnR heR).mpr
  simpa using hbound

/-- Conversely, the real normalized limits recover every integer discrepancy bound. -/
theorem isNormal_of_scaled_blockFrequency_tendsto {b : ℕ} {x : ℕ → Fin b}
    (hx : ∀ w : List (Fin b),
      Tendsto (fun n : ℕ => (b : ℝ) ^ w.length * (blockCount x w n : ℝ) / (n : ℝ))
        atTop (𝓝 1)) : IsNormal x := by
  intro w e he
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hx w) (1 / (e : ℝ)) (one_div_pos.mpr heR)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hd := le_of_lt (hN n hnN)
  have heq : (b : ℝ) ^ w.length * (blockCount x w n : ℝ) / (n : ℝ) - 1 =
      ((b : ℝ) ^ w.length * (blockCount x w n : ℝ) - n) / n := by
    rw [sub_div, div_self (ne_of_gt hnR)]
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hnR] at hd
  have hbound : |(b : ℝ) ^ w.length * (blockCount x w n : ℝ) - n| * e ≤ n := by
    simpa using (div_le_div_iff₀ hnR heR).mp hd
  rw [← abs_of_pos heR, ← abs_mul, abs_le] at hbound
  constructor
  · have hu : (e : ℝ) * ((b : ℝ) ^ w.length * (blockCount x w n : ℝ)) ≤
        (e : ℝ) * n + n := by nlinarith [hbound.2]
    exact_mod_cast hu
  · have hl : (e : ℝ) * n ≤
        (e : ℝ) * ((b : ℝ) ^ w.length * (blockCount x w n : ℝ)) + n := by
      nlinarith [hbound.1]
    exact_mod_cast hl

theorem isNormal_iff_scaled_blockFrequency_tendsto {b : ℕ} {x : ℕ → Fin b} :
    IsNormal x ↔ ∀ w : List (Fin b),
      Tendsto (fun n : ℕ => (b : ℝ) ^ w.length * (blockCount x w n : ℝ) / (n : ℝ))
        atTop (𝓝 1) :=
  ⟨fun hx => hx.scaled_blockFrequency_tendsto, isNormal_of_scaled_blockFrequency_tendsto⟩

/-- The familiar Borel-normality limit for the frequency of each finite word. -/
theorem IsNormal.blockFrequency_tendsto {b : ℕ} (hb : 0 < b) {x : ℕ → Fin b}
    (hx : IsNormal x) (w : List (Fin b)) :
    Tendsto (fun n : ℕ => (blockCount x w n : ℝ) / (n : ℝ))
      atTop (𝓝 ((b : ℝ) ^ w.length)⁻¹) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hK : (b : ℝ) ^ w.length ≠ 0 := pow_ne_zero _ hbR
  have h := Filter.Tendsto.const_mul ((b : ℝ) ^ w.length)⁻¹
    (hx.scaled_blockFrequency_tendsto w)
  simpa [← mul_div_assoc, ← mul_assoc, hK] using h

theorem isNormal_iff_blockFrequency_tendsto {b : ℕ} (hb : 0 < b) {x : ℕ → Fin b} :
    IsNormal x ↔ ∀ w : List (Fin b),
      Tendsto (fun n : ℕ => (blockCount x w n : ℝ) / (n : ℝ))
        atTop (𝓝 ((b : ℝ) ^ w.length)⁻¹) := by
  refine ⟨fun hx => hx.blockFrequency_tendsto hb, fun hx => ?_⟩
  apply isNormal_of_scaled_blockFrequency_tendsto
  intro w
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hK : (b : ℝ) ^ w.length ≠ 0 := pow_ne_zero _ hbR
  have h := Filter.Tendsto.const_mul ((b : ℝ) ^ w.length) (hx w)
  simpa [← mul_div_assoc, hK] using h

end Agafonov
