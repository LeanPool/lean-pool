/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenNormalization

/-!
# Niven Phases
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

@[simp] theorem blockIndicator_le_one {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (i : ℕ) :
    blockIndicator x w i ≤ 1 := by unfold blockIndicator; split_ifs <;> omega

theorem stepBlockCount_le {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (d s n : ℕ) :
    stepBlockCount x w d s n ≤ n := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum (fun i _ => blockIndicator_le_one x w _)
    _ = _ := by simp

/-- Splitting sampled positions records the exact phase change. -/
theorem stepBlockCount_add {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (d s n m : ℕ) :
    stepBlockCount x w d s (n + m) =
      stepBlockCount x w d s n + stepBlockCount x w d (s + n * d) m := by
  simp only [stepBlockCount, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  simp [Nat.add_mul, Nat.add_assoc]

/-- Adding whole blocks to a phase only discards finitely many sampled positions. -/
theorem stepBlockCount_phase_bound {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (d s q n : ℕ) :
    |(stepBlockCount x w d (s + q * d) n : ℝ) - stepBlockCount x w d s n| ≤ (q : ℝ) := by
  have he := stepBlockCount_add x w d s q n
  have he' := stepBlockCount_add x w d s n q
  have hq := stepBlockCount_le x w d s q
  have hq' := stepBlockCount_le x w d (s + n * d) q
  have hn : stepBlockCount x w d s (q + n) = stepBlockCount x w d s (n + q) :=
    by rw [Nat.add_comm q n]
  have h₁ : stepBlockCount x w d (s + q * d) n ≤ stepBlockCount x w d s n + q := by omega
  have h₂ : stepBlockCount x w d s n ≤ stepBlockCount x w d (s + q * d) n + q := by omega
  have h₁R : (stepBlockCount x w d (s + q * d) n : ℝ) ≤ stepBlockCount x w d s n + q :=
    by exact_mod_cast h₁
  have h₂R : (stepBlockCount x w d s n : ℝ) ≤ stepBlockCount x w d (s + q * d) n + q :=
    by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

/-- Reduced and unreduced phases have identical sampled-block frequency limits. -/
theorem step_frequency_phase_mod_iff {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (d s : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ => (stepBlockCount x w d s n : ℝ) / n) atTop (𝓝 p) ↔
      Tendsto (fun n : ℕ => (stepBlockCount x w d (s % d) n : ℝ) / n) atTop (𝓝 p) := by
  have he : s % d + (s / d) * d = s := by simpa [Nat.mul_comm] using Nat.mod_add_div s d
  apply frequency_tendsto_iff_bounded_difference _ _ (s / d : ℕ) p
  intro n
  simpa only [he] using stepBlockCount_phase_bound x w d (s % d) (s / d) n

/-- The finite-residue statement is equivalent to the original unrestricted-offset statement. -/
theorem isWeightedBorelNormal_iff_all_phases {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedBorelNormal α x ↔
      ∀ w : List (Fin b), 0 < w.length → ∀ s : ℕ,
        Tendsto (fun n : ℕ => (stepBlockCount x w w.length s n : ℝ) / n)
          atTop (𝓝 (α.wordMass w)) := by
  rw [isWeightedBorelNormal_iff_all_step_frequencies]
  constructor
  · intro h w hw s
    exact (step_frequency_phase_mod_iff x w w.length s (α.wordMass w)).mpr
      (h w hw (s % w.length) (Nat.mod_lt s hw))
  · intro h w hw s hs
    exact h w hw s

/-- Shifting the stream and starting at phase zero is exactly starting at that phase. -/
theorem stepBlockCount_shift {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (d s n : ℕ) :
    stepBlockCount (fun i => x (s + i)) w d 0 n = stepBlockCount x w d s n := by
  simp only [stepBlockCount, blockIndicator, Nat.zero_add, Nat.add_assoc]

/-- Borel's wording “every shifted stream is blocking normal” is exactly the
all-residue formulation, with all offsets and denominator changes accounted for. -/
theorem isWeightedBorelNormal_iff_all_shifts_blocking {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedBorelNormal α x ↔ ∀ s : ℕ,
      IsWeightedBlockingNormal α (fun i => x (s + i)) := by
  rw [isWeightedBorelNormal_iff_all_phases]
  constructor
  · intro h s w hw
    simpa only [stepBlockCount_shift] using h w hw s
  · intro h w hw s
    simpa only [stepBlockCount_shift] using h s w hw

end Agafonov
