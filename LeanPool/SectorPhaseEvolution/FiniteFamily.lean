/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.PreparedStability.Dynamics
public import LeanPool.SectorPhaseEvolution.Stability
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Two-sector compatibility and the sharp finite-family band -/

namespace LeanPool.SectorPhaseEvolution

public section

/-- With two declared sectors, the state update is PreparedStability’s relaxation step. -/
theorem step_two_eq_relaxStep {p : SectorParams} (hn : p.sectors = 2) (s : SectorState) :
    ((step p s).x 0, (step p s).x 1) =
      PreparedStability.relaxStep p.coupling (s.x 0) (s.x 1) := by
  have hmean : mean p s = (s.x 0 + s.x 1) / 2 := by
    rw [mean, total, hn, sumTo_succ, sumTo_succ]
    simp [sumTo]
  rw [step_apply, step_apply, PreparedStability.relaxStep, hmean]
  congr 1 <;> ring

/-- With two declared sectors, iterating the update projects to the shared relaxation iterator. -/
theorem evolve_two_eq_relaxIter {p : SectorParams} (hn : p.sectors = 2)
    (s : SectorState) (t : Nat) :
    ((evolve p s t).x 0, (evolve p s t).x 1) =
      PreparedStability.relaxIter p.coupling t (s.x 0, s.x 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [evolve_succ, step_two_eq_relaxStep hn, PreparedStability.relaxIter_succ, ← ih]

private theorem sumTo_split (c d : Rat) (n : Nat) :
    sumTo (splitState c d).x (n + 2) = ((n + 2 : Nat) : Rat) * c := by
  induction n with
  | zero =>
      rw [sumTo_succ, sumTo_succ, splitState_zero, splitState_one]
      change (0 : Rat) + (c + d) + (c - d) = 2 * c
      ring
  | succ n ih =>
      have hstep : n + 1 + 2 = n + 2 + 1 := by omega
      simp only [hstep]
      rw [sumTo_succ, ih, splitState_other (by omega) (by omega)]
      push_cast
      ring

/-- Extra sectors at the centre preserve the mean of the split witness. -/
theorem mean_split_of_two_le {p : SectorParams} (hn : 2 ≤ p.sectors) (c d : Rat) :
    mean p (splitState c d) = c := by
  have htotal : total p (splitState c d) = (p.sectors : Rat) * c := by
    unfold total
    conv =>
      lhs
      rw [show p.sectors = (p.sectors - 2) + 2 by omega, sumTo_split]
    rw [show p.sectors - 2 + 2 = p.sectors by omega]
  rw [mean, htotal]
  exact (div_eq_iff (sectors_cast_ne_zero (by omega))).mpr (mul_comm ..)

private theorem sumTo_split_squares (c d : Rat) (n : Nat) :
    sumTo (fun i => ((splitState c d).x i - c) ^ 2) (n + 2) = 2 * d ^ 2 := by
  induction n with
  | zero =>
      rw [sumTo_succ, sumTo_succ, splitState_zero, splitState_one]
      change (0 : Rat) + (c + d - c) ^ 2 + (c - d - c) ^ 2 = 2 * d ^ 2
      ring
  | succ n ih =>
      have hstep : n + 1 + 2 = n + 2 + 1 := by omega
      simp only [hstep]
      rw [sumTo_succ, ih, splitState_other (by omega) (by omega)]
      ring

/-- The split witness has the same squared-deviation sum at every count at least two. -/
theorem variance_split_of_two_le {p : SectorParams} (hn : 2 ≤ p.sectors) (c d : Rat) :
    variance p (splitState c d) = 2 * (d * d) := by
  unfold variance deviation
  rw [mean_split_of_two_le hn c d, show p.sectors = p.sectors - 2 + 2 by omega]
  simpa only [pow_two] using sumTo_split_squares c d (p.sectors - 2)

/-- The sharp variance non-growth band for every sector count at least two,
even when testing only initial states whose mean is the critical density. -/
theorem critical_mean_variance_band_iff {p : SectorParams} (hn : 2 ≤ p.sectors) :
    (∀ s : SectorState, mean p s = p.critical → variance p (step p s) ≤ variance p s) ↔
      0 ≤ p.coupling ∧ p.coupling ≤ 2 := by
  have hpositive : 0 < p.sectors := by omega
  constructor
  · intro h
    have hsplit := h (splitState p.critical 1) (mean_split_of_two_le hn _ _)
    rw [variance_step hpositive, variance_split_of_two_le hn] at hsplit
    exact factor_sq_le_one_iff.mp (by grind)
  · intro h s _
    exact variance_step_le_of_band hpositive h s

/-- Zero and one declared sector have vanishing variance for every state. -/
theorem variance_eq_zero_of_count_le_one {p : SectorParams} (hn : p.sectors ≤ 1)
    (s : SectorState) : variance p s = 0 := by
  obtain h | h : p.sectors = 0 ∨ p.sectors = 1 := by omega
  · simp [variance, h, sumTo]
  · rw [variance_eq_zero_iff]
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0, mean, total, h, sumTo_succ]
    simp [sumTo]

/-- For arbitrary sector count, one-step variance non-growth holds for all
states exactly in the coupling band or in the degenerate counts zero and one. -/
theorem variance_band_all_counts {p : SectorParams} :
    (∀ s : SectorState, variance p (step p s) ≤ variance p s) ↔
      p.sectors ≤ 1 ∨ (0 ≤ p.coupling ∧ p.coupling ≤ 2) := by
  constructor
  · intro h
    by_cases hn : p.sectors ≤ 1
    · exact Or.inl hn
    · exact Or.inr ((critical_mean_variance_band_iff (by omega)).mp (fun s _ => h s))
  · rintro (hn | hband) s
    · rw [variance_eq_zero_of_count_le_one hn, variance_eq_zero_of_count_le_one hn]
    · by_cases hn : p.sectors ≤ 1
      · rw [variance_eq_zero_of_count_le_one hn, variance_eq_zero_of_count_le_one hn]
      · exact variance_step_le_of_band (by omega) hband s

end

end LeanPool.SectorPhaseEvolution
