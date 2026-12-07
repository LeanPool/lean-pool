/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineGambling
public import LeanPool.FiniteStateNormality.Agafonov.NivenNormalization

/-!
# Affine Phase Extraction
-/

@[expose] public section

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The count of an event among the first N starting parameters. -/
def affineEventCount (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.range N, if P t then 1 else 0

theorem frequency_eq_affineEventCount (P : ℕ → Prop) (N : ℕ) :
    frequency P N = (affineEventCount P N : ℝ) / N := by
  classical
  unfold frequency affineEventCount
  rw [Finset.sum_boole, Nat.cast_id]

/-- At a multiple of the period, each residue contributes exactly the
same number of starting parameters. -/
theorem affineEventCount_phases (P : ℕ → Prop) (R N : ℕ) :
    affineEventCount P (N * R) =
      ∑ s ∈ Finset.range R,
        affineEventCount (fun t => P (t * R + s)) N := by
  classical
  unfold affineEventCount
  rw [sum_range_mul_eq_blocks, Finset.sum_comm]

/-- If every parameter phase has the proposed frequency, the original
event has that frequency at arbitrary cutoffs. -/
theorem frequency_of_all_parameter_phases (P : ℕ → Prop)
    (R : ℕ) (hR : 0 < R) (p : ℝ)
    (H : ∀ s < R, Tendsto (frequency (fun t => P (t * R + s)))
      atTop (𝓝 p)) :
    Tendsto (frequency P) atTop (𝓝 p) := by
  classical
  have hsum : Tendsto (fun N : ℕ => ∑ s ∈ Finset.range R,
      frequency (fun t => P (t * R + s)) N) atTop (𝓝 ((R : ℝ) * p)) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (tendsto_finsetSum (Finset.range R)
        (fun s hs => H s (Finset.mem_range.mp hs)))
  have hmul : Tendsto (fun N : ℕ => (affineEventCount P (N * R) : ℝ) / N)
      atTop (𝓝 ((R : ℝ) * p)) := by
    apply hsum.congr
    intro N
    simp only [frequency_eq_affineEventCount, affineEventCount_phases,
      Nat.cast_sum, Finset.sum_div]
  have hgap (m n : ℕ) (hmn : m ≤ n) :
      affineEventCount P m ≤ affineEventCount P n ∧
      affineEventCount P n ≤ affineEventCount P m + (n - m) := by
    unfold affineEventCount
    apply indicator_sum_gap _ _ m n hmn
    intro t
    split_ifs <;> omega
  have hlim := frequency_tendsto_of_multiples (affineEventCount P)
    hR ((R : ℝ) * p) hgap hmul
  have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR)
  have E : (R : ℝ) * p / (R : ℝ) = p := by
    rw [mul_comm, mul_div_cancel_right₀ _ hRne]
  rw [E] at hlim
  apply hlim.congr
  intro n
  exact (frequency_eq_affineEventCount P n).symm

/-- Failure survives restriction to at least one phase of every
positive parameter period. No assertion about every phase is made. -/
theorem exists_failed_parameter_phase (P : ℕ → Prop)
    (R : ℕ) (hR : 0 < R) (p : ℝ)
    (H : ¬ Tendsto (frequency P) atTop (𝓝 p)) :
    ∃ s < R, ¬ Tendsto (frequency (fun t => P (t * R + s))) atTop (𝓝 p) := by
  classical
  by_cases E : ∃ s < R, ¬ Tendsto
      (frequency (fun t => P (t * R + s))) atTop (𝓝 p)
  · exact E
  · exfalso
    apply H
    apply frequency_of_all_parameter_phases P R hR p
    intro s hs
    by_cases ht : Tendsto (frequency (fun t => P (t * R + s))) atTop (𝓝 p)
    · exact ht
    · exact (E ⟨s, hs, ht⟩).elim

/-- Positive log gain per cycle is positive cofinal exponential gain
per physical step, even with an arbitrary finite initial segment. -/
theorem exponentialGain_of_affine_log_rate (D : ℕ → ℝ)
    (N P : ℕ) (hP : 0 < P) (g : ℝ) (hg : 0 < g)
    (H : ∀ M : ℕ, ∃ v ≥ M, 0 < D (N + v * P) ∧
      g * (v : ℝ) ≤ Real.log (D (N + v * P))) :
    ExponentialGain D := by
  have hden : (0 : ℝ) < ((N + P : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N + P by omega)
  let d : ℝ := g / ((N + P : ℕ) : ℝ)
  have hd : 0 < d := div_pos hg hden
  apply exponentialGain_of_log_subsequence D d hd
  intro M
  obtain ⟨v, hv, hpos, hlog⟩ := H (max M 1)
  have hvpos : 0 < v := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right M 1).trans hv)
  have hvM : M ≤ v := (le_max_left M 1).trans hv
  have hvP : v ≤ v * P := Nat.le_mul_of_pos_right v hP
  have htime : N + v * P ≤ (N + P) * v := by
    have hN := Nat.le_mul_of_pos_right N hvpos
    rw [Nat.add_mul, Nat.mul_comm P v]
    omega
  refine ⟨N + v * P, by omega, hpos, ?_⟩
  calc
    d * ((N + v * P : ℕ) : ℝ) ≤ d * (((N + P) * v : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast htime) hd.le
    _ = g * (v : ℝ) := by
      rw [Nat.cast_mul, ← mul_assoc]
      dsimp [d]
      rw [div_mul_cancel₀ _ hden.ne']
    _ ≤ Real.log (D (N + v * P)) := hlog

end
end Agafonov.Algthermo
