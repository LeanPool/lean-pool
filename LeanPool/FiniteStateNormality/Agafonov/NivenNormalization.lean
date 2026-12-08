/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenBoundary
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Niven Normalization
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

theorem nat_div_frequency_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
  have h := ((tendsto_const_nhds (x :=
    (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hk)).div_const (k : ℝ)
  simp only [sub_zero] at h
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : ((n % k : ℕ) : ℝ) + k * ((n / k : ℕ) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n k
  field_simp
  nlinarith

/-- A count with increments between zero and one has the same density at arbitrary
cutoffs as the density inferred from its values at multiples of a fixed positive k. -/
theorem frequency_tendsto_of_multiples (f : ℕ → ℕ) {k : ℕ} (hk : 0 < k) (p : ℝ)
    (hgap : ∀ m n, m ≤ n → f m ≤ f n ∧ f n ≤ f m + (n - m))
    (hlim : Tendsto (fun n : ℕ => (f (n * k) : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (p / k)) := by
  have hquot := hlim.comp (Nat.tendsto_div_const_atTop (Nat.ne_of_gt hk))
  have hprod := hquot.mul (nat_div_frequency_tendsto hk)
  have hbase : Tendsto (fun n : ℕ => (f ((n / k) * k) : ℝ) / n)
      atTop (𝓝 (p / k)) := by
    have hprod' : Tendsto
        (fun n : ℕ => (f ((n / k) * k) : ℝ) / (n / k : ℕ) * ((n / k : ℕ) : ℝ) / n)
        atTop (𝓝 (p / k)) := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_assoc] using hprod
    apply hprod'.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have hq : n / k ≠ 0 := Nat.ne_of_gt (Nat.div_pos hn hk)
    have hqR : ((n / k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq
    simp [hqR]
  apply frequency_tendsto_of_bounded_difference _ _ (k : ℝ) (p / k) _ hbase
  intro n
  have hmul : (n / k) * k ≤ n := Nat.div_mul_le_self n k
  obtain ⟨hl, hu⟩ := hgap ((n / k) * k) n hmul
  have hrem : n - (n / k) * k ≤ k := by
    have h := Nat.mod_add_div n k
    rw [Nat.mul_comm k (n / k)] at h
    have h' := Nat.mod_lt n hk
    omega
  have hu' : f n ≤ f ((n / k) * k) + k := by omega
  have hlR : (f ((n / k) * k) : ℝ) ≤ f n := by exact_mod_cast hl
  have huR : (f n : ℝ) ≤ f ((n / k) * k) + k := by exact_mod_cast hu'
  rw [abs_of_nonneg (sub_nonneg.mpr hlR)]
  linarith

/-- A finite sum of zero-one-valued contributions grows at speed at most one. -/
theorem indicator_sum_gap (F : ℕ → ℕ) (hF : ∀ i, F i ≤ 1)
    (m n : ℕ) (hmn : m ≤ n) :
    (∑ i ∈ Finset.range m, F i) ≤ ∑ i ∈ Finset.range n, F i ∧
      (∑ i ∈ Finset.range n, F i) ≤ (∑ i ∈ Finset.range m, F i) + (n - m) := by
  have he : n = m + (n - m) := by omega
  have hsum : (∑ i ∈ Finset.range (n - m), F (m + i)) ≤ n - m := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (n - m), 1 := Finset.sum_le_sum (fun i _ => hF (m + i))
      _ = _ := by simp
  rw [he, Finset.sum_range_add]
  constructor <;> omega

theorem residueBlockCount_gap {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (s m n : ℕ)
    (hmn : m ≤ n) :
    residueBlockCount x w s m ≤ residueBlockCount x w s n ∧
      residueBlockCount x w s n ≤ residueBlockCount x w s m + (n - m) := by
  apply indicator_sum_gap _ _ m n hmn
  intro i
  simp only [blockIndicator]
  split_ifs <;> omega

/-- The normalization by sampled blocks and the normalization by input length
are exactly interchangeable, for every phase of every nonempty word. -/
theorem residue_frequency_iff_step_frequency {b : ℕ} (x : ℕ → Fin b)
    (w : List (Fin b)) {s : ℕ} (hs : s < w.length) (p : ℝ) :
    Tendsto (fun n : ℕ => (residueBlockCount x w s n : ℝ) / n)
      atTop (𝓝 (p / w.length)) ↔
    Tendsto (fun n : ℕ => (stepBlockCount x w w.length s n : ℝ) / n)
      atTop (𝓝 p) := by
  have hw : 0 < w.length := by omega
  have hkR : (w.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hw
  constructor
  · intro h
    have h' := (h.comp (tendsto_atTop_mono
      (fun n => Nat.le_mul_of_pos_right n hw) tendsto_id)).mul_const (w.length : ℝ)
    convert h' using 1
    · funext n
      simp only [Function.comp_apply, residueBlockCount_mul x w hs, Nat.cast_mul]
      field_simp
    · field_simp
  · intro h
    apply frequency_tendsto_of_multiples (residueBlockCount x w s) hw p
      (residueBlockCount_gap x w s)
    simpa only [residueBlockCount_mul x w hs] using h

/-- An exact statement of the all-phase, sampled-block form of Borel normality. -/
theorem isWeightedBorelNormal_iff_all_step_frequencies {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedBorelNormal α x ↔
      ∀ w : List (Fin b), 0 < w.length → ∀ s : ℕ, s < w.length →
        Tendsto (fun n : ℕ => (stepBlockCount x w w.length s n : ℝ) / n)
          atTop (𝓝 (α.wordMass w)) := by
  unfold IsWeightedBorelNormal
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  exact residue_frequency_iff_step_frequency x w hs (α.wordMass w)

end Agafonov
