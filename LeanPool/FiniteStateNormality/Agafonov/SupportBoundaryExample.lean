/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLRisk
public import LeanPool.FiniteStateNormality.Agafonov.NivenBoundary

/-! Exact support-boundary example for ADSD E01. The law is Dirac at zero,
while the stream has one initial unsupported letter. The empirical law below
is proved equal to the actual one-letter prefix-count distribution.
No asymptotic block-divergence definition is introduced in this module. -/

@[expose] public section

namespace Agafonov.SupportBoundaryExample
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- Binary reference law concentrated on zero. -/
def zeroLaw : LetterDistribution 2 where
  prob a := if a = 0 then 1 else 0
  nonneg a := by split <;> norm_num
  sum_eq_one := by norm_num [Fin.sum_univ_two]

theorem zero_wordMass (w : List (Fin 2)) : zeroLaw.wordMass w =
    if w = List.replicate w.length 0 then 1 else 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [LetterDistribution.wordMass_cons, ih]
    by_cases h : a = 0
    · subst a; simp [zeroLaw, List.replicate_succ]
    · simp [zeroLaw, h, List.replicate_succ]

theorem zero_blockCount (w : List (Fin 2)) (n : ℕ) :
    blockCount (fun _ => (0 : Fin 2)) w n =
      if w = List.replicate w.length 0 then n else 0 := by
  by_cases h : w = List.replicate w.length 0
  · rw [ite_eq_left h]
    simp only [blockCount, prefixList, List.ofFn_const, h.symm, beq_self_eq_true,
      List.countP_true, List.length_range]
  · have h' : List.replicate w.length (0 : Fin 2) ≠ w := Ne.symm h
    rw [ite_eq_right h]
    simp only [blockCount, prefixList, List.ofFn_const, beq_eq_false_iff_ne.mpr h',
      List.countP_false]
    rfl

theorem zero_normal : IsWeightedNormal zeroLaw (fun _ => 0) := by
  intro w
  simp only [zero_blockCount, zero_wordMass]
  split
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : n ≠ 0 := by omega
    simp [h]
  · simp

/-- Stream with a single initial one followed by zeros. -/
def oneThenZero (n : ℕ) : Fin 2 := if n = 0 then 1 else 0

theorem oneThenZero_normal : IsWeightedNormal zeroLaw oneThenZero := by
  apply (isWeightedNormal_shift_iff zeroLaw oneThenZero 1).mp
  simpa [oneThenZero] using zero_normal

/-- Empirical binary law of the prefix ending after the initial one and the given zeros. -/
def prefixLaw (n : ℕ) : LetterDistribution 2 where
  prob a := if a = 0 then (n : ℝ) / (n + 1) else 1 / (n + 1)
  nonneg a := by split <;> positivity
  sum_eq_one := by
    simp only [Fin.sum_univ_two]
    norm_num
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

theorem prefixLaw_kl_top (n : ℕ) : (prefixLaw n).klBits zeroLaw = ∞ := by
  apply LetterDistribution.klBits_of_zero _ _ (1 : Fin 2)
  · norm_num [prefixLaw]; positivity
  · norm_num [zeroLaw]


theorem oneThenZero_prefix (n : ℕ) :
    prefixList oneThenZero (n + 1) = 1 :: List.replicate n 0 := by
  simp [oneThenZero, prefixList]

theorem prefixLaw_eq_empirical (n : ℕ) (a : Fin 2) :
    (prefixLaw n).prob a =
      ((prefixList oneThenZero (n + 1)).count a : ℝ) / (n + 1) := by
  rw [oneThenZero_prefix]
  fin_cases a <;> simp [prefixLaw, List.count_replicate]

theorem E01_normal_with_infinite_empirical_KL :
    IsWeightedNormal zeroLaw oneThenZero ∧
      ∀ n : ℕ, (prefixLaw n).klBits zeroLaw = ∞ :=
  ⟨oneThenZero_normal, prefixLaw_kl_top⟩

/-- Positive-prefix empirical KL stays infinite, so it cannot tend to zero. -/
theorem prefixLaw_KL_not_tendsto_zero :
    ¬ Tendsto (fun n : ℕ => (prefixLaw n).klBits zeroLaw) atTop (𝓝 0) := by
  intro h
  have ht : Tendsto (fun n : ℕ => (prefixLaw n).klBits zeroLaw) atTop
      (𝓝 (∞ : ℝ≥0∞)) := by
    simpa only [prefixLaw_kl_top] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (∞ : ℝ≥0∞)) atTop (𝓝 ∞))
  have he := tendsto_nhds_unique ht h
  exact ENNReal.top_ne_zero he

end
end Agafonov.SupportBoundaryExample
