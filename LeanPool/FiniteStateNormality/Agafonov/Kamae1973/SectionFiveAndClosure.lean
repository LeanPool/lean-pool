/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFivePairEmpiricalLaw
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveEmpiricalMultiples
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompleteDeterminism
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith

/-!
# Closure of complete determinism under coordinatewise conjunction

The entropy of the coordinatewise conjunction is bounded by the sum of the
two component entropies. Passing to a common multiple of two good block
lengths proves Lemma 5.1 of Kamae (1973), pp. 147–148.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

private theorem finiteLawEntropy_le_card
    {D : Type*} [Fintype D]
    (p : D → ℝ) (h0 : ∀ d, 0 ≤ p d) :
    finiteLawEntropy p ≤ (Fintype.card D : ℝ) := by
  classical
  unfold finiteLawEntropy
  calc
    (∑ d : D, Real.negMulLog (p d)) ≤
        ∑ _d : D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      exact (Real.negMulLog_le_one_sub_self (h0 d)).trans
        (sub_le_self 1 (h0 d))
    _ = (Fintype.card D : ℝ) := by simp

private theorem empiricalEntropyRatio_nonneg
    (x : ℕ → Bool) {n : ℕ} (_hn : 1 ≤ n) (N : ℕ) :
    0 ≤
      finiteLawEntropy (empiricalLaw x N n) / (n : ℝ) := by
  have hentropy :
      0 ≤ finiteLawEntropy (empiricalLaw x N n) := by
    by_cases hN : N = 0
    · subst N
      have hzero : empiricalLaw x 0 n = fun _ => 0 := by
        funext w
        simp [empiricalLaw, wordCount]
      rw [hzero]
      simp [finiteLawEntropy]
    · exact finiteLawEntropy_nonneg
        (empiricalLaw x N n)
        (empiricalLaw_nonneg x N n)
        (empiricalLaw_sum_eq_one x (Nat.pos_of_ne_zero hN) n)
  exact div_nonneg hentropy (Nat.cast_nonneg _)

private theorem empiricalEntropyRatio_le_bound
    (x : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    finiteLawEntropy (empiricalLaw x N n) / (n : ℝ) ≤
      (Fintype.card (Fin n → Bool) : ℝ) / (n : ℝ) := by
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnReal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  apply (div_le_div_iff_of_pos_right hnReal).2
  exact finiteLawEntropy_le_card
    (empiricalLaw x N n) (empiricalLaw_nonneg x N n)

private theorem empiricalEntropyRatio_boundedAbove
    (x : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun N => finiteLawEntropy (empiricalLaw x N n) / (n : ℝ)) := by
  apply isBoundedUnder_of_eventually_le
  exact Eventually.of_forall (empiricalEntropyRatio_le_bound x hn)

private theorem empiricalEntropyRatio_boundedBelow
    (x : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    atTop.IsBoundedUnder (· ≥ ·)
      (fun N => finiteLawEntropy (empiricalLaw x N n) / (n : ℝ)) := by
  apply isBoundedUnder_of_eventually_ge
  exact Eventually.of_forall (empiricalEntropyRatio_nonneg x hn)

private theorem empiricalEntropyRatio_pointwiseAnd_eventually
    (α β : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    (fun N =>
      finiteLawEntropy (empiricalLaw (pointwiseAnd α β) N n) / (n : ℝ)) ≤ᶠ[atTop]
    (fun N =>
      finiteLawEntropy (empiricalLaw α N n) / (n : ℝ) +
        finiteLawEntropy (empiricalLaw β N n) / (n : ℝ)) := by
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnReal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  filter_upwards [eventually_atTop.2
    ⟨1, fun N hN => hN⟩] with N hN
  have hNpos : 0 < N := by omega
  have hEntropy :=
    finiteLawEntropy_empirical_pointwiseAnd_le α β hNpos n
  have hdiv :=
    (div_le_div_iff_of_pos_right hnReal).2 hEntropy
  simpa [add_div] using hdiv

/-- The limsup entropy per symbol of a coordinatewise conjunction is at most
the sum of the two component limsups. This is the finite-block entropy
inequality in Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem empiricalEntropyRatioLimsup_pointwiseAnd_le
    (α β : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    empiricalEntropyRatioLimsup (pointwiseAnd α β) n ≤
      empiricalEntropyRatioLimsup α n +
        empiricalEntropyRatioLimsup β n := by
  change
    Filter.limsup
        (fun N =>
          finiteLawEntropy (empiricalLaw (pointwiseAnd α β) N n) /
            (n : ℝ)) atTop ≤
      Filter.limsup
          (fun N =>
            finiteLawEntropy (empiricalLaw α N n) / (n : ℝ)) atTop +
        Filter.limsup
          (fun N =>
            finiteLawEntropy (empiricalLaw β N n) / (n : ℝ)) atTop
  have hpoint :=
    empiricalEntropyRatio_pointwiseAnd_eventually α β hn
  have hsumUpper :
      atTop.IsBoundedUnder (· ≤ ·)
        (fun N =>
          finiteLawEntropy (empiricalLaw α N n) / (n : ℝ) +
            finiteLawEntropy (empiricalLaw β N n) / (n : ℝ)) :=
    isBoundedUnder_le_add
      (empiricalEntropyRatio_boundedAbove α hn)
      (empiricalEntropyRatio_boundedAbove β hn)
  have hleft :=
    Filter.limsup_le_limsup hpoint
      (empiricalEntropyRatio_boundedBelow (pointwiseAnd α β) hn).isCobounded_flip
      hsumUpper
  have hright :=
    limsup_add_le
      (empiricalEntropyRatio_boundedBelow α hn)
      (empiricalEntropyRatio_boundedAbove α hn)
      (empiricalEntropyRatio_boundedBelow β hn).isCobounded_flip
      (empiricalEntropyRatio_boundedAbove β hn)
  exact hleft.trans hright

/-- The coordinatewise conjunction of two completely deterministic binary
sequences is completely deterministic. The proof combines the finite-block
entropy inequality with propagation to a common positive multiple of two
block lengths, as in Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem completelyDeterministic_pointwiseAnd
    (α β : ℕ → Bool)
    (hα : IsCompletelyDeterministic α)
    (hβ : IsCompletelyDeterministic β) :
    IsCompletelyDeterministic (pointwiseAnd α β) := by
  have hαcriterion :
      ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 1 ≤ n ∧ empiricalEntropyRatioLimsup α n < ε := by
    intro ε hε
    simpa only [empiricalEntropyRatioLimsup] using
      (completelyDeterministic_iff α).mp hα ε hε
  have hβcriterion :
      ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 1 ≤ n ∧ empiricalEntropyRatioLimsup β n < ε := by
    intro ε hε
    simpa only [empiricalEntropyRatioLimsup] using
      (completelyDeterministic_iff β).mp hβ ε hε
  apply (completelyDeterministic_iff (pointwiseAnd α β)).2
  intro ε hε
  obtain ⟨nα, hnα, hαsmall⟩ :=
    hαcriterion (ε / 2) (by linarith)
  obtain ⟨nβ, hnβ, hβsmall⟩ :=
    hβcriterion (ε / 2) (by linarith)
  let L : ℕ := nα * nβ
  have hL : 1 ≤ L := by
    simpa [L] using Nat.mul_le_mul hnα hnβ
  have hdivα : nα ∣ L := by
    refine ⟨nβ, ?_⟩
    simp [L]
  have hdivβ : nβ ∣ L := by
    refine ⟨nα, ?_⟩
    simp [L, Nat.mul_comm]
  have hαL :
      empiricalEntropyRatioLimsup α L ≤
        empiricalEntropyRatioLimsup α nα :=
    empiricalEntropyRatioLimsup_le_of_dvd α hnα hL hdivα
  have hβL :
      empiricalEntropyRatioLimsup β L ≤
        empiricalEntropyRatioLimsup β nβ :=
    empiricalEntropyRatioLimsup_le_of_dvd β hnβ hL hdivβ
  have hsmall :
      empiricalEntropyRatioLimsup (pointwiseAnd α β) L < ε := by
    calc
      empiricalEntropyRatioLimsup (pointwiseAnd α β) L ≤
          empiricalEntropyRatioLimsup α L +
            empiricalEntropyRatioLimsup β L :=
        empiricalEntropyRatioLimsup_pointwiseAnd_le α β hL
      _ ≤ empiricalEntropyRatioLimsup α nα +
            empiricalEntropyRatioLimsup β nβ :=
        add_le_add hαL hβL
      _ < ε := by linarith
  exact ⟨L, hL, by simpa only [empiricalEntropyRatioLimsup] using hsmall⟩

end

end Agafonov.Kamae1973
