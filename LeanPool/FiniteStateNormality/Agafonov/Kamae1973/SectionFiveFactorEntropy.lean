/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveFactorLanguage
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw

/-!
# Entropy bounds from factor complexity

A finite probability law supported on a finite language has entropy at most the
logarithm of the language cardinality.  Applied to empirical block laws, this is
the support-to-entropy estimate used in Kamae (1973), Example 2, p. 149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open scoped BigOperators

/-- A normalized finite array has a nonempty containing support.  This is the
nonempty-support boundary fact used in the entropy estimate for Kamae (1973),
Example 2, p. 149. -/
private theorem support_nonempty_of_sum_eq_one
    {D : Type*} [Fintype D]
    (p : D → ℝ) (s : Set D)
    (hp1 : ∑ d, p d = 1)
    (hsupport : ∀ d, p d ≠ 0 → d ∈ s) :
    s.Nonempty := by
  classical
  by_contra hs
  have hpzero : ∀ d : D, p d = 0 := by
    intro d
    by_contra hd
    exact hs ⟨d, hsupport d hd⟩
  have hsumzero : (∑ d, p d) = 0 := by
    simp [hpzero]
  exact one_ne_zero (hp1.symm.trans hsumzero)

/-- The strictly positive atoms of an array inject into every finite set that
contains its nonzero support, as used in Kamae (1973), Example 2, p. 149. -/
private theorem positiveSupport_card_le_ncard
    {D : Type*} [Fintype D]
    (p : D → ℝ) (s : Set D) (hs : s.Finite)
    (hsupport : ∀ d, p d ≠ 0 → d ∈ s) :
    (Finset.univ.filter fun d : D => 0 < p d).card ≤ s.ncard := by
  classical
  let t : Finset D := Finset.univ.filter fun d : D => 0 < p d
  have ht : (↑t : Set D) ⊆ s := by
    intro d hd
    have hd' : d ∈ t := hd
    have hpos : 0 < p d := (Finset.mem_filter.mp hd').2
    exact hsupport d (ne_of_gt hpos)
  have hcard := Set.ncard_le_ncard ht hs
  rwa [Set.ncard_coe_finset] at hcard

/-- Gibbs' inequality bounds the entropy of a nonnegative finite array by its
total-mass entropy plus total mass times the logarithm of a positive support
bound.  This is the finite entropy maximization step in Kamae (1973), Example 2,
p. 149. -/
private theorem finiteEntropy_sum_le_total_add_log_card
    {X : Type*} [Fintype X]
    (a : X → ℝ) (h0 : ∀ x, 0 ≤ a x)
    (K : ℕ) (hK : 0 < K)
    (hsupport :
      ((Finset.univ.filter fun x : X => 0 < a x).card ≤ K)) :
    (∑ x : X, Real.negMulLog (a x)) ≤
      Real.negMulLog (∑ x : X, a x) +
        (∑ x : X, a x) * Real.log (K : ℝ) := by
  classical
  let S : Finset X := Finset.univ.filter fun x : X => 0 < a x
  let q : ℝ := ∑ x : X, a x
  change (∑ x : X, Real.negMulLog (a x)) ≤
    Real.negMulLog q + q * Real.log (K : ℝ)
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact Finset.sum_nonneg fun x _ => h0 x
  by_cases hq_zero : q = 0
  · have hsum_zero : ∑ x : X, a x = 0 := by
      simpa [q] using hq_zero
    have hterm_zero :
        ∀ x ∈ (Finset.univ : Finset X), a x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun x (_ : x ∈ (Finset.univ : Finset X)) => h0 x)).mp hsum_zero
    have ha_zero : ∀ x : X, a x = 0 :=
      fun x => hterm_zero x (Finset.mem_univ x)
    simp [hq_zero, ha_zero]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq_zero)
    have hK_real : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    let v : ℝ := q / (K : ℝ)
    have hv_pos : 0 < v := div_pos hq_pos hK_real
    have hS_card : S.card ≤ K := by
      simpa [S] using hsupport
    have hzero_of_not_mem {x : X} (hx : x ∉ S) : a x = 0 := by
      have hnot_pos : ¬ 0 < a x := by
        intro hx_pos
        apply hx
        simp [S, hx_pos]
      exact le_antisymm (le_of_not_gt hnot_pos) (h0 x)
    have hsum_support : ∑ x ∈ S, a x = q := by
      dsimp [q]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      exact hzero_of_not_mem hx
    have hentropy_support :
        (∑ x : X, Real.negMulLog (a x)) =
          ∑ x ∈ S, Real.negMulLog (a x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      simp [hzero_of_not_mem hx]
    have hpoint (x : X) (_hx : x ∈ S) :
        Real.negMulLog (a x) ≤
          -a x * Real.log v - a x + v := by
      have hgap := Agafonov.gibbsGap_nonneg
        (h0 x) hv_pos.le (fun _ => hv_pos)
      unfold Real.negMulLog
      nlinarith [hgap]
    have hsum_bound :
        (∑ x ∈ S, Real.negMulLog (a x)) ≤
          -q * Real.log v - q + (S.card : ℝ) * v := by
      calc
        (∑ x ∈ S, Real.negMulLog (a x)) ≤
            ∑ x ∈ S, (-a x * Real.log v - a x + v) := by
          exact Finset.sum_le_sum fun x hx => hpoint x hx
        _ = -q * Real.log v - q + (S.card : ℝ) * v := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_support]
    have hcard_cast : (S.card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast hS_card
    have hcard_term : (S.card : ℝ) * v ≤ q := by
      calc
        (S.card : ℝ) * v ≤ (K : ℝ) * v :=
          mul_le_mul_of_nonneg_right hcard_cast hv_pos.le
        _ = q := by
          dsimp [v]
          field_simp [ne_of_gt hK_real]
    calc
      (∑ x : X, Real.negMulLog (a x)) =
          ∑ x ∈ S, Real.negMulLog (a x) := hentropy_support
      _ ≤ -q * Real.log v - q + (S.card : ℝ) * v := hsum_bound
      _ ≤ -q * Real.log v := by linarith
      _ = Real.negMulLog q + q * Real.log (K : ℝ) := by
        have hlog_v :
            Real.log v = Real.log q - Real.log (K : ℝ) := by
          dsimp [v]
          rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hK_real)]
        rw [hlog_v]
        unfold Real.negMulLog
        ring

/-- A finite probability law supported on `s` has entropy at most the logarithm
of the cardinality of `s`, the support bound used in Kamae (1973), Example 2,
p. 149. -/
theorem finiteLawEntropy_le_log_ncard_of_support
    {D : Type*} [Fintype D]
    (p : D → ℝ) (s : Set D) (hs : s.Finite)
    (hp0 : ∀ d, 0 ≤ p d) (hp1 : ∑ d, p d = 1)
    (hsupport : ∀ d, p d ≠ 0 → d ∈ s) :
    finiteLawEntropy p ≤ Real.log (s.ncard : ℝ) := by
  classical
  have hs_nonempty : s.Nonempty :=
    support_nonempty_of_sum_eq_one p s hp1 hsupport
  have hK : 0 < s.ncard := (Set.ncard_pos hs).2 hs_nonempty
  have hcard :
      (Finset.univ.filter fun d : D => 0 < p d).card ≤ s.ncard :=
    positiveSupport_card_le_ncard p s hs hsupport
  have hbound :=
    finiteEntropy_sum_le_total_add_log_card p hp0 s.ncard hK hcard
  simpa [finiteLawEntropy, hp1] using hbound

/-- Every nonzero empirical block mass is carried by an actual factor of the
sequence, the support identification used in Kamae (1973), Example 2, p. 149. -/
private theorem empiricalLaw_ne_zero_mem_factorLanguage
    (x : ℕ → Bool) (N n : ℕ) (w : Fin n → Bool)
    (hw : empiricalLaw x N n w ≠ 0) :
    w ∈ factorLanguage x n := by
  have hcount_ne : wordCount x (List.ofFn w) N ≠ 0 := by
    intro hzero
    apply hw
    simp [empiricalLaw, hzero]
  have hcount_pos : 0 < wordCount x (List.ofFn w) N :=
    Nat.pos_of_ne_zero hcount_ne
  unfold wordCount at hcount_pos
  obtain ⟨i, _hi, hmatch⟩ := List.countP_pos_iff.mp hcount_pos
  refine ⟨i, ?_⟩
  have hprefix :
      prefixList (fun j => x (i + j)) n = List.ofFn w := by
    simpa using hmatch
  exact List.ofFn_inj.mp (by
    simpa [prefixList] using hprefix.symm)

/-- The empirical length-`n` block entropy is bounded by the logarithm of the
factor complexity, as used in Kamae (1973), Example 2, p. 149. -/
theorem empiricalLaw_entropy_le_log_factorComplexity
    (x : ℕ → Bool) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    finiteLawEntropy (empiricalLaw x N n) ≤
      Real.log (factorComplexity x n : ℝ) := by
  have hbound :=
    finiteLawEntropy_le_log_ncard_of_support
      (empiricalLaw x N n)
      (factorLanguage x n)
      (factorLanguage_finite x n)
      (empiricalLaw_nonneg x N n)
      (empiricalLaw_sum_eq_one x hN n)
      (fun w hw => empiricalLaw_ne_zero_mem_factorLanguage x N n w hw)
  simpa [factorComplexity] using hbound

end Kamae1973
end Agafonov
