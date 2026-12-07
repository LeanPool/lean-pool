/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Thresholds
public import LeanPool.FiniteStateNormality.Agafonov.UniformFrequency
public import LeanPool.FiniteStateNormality.Agafonov.NivenWindowCounting
public import LeanPool.FiniteStateNormality.Agafonov.NivenBoundary
public import LeanPool.FiniteStateNormality.Agafonov.WeightedProduct
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bounded domination and normality

Álvarez, Becher and Carton, Finite-state independence and normal sequences,
JCSS 103 (2019), Lemma 21. A uniform upper multiple of the Bernoulli
word probabilities suffices for sliding normality. The proof uses
finite product concentration and bounded errors at the ends of windows;
it does not assume that any of the empirical word laws have limits.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators

noncomputable section

private theorem sliding_domination {a : ℕ} (z : ℕ → Fin a)
    (D : ℝ) (hD : 0 < D)
    (h : ∀ w : List (Fin a), 0 < w.length → ∀ᶠ n in atTop,
      (containedBlockCount z w n : ℝ) ≤ D*(n : ℝ)*((a : ℝ)^w.length)⁻¹)
    (w : List (Fin a)) (hw : 0 < w.length) :
    ∀ᶠ n in atTop,
      (blockCount z w n : ℝ) ≤ (2*D)*(n : ℝ)*((a : ℝ)^w.length)⁻¹ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h w hw)
  apply eventually_atTop.mpr
  refine ⟨max N w.length,fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hlen : w.length ≤ n := (le_max_right _ _).trans hn
  have hc := hN (n+(w.length-1)) (by omega)
  have he : containedBlockCount z w (n+(w.length-1)) = blockCount z w n := by
    simp [containedBlockCount]
  rw [he] at hc
  have hk : ((w.length-1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show w.length-1 ≤ n by omega)
  have hnk : ((n+(w.length-1) : ℕ) : ℝ) ≤ 2*(n : ℝ) := by
    rw [Nat.cast_add]
    linarith
  calc
    _ ≤ D*((n+(w.length-1) : ℕ) : ℝ)*((a : ℝ)^w.length)⁻¹ := hc
    _ ≤ D*(2*(n : ℝ))*((a : ℝ)^w.length)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnk hD.le) (by positivity)
    _ = _ := by ring

/-- A nonnegative observable of words of one length inherits the same
uniform domination factor, simultaneously for the whole finite alphabet of
windows. This is the averaging step in the bounded-domination criterion
used in Lemma 21. -/
private theorem dominated_window_sum {a : ℕ} (ha : 0 < a)
    (z : ℕ → Fin a) (D : ℝ) (hD : 0 < D)
    (h : ∀ w : List (Fin a), 0 < w.length → ∀ᶠ n in atTop,
      (containedBlockCount z w n : ℝ) ≤ D*(n : ℝ)*((a : ℝ)^w.length)⁻¹)
    (t : ℕ) (ht : 0 < t) (F : List (Fin a) → ℝ)
    (hF : ∀ u, 0 ≤ F u) :
    ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range n, F (prefixList (fun j => z (i+j)) t)) ≤
        (2*D)*(n : ℝ)*(∑ v : Fin t → Fin a,
          (LetterDistribution.uniform a ha).wordMass (List.ofFn v) * F (List.ofFn v)) := by
  classical
  have hword (v : Fin t → Fin a) :
      ∀ᶠ n in atTop,
        (blockCount z (List.ofFn v) n : ℝ) ≤
          (2*D)*(n : ℝ)*((a : ℝ)^(List.ofFn v).length)⁻¹ :=
    sliding_domination z D hD h (List.ofFn v)
      (by simpa only [List.length_ofFn] using ht)
  choose N hN using fun v : Fin t → Fin a => eventually_atTop.mp (hword v)
  apply eventually_atTop.mpr
  refine ⟨∑ v, N v,fun n hn => ?_⟩
  rw [windowSum_eq_blockCounts]
  calc
    _ ≤ ∑ v : Fin t → Fin a,
        ((2*D)*(n : ℝ)*(LetterDistribution.uniform a ha).wordMass (List.ofFn v)) *
          F (List.ofFn v) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_right _ (hF _)
      have hNv : N v ≤ ∑ v, N v :=
        Finset.single_le_sum (f := N)
          (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ v)
      rw [LetterDistribution.uniform_wordMass]
      exact hN v n (hNv.trans hn)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

private def sampleLength (k m : ℕ) : ℕ :=
  m*k+(k-1)

private def phaseDeviation {a : ℕ} (w : List (Fin a))
    (m : ℕ) (p : ℝ) (v : List (Fin a)) : ℝ :=
  |(finiteResidueCount w v 0 : ℝ)-(m : ℝ)*p|

/-- Sliding a window with exactly m phase-zero observations, and then
summing over its starting position, is exactly the sum of m shifted
ordinary counts. The length includes the full right boundary. -/
private theorem phase_window_sum {a : ℕ} (z : ℕ → Fin a)
    (w : List (Fin a)) (hw : 0 < w.length) (m n : ℕ) :
    (∑ i ∈ Finset.range n,
      finiteResidueCount w (prefixList (fun j => z (i+j))
        (sampleLength w.length m)) 0) =
      ∑ j ∈ Finset.range m, blockCount (fun i => z (j*w.length+i)) w n := by
  have hlocal (i : ℕ) :
      finiteResidueCount w (prefixList (fun j => z (i+j))
        (sampleLength w.length m)) 0 =
        ∑ j ∈ Finset.range m, blockIndicator z w (i+j*w.length) := by
    have hlen : (prefixList (fun j => z (i+j))
        (sampleLength w.length m)).length = m*w.length+(w.length-1) :=
      prefix_length _ _
    rw [finiteResidueCount_eq_sum w _ m 0 hw hlen]
    simp only [Nat.zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j+1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hmul := Nat.mul_le_mul_right w.length hjm
    rw [Nat.add_mul,Nat.one_mul] at hmul
    have hjt : j*w.length+w.length ≤ sampleLength w.length m := by
      unfold sampleLength
      omega
    rw [finiteBlockIndicator_prefix _ w _ _ hjt]
    simp only [blockIndicator,Nat.add_assoc]
  calc
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        blockIndicator z w (i+j*w.length) :=
      Finset.sum_congr rfl (fun i _ => hlocal i)
    _ = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
        blockIndicator z w (i+j*w.length) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [blockCount_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : (fun r : ℕ => z ((i+j*w.length)+r)) =
          (fun r : ℕ => z (j*w.length+(i+r))) := by
        funext r
        exact congrArg z (by omega)
      simp only [blockIndicator,he]

/-- Averaging the shifted counts introduces at most one window length
per shifted count. Replacing each signed deviation by its absolute value
therefore bounds the excess of the original sliding count. -/
private theorem count_le_window_deviation {a : ℕ} (z : ℕ → Fin a)
    (w : List (Fin a)) (hw : 0 < w.length) (m n : ℕ) (p : ℝ) :
    (m : ℝ)*(blockCount z w n : ℝ) ≤
      (∑ i ∈ Finset.range n, phaseDeviation w m p
        (prefixList (fun j => z (i+j)) (sampleLength w.length m))) +
      (n : ℝ)*(m : ℝ)*p + (m : ℝ)*(sampleLength w.length m : ℝ) := by
  have hshift (j : ℕ) (hj : j ∈ Finset.range m) :
      (blockCount z w n : ℝ) ≤
        (blockCount (fun i => z (j*w.length+i)) w n : ℝ) +
          (sampleLength w.length m : ℝ) := by
    have hb := (abs_le.mp (blockCount_shift_bound z w (j*w.length) n)).1
    have hjt : j*w.length ≤ sampleLength w.length m := by
      have hmul := Nat.mul_le_mul_right w.length (Nat.le_of_lt (Finset.mem_range.mp hj))
      unfold sampleLength
      omega
    have hjtR : ((j*w.length : ℕ) : ℝ) ≤ (sampleLength w.length m : ℝ) := by
      exact_mod_cast hjt
    linarith only [hb,hjtR]
  have hs := Finset.sum_le_sum (fun j hj => hshift j hj)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at hs
  have heq := congrArg (fun v : ℕ => (v : ℝ)) (phase_window_sum z w hw m n)
  simp only [Nat.cast_sum] at heq
  rw [← heq] at hs
  have hupper (i : ℕ) :
      (finiteResidueCount w (prefixList (fun j => z (i+j))
        (sampleLength w.length m)) 0 : ℝ) ≤
        phaseDeviation w m p (prefixList (fun j => z (i+j))
          (sampleLength w.length m)) + (m : ℝ)*p := by
    unfold phaseDeviation
    have hh := le_abs_self ((finiteResidueCount w (prefixList (fun j => z (i+j))
      (sampleLength w.length m)) 0 : ℝ)-(m : ℝ)*p)
    linarith only [hh]
  have hsum := Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.range n) => hupper i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at hsum
  linarith only [hs,hsum]

/-- For any nonempty word the eventual upper frequency can be improved
from the given constant multiple to its exact uniform mass plus an
arbitrary positive tolerance. The finite product mean absolute deviation
of r squared independent phase-zero samples is at most r. -/
private theorem eventual_upper_frequency {a : ℕ} (ha : 0 < a)
    (z : ℕ → Fin a) (D : ℝ) (hD : 0 < D)
    (h : ∀ w : List (Fin a), 0 < w.length → ∀ᶠ n in atTop,
      (containedBlockCount z w n : ℝ) ≤ D*(n : ℝ)*((a : ℝ)^w.length)⁻¹)
    (w : List (Fin a)) (hw : 0 < w.length) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (blockCount z w n : ℝ)/n < ((a : ℝ)^w.length)⁻¹+ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (4*D/ε)
  have hrR : 0 < (r : ℝ) := lt_trans (by positivity) hr
  have hrN : 0 < r := by exact_mod_cast hrR
  have hsmall : 4*D < (r : ℝ)*ε := (div_lt_iff₀ hε).mp hr
  let m := r^2
  let t := sampleLength w.length m
  let α := LetterDistribution.uniform a ha
  let p : ℝ := α.wordMass w
  let F : List (Fin a) → ℝ := phaseDeviation w m p
  have hm : 0 < m := pow_pos hrN _
  have ht : 0 < t := by
    change 0 < m*w.length+(w.length-1)
    positivity
  have hmean :
      (∑ v : Fin t → Fin a, α.wordMass (List.ofFn v) * F (List.ofFn v)) ≤
        (r : ℝ) := by
    change (∑ v : Fin (r^2*w.length+(w.length-1)) → Fin a,
      α.wordMass (List.ofFn v) *
        |(finiteResidueCount w (List.ofFn v) 0 : ℝ) -
          ((r^2 : ℕ) : ℝ)*α.wordMass w|) ≤ (r : ℝ)
    have hd := α.phase_abs_deviation_le w (r^2) 0 hw
    simpa only [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg r)] using hd
  have hwindow :
      ∀ᶠ n in atTop,
        (∑ i ∈ Finset.range n, F (prefixList (fun j => z (i+j)) t)) ≤
          (2*D)*(n : ℝ)*(∑ v : Fin t → Fin a,
            α.wordMass (List.ofFn v)*F (List.ofFn v)) :=
    dominated_window_sum ha z D hD h t ht F (fun _ => abs_nonneg _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hwindow
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(t : ℝ)/ε)
  refine ⟨max N (max K 1),fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnK : K ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnOne : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hKnR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
  have htn : 2*(t : ℝ) < (n : ℝ)*ε :=
    (div_lt_iff₀ hε).mp (hK.trans_le hKnR)
  have hcoef : 0 ≤ (2*D)*(n : ℝ) := by positivity
  have hsum := (hN n hnN).trans (mul_le_mul_of_nonneg_left hmean hcoef)
  have hcount := count_le_window_deviation z w hw m n p
  change (m : ℝ)*(blockCount z w n : ℝ) ≤
    (∑ i ∈ Finset.range n, F (prefixList (fun j => z (i+j)) t)) +
      (n : ℝ)*(m : ℝ)*p+(m : ℝ)*(t : ℝ) at hcount
  have hmR : (m : ℝ) = (r : ℝ)^2 := by
    change ((r^2 : ℕ) : ℝ) = (r : ℝ)^2
    rw [Nat.cast_pow]
  rw [hmR] at hcount
  have hsmall' := mul_lt_mul_of_pos_right hsmall (mul_pos hrR hnR)
  have htn' := mul_lt_mul_of_pos_right htn (sq_pos_of_pos hrR)
  have hfreq : (blockCount z w n : ℝ) < (p+ε)*(n : ℝ) := by
    by_contra hc
    have hbad := mul_le_mul_of_nonneg_left (le_of_not_gt hc) (sq_nonneg (r : ℝ))
    nlinarith only [hbad,hcount,hsum,hsmall',htn']
  have hp : p = ((a : ℝ)^w.length)⁻¹ := LetterDistribution.uniform_wordMass a ha w
  rw [← hp]
  exact (div_lt_iff₀ hnR).mpr hfreq

/-- Álvarez, Becher and Carton, Lemma 21: a common upper multiple of the
uniform cylinder probabilities forces normality. Finite families of
equal-length words have exact total frequency one, so upper convergence
to each uniform probability also gives lower convergence. -/
theorem BoundedNormalityStatement_holds : BoundedNormalityStatement := by
  intro a ha z D hD h
  have haP : 0 < a := by omega
  apply (isNormal_iff_all_word_frequencies haP z).mpr
  intro k
  by_cases hk : 0 < k
  · unfold WordFrequencyUniform
    apply finite_frequency_tendsto_of_upper
      (fun (n : ℕ) (v : Fin k → Fin a) => (blockCount z (List.ofFn v) n : ℝ)/n)
      (((a : ℝ)^k)⁻¹)
    · exact sum_wordFrequency haP z k
    · intro v ε hε
      have hw : 0 < (List.ofFn v).length := by
        simpa only [List.length_ofFn] using hk
      simpa only [List.length_ofFn] using
        eventual_upper_frequency haP z D hD h (List.ofFn v) hw ε hε
  · have he : k = 0 := by omega
    subst k
    exact wordFrequencyUniform_zero z

/-- Álvarez, Becher and Carton, Lemma 21: the good-horizon hypothesis
implies normal emissions, normal marginals and finite-state independence,
using the equivalence in Theorem 1 as the sole explicit premise. -/
theorem goodHorizonNormalStatement_holds (hc : theoremOneStatement) :
    goodHorizonNormalStatement :=
  goodHorizonNormal_of_lemmas BoundedNormalityStatement_holds hc

end

end Agafonov.Becher.A3
