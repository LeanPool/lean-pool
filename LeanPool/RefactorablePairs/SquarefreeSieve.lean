/-
Copyright (c) 2026 The Colton Refactorable Pairs Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Squarefree Sieve for Three Linear Forms

This module establishes the elementary union-bound sieve guaranteeing simultaneous squarefreeness
of three linear forms $L_j(t) = a_j + b_j t$ ($j \in \{0, 1, 2\}$) on an interval
$t \in \{1, \dots, T\}$:

1. `sum_inv_sq_primes_lt_one_eighth`: $\sum_{5 \le q < Q,\, q \text{ prime}} 1/q^2 < 1/8$, proved
   by telescoping odd squares $\ge 11^2$ against $1/((2m+9)(2m+11))$.
2. `card_filter_dvd_linear_le`: For $\gcd(b, m) = 1$, at most $\lfloor T/m \rfloor + 1$ integers
   $t \in \{1, \dots, T\}$ satisfy $m \mid a + b t$.
3. `exists_simultaneous_squarefree`: If $24 Q \le T$ ($T \ge 1$) and for each $j \in \{0, 1, 2\}$
   the values $a_j + b_j t$ are $< Q^2$, coprime to $6$, and have slopes $b_j$ coprime to every
   prime $q \ge 5$, then some $t \in \{1, \dots, T\}$ makes all three values simultaneously
   squarefree.
-/

@[expose] public section

namespace RefactorablePairs

/-- Telescoping upper bound for reciprocal odd squares starting at $11^2$:
$$\sum_{m=0}^{M-1} \frac{1}{(2m+11)^2} \le \frac{1}{18} - \frac{1}{2(2M+9)}.$$ -/
lemma sum_range_odd_inv_sq_le (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℚ) / ((2 * m + 11 : ℕ) : ℚ) ^ 2 ≤
      (1 : ℚ) / 18 - (1 : ℚ) / (2 * (2 * (M : ℚ) + 9)) := by
  induction M with
  | zero =>
    simp
    norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hx : (0 : ℚ) < 2 * (M : ℚ) + 9 := by positivity
    have hx2 : (0 : ℚ) < 2 * (M : ℚ) + 11 := by positivity
    have hstep :
        (1 : ℚ) / (2 * (2 * (M : ℚ) + 9)) - (1 : ℚ) / (2 * (2 * ((M + 1 : ℕ) : ℚ) + 9)) -
          (1 : ℚ) / ((2 * M + 11 : ℕ) : ℚ) ^ 2 =
          2 / ((2 * (M : ℚ) + 9) * (2 * (M : ℚ) + 11) ^ 2) := by
      push_cast
      field_simp
      ring
    have hnonneg : (0 : ℚ) ≤ 2 / ((2 * (M : ℚ) + 9) * (2 * (M : ℚ) + 11) ^ 2) := by positivity
    linarith

/-- Elementary prime reciprocal-square bound: for every $Q \in \mathbb{N}$,
$$\sum_{\substack{5 \le q < Q \\ q \text{ prime}}} \frac{1}{q^2} < \frac{1}{8}.$$ -/
theorem sum_inv_sq_primes_lt_one_eighth (Q : ℕ) :
    ∑ q ∈ (Finset.Ico 5 Q).filter Nat.Prime, (1 : ℚ) / (q : ℚ) ^ 2 < 1 / 8 := by
  let P : Finset ℕ := (Finset.Ico 5 Q).filter Nat.Prime
  let oddTail : Finset ℕ := (Finset.range Q).image (fun m => 2 * m + 11)
  have hsub : P ⊆ ({5, 7} : Finset ℕ) ∪ oddTail := by
    intro q hq
    simp only [P, Finset.mem_filter, Finset.mem_Ico] at hq
    rcases hq with ⟨⟨hq5, hqQ⟩, hprime⟩
    rw [Finset.mem_union]
    by_cases h5 : q = 5
    · left; simp [h5]
    · by_cases h7 : q = 7
      · left; simp [h7]
      · right
        have h11 : 11 ≤ q := by
          have hne6 : q ≠ 6 := by intro h; subst h; exact absurd hprime (by decide)
          have hne8 : q ≠ 8 := by intro h; subst h; exact absurd hprime (by decide)
          have hne9 : q ≠ 9 := by intro h; subst h; exact absurd hprime (by decide)
          have hne10 : q ≠ 10 := by intro h; subst h; exact absurd hprime (by decide)
          omega
        have hodd : q % 2 = 1 := by
          rcases hprime.eq_two_or_odd with h2 | hodd
          · omega
          · exact hodd
        rw [Finset.mem_image]
        refine ⟨(q - 11) / 2, Finset.mem_range.mpr (by omega), ?_⟩
        omega
  have hdisj : Disjoint ({5, 7} : Finset ℕ) oddTail := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    simp only [oddTail, Finset.mem_image, Finset.mem_range] at hx2
    rcases hx2 with ⟨m, _, rfl⟩
    omega
  have hle1 :
      ∑ q ∈ P, (1 : ℚ) / (q : ℚ) ^ 2 ≤
        ∑ q ∈ ({5, 7} : Finset ℕ) ∪ oddTail, (1 : ℚ) / (q : ℚ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro q _ _
    positivity
  have h57 : ∑ q ∈ ({5, 7} : Finset ℕ), (1 : ℚ) / (q : ℚ) ^ 2 = 1 / 25 + 1 / 49 := by
    rw [Finset.sum_pair (by decide : (5 : ℕ) ≠ 7)]
    norm_num
  have htail :
      ∑ q ∈ oddTail, (1 : ℚ) / (q : ℚ) ^ 2 =
        ∑ m ∈ Finset.range Q, (1 : ℚ) / ((2 * m + 11 : ℕ) : ℚ) ^ 2 := by
    refine Finset.sum_image ?_
    intro a _ b _ hab
    dsimp only at hab
    omega
  have htail_le := sum_range_odd_inv_sq_le Q
  have hpos : (0 : ℚ) < (1 : ℚ) / (2 * (2 * (Q : ℚ) + 9)) := by positivity
  rw [Finset.sum_union hdisj, h57, htail] at hle1
  linarith

/-- Linear congruence counting bound: if $\gcd(b, m) = 1$, then at most $\lfloor T/m \rfloor + 1$
integers $t \in \{1, \dots, T\}$ satisfy $m \mid a + b t$. -/
theorem card_filter_dvd_linear_le (a b m T : ℕ) (hb : b.Coprime m) :
    ((Finset.Icc 1 T).filter (fun t => m ∣ a + b * t)).card ≤ T / m + 1 := by
  let S : Finset ℕ := (Finset.Icc 1 T).filter (fun t => m ∣ a + b * t)
  have hmod_eq : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ % m = t₂ % m := by
    have hle_case : ∀ x y : ℕ, x ≤ y → m ∣ a + b * x → m ∣ a + b * y → x % m = y % m := by
      intro x y hxy hx hy
      have hsub : m ∣ (a + b * y) - (a + b * x) := Nat.dvd_sub hy hx
      have heq : (a + b * y) - (a + b * x) = b * (y - x) := by
        have hle : a + b * x ≤ a + b * y := Nat.add_le_add_left (Nat.mul_le_mul_left b hxy) a
        rw [Nat.mul_sub]
        omega
      rw [heq] at hsub
      have hdvd : m ∣ y - x := hb.symm.dvd_of_dvd_mul_left hsub
      rcases hdvd with ⟨k, hk⟩
      have hy_eq : y = x + m * k := by omega
      rw [hy_eq, Nat.add_mul_mod_self_left]
    intro t₁ ht₁ t₂ ht₂
    simp only [S, Finset.mem_filter] at ht₁ ht₂
    rcases le_total t₁ t₂ with h | h
    · exact hle_case t₁ t₂ h ht₁.2 ht₂.2
    · exact (hle_case t₂ t₁ h ht₂.2 ht₁.2).symm
  have hcard : S.card ≤ (Finset.range (T / m + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => t / m) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.2)
    · intro t₁ ht₁ t₂ ht₂ hdiv
      rw [Finset.mem_coe] at ht₁ ht₂
      dsimp only at hdiv
      have hrem : t₁ % m = t₂ % m := hmod_eq t₁ ht₁ t₂ ht₂
      rw [← Nat.div_add_mod t₁ m, ← Nat.div_add_mod t₂ m, hdiv, hrem]
  simpa [Finset.card_range] using hcard

/-- Any integer $n < Q^2$ not divisible by $2$ or $3$ that fails to be squarefree is divisible by
$q^2$ for some prime $q \in [5, Q)$. -/
lemma exists_prime_sq_dvd_of_not_squarefree {n Q : ℕ}
    (hlt : n < Q ^ 2) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (hnsq : ¬ Squarefree n) :
    ∃ q ∈ (Finset.Ico 5 Q).filter Nat.Prime, q ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  rcases hnsq with ⟨q, hq, hqq⟩
  have hq2 : q ^ 2 ∣ n := by simpa [sq] using hqq
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    exact h2 (dvd_zero 2)
  have hq_le : q ^ 2 ≤ n := Nat.le_of_dvd hn0 hq2
  have hq_lt_Q : q < Q := by
    by_contra hge
    have hQle : Q ≤ q := by omega
    have : Q ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hQle 2
    omega
  have hq_dvd_n : q ∣ n := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2
  have hq_ne2 : q ≠ 2 := by intro h; subst h; exact h2 hq_dvd_n
  have hq_ne3 : q ≠ 3 := by intro h; subst h; exact h3 hq_dvd_n
  have hq_ne4 : q ≠ 4 := by intro h; subst h; exact absurd hq (by decide)
  have hq2_le : 2 ≤ q := hq.two_le
  refine ⟨q, ?_, hq2⟩
  simp only [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, hq_lt_Q⟩, hq⟩

/-- Union bound on the number of $t \in \{1, \dots, T\}$ where a single linear form $a + b t$ fails
to be squarefree. -/
lemma card_not_squarefree_linear_le (a b T Q : ℕ)
    (hlt : ∀ t ∈ Finset.Icc 1 T, a + b * t < Q ^ 2)
    (h2 : ∀ t ∈ Finset.Icc 1 T, ¬ 2 ∣ a + b * t)
    (h3 : ∀ t ∈ Finset.Icc 1 T, ¬ 3 ∣ a + b * t)
    (hcop : ∀ q, q.Prime → 5 ≤ q → b.Coprime q) :
    (((Finset.Icc 1 T).filter (fun t => ¬ Squarefree (a + b * t))).card : ℚ) ≤
      (T : ℚ) * (∑ q ∈ (Finset.Ico 5 Q).filter Nat.Prime, (1 : ℚ) / (q : ℚ) ^ 2) + (Q : ℚ) := by
  let P : Finset ℕ := (Finset.Ico 5 Q).filter Nat.Prime
  let bad : Finset ℕ := (Finset.Icc 1 T).filter (fun t => ¬ Squarefree (a + b * t))
  have hsub : bad ⊆ P.biUnion (fun q => (Finset.Icc 1 T).filter (fun t => q ^ 2 ∣ a + b * t)) := by
    intro t ht
    simp only [bad, Finset.mem_filter] at ht
    rcases exists_prime_sq_dvd_of_not_squarefree (hlt t ht.1) (h2 t ht.1) (h3 t ht.1) ht.2 with
      ⟨q, hqP, hqdvd⟩
    rw [Finset.mem_biUnion]
    exact ⟨q, hqP, Finset.mem_filter.mpr ⟨ht.1, hqdvd⟩⟩
  have hcard_nat : bad.card ≤ ∑ q ∈ P, (T / q ^ 2 + 1) := by
    calc
      bad.card ≤ (P.biUnion (fun q => (Finset.Icc 1 T).filter (fun t => q ^ 2 ∣ a + b * t))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ q ∈ P, ((Finset.Icc 1 T).filter (fun t => q ^ 2 ∣ a + b * t)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ q ∈ P, (T / q ^ 2 + 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [P, Finset.mem_filter, Finset.mem_Ico] at hq
        exact card_filter_dvd_linear_le a b (q ^ 2) T ((hcop q hq.2 hq.1.1).pow_right 2)
  have hcard_rat : (bad.card : ℚ) ≤ ∑ q ∈ P, ((T : ℚ) / (q : ℚ) ^ 2 + 1) := by
    calc
      (bad.card : ℚ) ≤ ((∑ q ∈ P, (T / q ^ 2 + 1) : ℕ) : ℚ) := Nat.cast_le.mpr hcard_nat
      _ = ∑ q ∈ P, (((T / q ^ 2 : ℕ) : ℚ) + 1) := by push_cast; rfl
      _ ≤ ∑ q ∈ P, ((T : ℚ) / (q : ℚ) ^ 2 + 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [P, Finset.mem_filter, Finset.mem_Ico] at hq
        have hqpos : (0 : ℚ) < (q : ℚ) ^ 2 := by
          have : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
          positivity
        have hdiv : ((T / q ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (q : ℚ) ^ 2 := by
          rw [le_div_iff₀ hqpos]
          have hmul : (T / q ^ 2) * q ^ 2 ≤ T := Nat.div_mul_le_self T (q ^ 2)
          exact_mod_cast hmul
        linarith
  have hsum_split :
      ∑ q ∈ P, ((T : ℚ) / (q : ℚ) ^ 2 + 1) =
        (T : ℚ) * (∑ q ∈ P, (1 : ℚ) / (q : ℚ) ^ 2) + (P.card : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hPcard : P.card ≤ Q := by
    calc
      P.card ≤ (Finset.Ico 5 Q).card := Finset.card_filter_le _ _
      _ = Q - 5 := Nat.card_Ico 5 Q
      _ ≤ Q := Nat.sub_le Q 5
  have hPcard_rat : (P.card : ℚ) ≤ (Q : ℚ) := Nat.cast_le.mpr hPcard
  linarith

/-- **Simultaneous Squarefree Sieve for Three Linear Forms.**
Given $1 \le T$ and $24 Q \le T$, if three linear forms $a_j + b_j t$ ($j = 0, 1, 2$) stay below
$Q^2$, avoid multiples of $2$ and $3$ on $\{1, \dots, T\}$, and have slopes $b_j$ coprime to every
prime $q \ge 5$, then there exists $t \in \{1, \dots, T\}$ such that all three values
$a_0 + b_0 t$, $a_1 + b_1 t$, $a_2 + b_2 t$ are simultaneously squarefree. -/
theorem exists_simultaneous_squarefree
    (a₀ b₀ a₁ b₁ a₂ b₂ T Q : ℕ) (hT : 1 ≤ T) (hTQ : 24 * Q ≤ T)
    (hlt₀ : ∀ t ∈ Finset.Icc 1 T, a₀ + b₀ * t < Q ^ 2)
    (hlt₁ : ∀ t ∈ Finset.Icc 1 T, a₁ + b₁ * t < Q ^ 2)
    (hlt₂ : ∀ t ∈ Finset.Icc 1 T, a₂ + b₂ * t < Q ^ 2)
    (h2₀ : ∀ t ∈ Finset.Icc 1 T, ¬ 2 ∣ a₀ + b₀ * t)
    (h2₁ : ∀ t ∈ Finset.Icc 1 T, ¬ 2 ∣ a₁ + b₁ * t)
    (h2₂ : ∀ t ∈ Finset.Icc 1 T, ¬ 2 ∣ a₂ + b₂ * t)
    (h3₀ : ∀ t ∈ Finset.Icc 1 T, ¬ 3 ∣ a₀ + b₀ * t)
    (h3₁ : ∀ t ∈ Finset.Icc 1 T, ¬ 3 ∣ a₁ + b₁ * t)
    (h3₂ : ∀ t ∈ Finset.Icc 1 T, ¬ 3 ∣ a₂ + b₂ * t)
    (hcop₀ : ∀ q, q.Prime → 5 ≤ q → b₀.Coprime q)
    (hcop₁ : ∀ q, q.Prime → 5 ≤ q → b₁.Coprime q)
    (hcop₂ : ∀ q, q.Prime → 5 ≤ q → b₂.Coprime q) :
    ∃ t ∈ Finset.Icc 1 T,
      Squarefree (a₀ + b₀ * t) ∧ Squarefree (a₁ + b₁ * t) ∧ Squarefree (a₂ + b₂ * t) := by
  let I : Finset ℕ := Finset.Icc 1 T
  let bad₀ : Finset ℕ := I.filter (fun t => ¬ Squarefree (a₀ + b₀ * t))
  let bad₁ : Finset ℕ := I.filter (fun t => ¬ Squarefree (a₁ + b₁ * t))
  let bad₂ : Finset ℕ := I.filter (fun t => ¬ Squarefree (a₂ + b₂ * t))
  let badAll : Finset ℕ :=
    I.filter (fun t => ¬ (Squarefree (a₀ + b₀ * t) ∧ Squarefree (a₁ + b₁ * t) ∧
      Squarefree (a₂ + b₂ * t)))
  have hsub : badAll ⊆ bad₀ ∪ bad₁ ∪ bad₂ := by
    intro t ht
    simp only [badAll, bad₀, bad₁, bad₂, Finset.mem_filter, Finset.mem_union] at ht ⊢
    by_cases h0 : Squarefree (a₀ + b₀ * t)
    · by_cases h1 : Squarefree (a₁ + b₁ * t)
      · right
        exact ⟨ht.1, fun h2 => ht.2 ⟨h0, h1, h2⟩⟩
      · left; right; exact ⟨ht.1, h1⟩
    · left; left; exact ⟨ht.1, h0⟩
  have hcard_union : badAll.card ≤ bad₀.card + bad₁.card + bad₂.card := by
    calc
      badAll.card ≤ (bad₀ ∪ bad₁ ∪ bad₂).card := Finset.card_le_card hsub
      _ ≤ (bad₀ ∪ bad₁).card + bad₂.card := Finset.card_union_le _ _
      _ ≤ bad₀.card + bad₁.card + bad₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hb0 := card_not_squarefree_linear_le a₀ b₀ T Q hlt₀ h2₀ h3₀ hcop₀
  have hb1 := card_not_squarefree_linear_le a₁ b₁ T Q hlt₁ h2₁ h3₁ hcop₁
  have hb2 := card_not_squarefree_linear_le a₂ b₂ T Q hlt₂ h2₂ h3₂ hcop₂
  have hprime_sum := sum_inv_sq_primes_lt_one_eighth Q
  have hT_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : 0 < T)
  have hTQ_rat : (24 : ℚ) * (Q : ℚ) ≤ (T : ℚ) := by exact_mod_cast hTQ
  have hcard_union_rat :
      (badAll.card : ℚ) ≤ (bad₀.card : ℚ) + (bad₁.card : ℚ) + (bad₂.card : ℚ) := by
    exact_mod_cast hcard_union
  have hbad_lt_T_rat : (badAll.card : ℚ) < (T : ℚ) := by
    have hmul : (T : ℚ) * (∑ q ∈ (Finset.Ico 5 Q).filter Nat.Prime, (1 : ℚ) / (q : ℚ) ^ 2) <
        (T : ℚ) * (1 / 8) := mul_lt_mul_of_pos_left hprime_sum hT_pos
    linarith
  have hbad_lt_T : badAll.card < I.card := by
    have hIcard : I.card = T := by simp [I]
    rw [hIcard]
    exact_mod_cast hbad_lt_T_rat
  rcases Finset.exists_mem_notMem_of_card_lt_card hbad_lt_T with ⟨t, htI, htNotBad⟩
  refine ⟨t, htI, ?_⟩
  by_contra hnot
  exact htNotBad (Finset.mem_filter.mpr ⟨htI, hnot⟩)

end RefactorablePairs
