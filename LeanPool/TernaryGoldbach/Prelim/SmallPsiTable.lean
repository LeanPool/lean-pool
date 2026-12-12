/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic
public import LeanPool.TernaryGoldbach.Prelim.SmallMertens

/-!
# A kernel-checked table of `θ` and `ψ` on `[12, 10⁶]`

Trial division by the primes `≤ 1000` (`spf`), prime powers by dividing out the smallest factor
(`isPowOf`). Bounds are scaled by `S = 10⁹`. Checkpoints `N_j`; on `(N_j, N_{j+1}]` every prime
`p` has `LL_j ≤ S log p ≤ LH_{j+1}`, where the log chain is `LH_{j+1} = LH_j + ⌈S(N_{j+1} −
  N_j)/N_j⌉`
and `LL_{j+1} = LL_j + ⌊S(N_{j+1} − N_j)/N_{j+1}⌋`. No `native_decide`.
-/

@[expose] public section

open Finset

namespace TernaryGoldbach.Prelim.SmallTab

/-! ### Primes up to 1000 -/

/-- Trial division by `2 ≤ d ≤ 32`. -/
def isPrimeSlow (n : ℕ) : Bool := 2 ≤ n && (List.range' 2 31).all (fun d => n < d * d || n % d != 0)

theorem P1000_complete : ∀ n ∈ List.range 1001, (n ∈ P1000 ↔ isPrimeSlow n = true) := by
  decide +kernel

theorem isPrimeSlow_iff {n : ℕ} (hn : n ≤ 1000) : isPrimeSlow n = true ↔ n.Prime := by
  unfold isPrimeSlow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_minFac]
    refine ⟨h2, ?_⟩
    by_contra hne
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) (fun hp => hne (Nat.Prime.minFac_eq hp)); nlinarith
    have hm2 := hmp.two_le
    have hm32 : Nat.minFac n ≤ 32 := by nlinarith
    rcases h (Nat.minFac n) ⟨hm2, by omega⟩ with h1 | h1
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdd : n < d * d
    · exact Or.inl hdd
    · right
      intro h0
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp).1 hdvd with h | h
      · omega
      · subst h; nlinarith [hp.two_le]

theorem mem_P1000 {p : ℕ} (hp : p ≤ 1000) : p ∈ P1000 ↔ p.Prime := by
  rw [P1000_complete p (List.mem_range.2 (by omega)), isPrimeSlow_iff hp]

theorem prime_of_mem_P1000 {p : ℕ} (h : p ∈ P1000) : p.Prime := by
  have : p ≤ 1000 := by
    have := List.mem_iff_get.1 h
    obtain ⟨i, hi⟩ := this
    rw [← hi]
    exact (show ∀ i : Fin P1000.length, P1000.get i ≤ 1000 by decide +kernel) i
  exact (mem_P1000 this).1 h

theorem P1000_sorted : P1000.Pairwise (· < ·) := by decide +kernel

/-! ### Smallest prime factor by trial division -/

theorem spf_eq_zero {L : List ℕ} {n : ℕ} (h : spf L n = 0) (hL : L.Pairwise (· < ·))
    (hpos : ∀ p ∈ L, 0 < p) : ∀ p ∈ L, p * p ≤ n → ¬ p ∣ n := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons a ps ih =>
    intro p hp hpp hdvd
    simp only [spf, Bool.cond_eq_ite, Nat.blt_eq, beq_iff_eq] at h
    split_ifs at h with h1 h2
    · -- n < a*a: then p ≥ a, so p*p ≥ a*a > n
      rcases List.mem_cons.1 hp with rfl | hp'
      · omega
      · have : a < p := (List.pairwise_cons.1 hL).1 p hp'
        nlinarith
    · -- returned a, so a = 0
      exact absurd h (hpos a (List.mem_cons_self ..)).ne'
    · -- spf ps n = 0
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h (List.pairwise_cons.1 hL).2
          (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) p hp' hpp hdvd

theorem spf_pos {L : List ℕ} {n q : ℕ} (h : spf L n = q) (hq : q ≠ 0) (hL : L.Pairwise (· < ·)) :
    q ∈ L ∧ q * q ≤ n ∧ q ∣ n ∧ ∀ p ∈ L, p < q → ¬ p ∣ n := by
  induction L generalizing q with
  | nil => simp [spf] at h; exact absurd h.symm hq
  | cons a ps ih =>
    simp only [spf, Bool.cond_eq_ite, Nat.blt_eq, beq_iff_eq] at h
    split_ifs at h with h1 h2
    · exact absurd h.symm hq
    · subst h
      refine ⟨List.mem_cons_self .., by omega, Nat.dvd_of_mod_eq_zero h2, fun p hp hpa => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp'
      · omega
      · have := (List.pairwise_cons.1 hL).1 p hp'; omega
    · obtain ⟨hm, hqq, hdvd, hlt⟩ := ih h hq (List.pairwise_cons.1 hL).2
      refine ⟨List.mem_cons_of_mem _ hm, hqq, hdvd, fun p hp hpq => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      · exact hlt p hp' hpq

theorem P1000_pos : ∀ p ∈ P1000, 0 < p := fun _p hp => (prime_of_mem_P1000 hp).pos

/-- **Trial division decides primality** for `2 ≤ n ≤ 10⁶`. -/
theorem spf_eq_zero_iff {n : ℕ} (h2 : 2 ≤ n) (h6 : n ≤ 1000000) : spf P1000 n = 0 ↔ n.Prime := by
  constructor
  · intro h
    have hno := spf_eq_zero h P1000_sorted P1000_pos
    rw [Nat.prime_def_minFac]
    refine ⟨h2, ?_⟩
    by_contra hne
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) (fun hp => hne (Nat.Prime.minFac_eq hp)); nlinarith
    have hm1000 : Nat.minFac n ≤ 1000 := by nlinarith
    exact hno _ ((mem_P1000 hm1000).2 hmp) hsq (Nat.minFac_dvd n)
  · intro hp
    by_contra hq
    obtain ⟨hm, hqq, hdvd, -⟩ := spf_pos rfl hq P1000_sorted
    have hqp := prime_of_mem_P1000 hm
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · exact hqp.one_lt.ne' h
    · rw [h] at hqq; nlinarith [hp.two_le]

/-- A nonzero `spf` is the least prime factor. -/
theorem spf_eq_minFac {n q : ℕ} (h2 : 2 ≤ n) (h : spf P1000 n = q) (hq : q ≠ 0) :
    q = n.minFac ∧ q.Prime ∧ ¬ n.Prime := by
  obtain ⟨hm, hqq, hdvd, hlt⟩ := spf_pos h hq P1000_sorted
  have hqp := prime_of_mem_P1000 hm
  have hmin : n.minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le hdvd
  have hq1000 : q ≤ 1000 := by
    have := List.mem_iff_get.1 hm
    obtain ⟨i, hi⟩ := this
    rw [← hi]; exact (show ∀ i : Fin P1000.length, P1000.get i ≤ 1000 by decide +kernel) i
  have heq : q = n.minFac := by
    by_contra hne
    have hlt' : n.minFac < q := lt_of_le_of_ne hmin (Ne.symm hne)
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    exact hlt _ ((mem_P1000 (by omega)).2 hmp) hlt' (Nat.minFac_dvd n)
  refine ⟨heq, hqp, fun hp => ?_⟩
  rcases (Nat.dvd_prime hp).1 hdvd with h | h
  · exact hqp.one_lt.ne' h
  · rw [h] at hqq; nlinarith [hp.two_le]

/-! ### Prime powers -/

theorem isPowOf_true {q : ℕ} : ∀ {k m : ℕ}, isPowOf q k m = true → ∃ j, m = q ^ j := by
  intro k
  induction k with
  | zero => intro m h; simp [isPowOf] at h
  | succ k ih =>
    intro m h
    unfold isPowOf at h
    split_ifs at h with h1 h2
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨j, hj⟩ := ih h
      refine ⟨j + 1, ?_⟩
      rw [pow_succ, ← hj]
      exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)).symm

theorem isPowOf_pow {q : ℕ} (hq : 2 ≤ q) : ∀ {k j : ℕ}, j < k → isPowOf q k (q ^ j) = true := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    unfold isPowOf
    rcases j with _ | j
    · simp
    · have h1 : q ^ (j + 1) ≠ 1 := (Nat.one_lt_pow (Nat.succ_ne_zero j) (by omega : 1 < q)).ne'
      have h2 : q ^ (j + 1) % q = 0 := by rw [pow_succ]; simp
      rw [ite_eq_right h1, ite_eq_left h2, pow_succ, Nat.mul_div_cancel _ (by omega)]
      exact ih (by omega)

open ArithmeticFunction in
/-- `Λ` from the trial division. -/
theorem vonMangoldt_of_spf {m q : ℕ} (h2 : 2 ≤ m) (h6 : m ≤ 1000000) (h : spf P1000 m = q) (hq : q ≠
  0) :
    (Λ m : ℝ) = if isPowOf q 20 m then Real.log q else 0 := by
  obtain ⟨heq, hqp, hnp⟩ := spf_eq_minFac h2 h hq
  split_ifs with hpow
  · obtain ⟨j, hj⟩ := isPowOf_true hpow
    have hj0 : j ≠ 0 := by rintro rfl; rw [pow_zero] at hj; omega
    rw [hj, vonMangoldt_apply_pow hj0, vonMangoldt_apply_prime hqp]
  · rw [vonMangoldt_eq_zero_iff.2]
    intro hpp
    obtain ⟨r, j, hr, hj, hrj⟩ := (isPrimePow_nat_iff m).1 hpp
    have hrm : r = m.minFac := by
      rw [← hrj, Nat.Prime.pow_minFac hr hj.ne']
    apply hpow
    rw [← hrj, heq.trans hrm.symm]
    refine isPowOf_pow hr.two_le ?_
    have : 2 ^ j ≤ r ^ j := Nat.pow_le_pow_left hr.two_le j
    have h20 : 2 ^ j ≤ 1000000 := by rw [hrj] at this; omega
    by_contra hc; push Not at hc
    have : 2 ^ 20 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hc
    omega

/-! ### Logarithms of the primes `≤ 1000` (scaled by `S = 10⁹`) -/

open TernaryGoldbach.Prelim.Small (chkStep chkLow log_lt_of_chk le_log_of_chk)

theorem LQ_ok : ∀ t ∈ LQ, chkLow t.2.1 S t.1 = true ∧ chkStep t.2.2 S 1 t.1 = true := by
  decide +kernel
theorem LQ_cover : ∀ q ∈ P1000, (LQ.find? (fun t => t.1 == q)).isSome = true := by decide +kernel

theorem lq_spec {q : ℕ} (hq : q ∈ P1000) :
    (lqLo q : ℝ) / S ≤ Real.log q ∧ Real.log q ≤ (lqHi q : ℝ) / S := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (LQ_cover q hq)
  have hmem := List.mem_of_find?_eq_some ht
  have hq1 : t.1 = q := by simpa using List.find?_some ht
  obtain ⟨h1, h2⟩ := LQ_ok t hmem
  have hpos : 0 < q := (prime_of_mem_P1000 hq).pos
  have hS : 0 < S := by unfold S; norm_num
  have hlo := le_log_of_chk hS (by rw [hq1]; exact hpos) h1
  have hhi := log_lt_of_chk hS (by rw [hq1]; exact hpos) h2
  unfold lqLo lqHi
  rw [ht]
  simp only [Option.map_some, Option.getD_some]
  rw [hq1] at hlo hhi
  push_cast at hlo hhi ⊢
  exact ⟨hlo, by linarith⟩

/-! ### `θ` and the prime-power part -/

open ArithmeticFunction in
/-- The contribution from nonprime integers to the von Mangoldt sum. -/
noncomputable def ppS (m : ℕ) : ℝ := ∑ k ∈ Icc 1 m, (if k.Prime then 0 else (Λ k : ℝ))
/-- The sum of logarithms of primes up to the given integer. -/
noncomputable def thS (m : ℕ) : ℝ := ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log p

theorem thS_succ (m : ℕ) : thS (m + 1) = thS m + (if (m + 1).Prime then Real.log (m + 1 : ℕ) else 0)
  := by
  unfold thS
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Icc_succ_top (by omega)]

open ArithmeticFunction in
theorem ppS_succ (m : ℕ) : ppS (m + 1) = ppS m + (if (m + 1).Prime then 0 else (Λ (m + 1) : ℝ)) :=
  by
  unfold ppS; rw [Finset.sum_Icc_succ_top (by omega)]

theorem thS_mono {a b : ℕ} (h : a ≤ b) : thS a ≤ thS b := by
  unfold thS
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc
    le_rfl h))
    fun p _ _ => Real.log_natCast_nonneg p

open ArithmeticFunction in
theorem ppS_mono {a b : ℕ} (h : a ≤ b) : ppS a ≤ ppS b := by
  unfold ppS
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h) fun k _ _ => ?_
  split_ifs
  · exact le_rfl
  · exact_mod_cast vonMangoldt_nonneg

/-- The fixed-point enclosure of both contributions to the von Mangoldt sum. -/
def Inv (m tlo thi plo phi : ℕ) : Prop :=
  (tlo : ℝ) / S ≤ thS m ∧ thS m ≤ (thi : ℝ) / S ∧ (plo : ℝ) / S ≤ ppS m ∧ ppS m ≤ (phi : ℝ) / S

theorem S_pos : (0 : ℝ) < S := by unfold S; norm_num

open ArithmeticFunction in
theorem inner_spec {LL LH : ℕ} : ∀ (k m tlo thi plo phi a b c d : ℕ), 1 ≤ m → m + k ≤ 1000000 →
    (∀ p : ℕ, m < p → p ≤ m + k → p.Prime → (LL : ℝ) / S ≤ Real.log p ∧ Real.log p ≤ (LH : ℝ) / S) →
    Inv m tlo thi plo phi → inner LL LH m tlo thi plo phi k = some (a, b, c, d) → Inv (m + k) a b c
      d := by
  intro k
  induction k with
  | zero =>
    intro m tlo thi plo phi a b c d _ _ _ hI h
    simp only [inner, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simpa using hI
  | succ k ih =>
    intro m tlo thi plo phi a b c d hm hk hL hI h
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hS := S_pos
    unfold inner at h
    rcases hq : spf P1000 (m + 1) with _ | q
    · -- `m + 1` is prime
      rw [hq] at h
      simp only at h
      split_ifs at h with hb
      have hp : (m + 1).Prime := (spf_eq_zero_iff (by omega) (by omega)).1 hq
      have hlog := hL (m + 1) (by omega) (by omega) hp
      have := ih (m + 1) _ _ _ _ a b c d (by omega) (by omega)
        (fun p hp1 hp2 hpp => hL p (by omega) (by omega) hpp) ?_ h
      · rwa [show m + 1 + k = m + (k + 1) by omega] at this
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [thS_succ, ite_eq_left hp]; push_cast; rw [add_div]; push_cast at hlog; linarith [hlog.1]
      · rw [thS_succ, ite_eq_left hp]; push_cast; rw [add_div]; push_cast at hlog; linarith [hlog.2]
      · rw [ppS_succ, ite_eq_left hp]; linarith
      · rw [ppS_succ, ite_eq_left hp]; linarith
    · rw [hq] at h
      simp only at h
      have hmin := spf_eq_minFac (by omega) hq (by omega)
      have hnp := hmin.2.2
      have hΛ := vonMangoldt_of_spf (by omega) (by omega) hq (by omega)
      have hmem := (spf_pos hq (by omega) P1000_sorted).1
      split_ifs at h with hpow hb
      · have hlq := lq_spec hmem
        rw [ite_eq_left hpow] at hΛ
        have := ih (m + 1) _ _ _ _ a b c d (by omega) (by omega)
          (fun p hp1 hp2 hpp => hL p (by omega) (by omega) hpp) ?_ h
        · rwa [show m + 1 + k = m + (k + 1) by omega] at this
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [thS_succ, ite_eq_right hnp]; linarith
        · rw [thS_succ, ite_eq_right hnp]; linarith
        · rw [ppS_succ, ite_eq_right hnp, hΛ]; push_cast at hlq ⊢; rw [add_div]; linarith [hlq.1]
        · rw [ppS_succ, ite_eq_right hnp, hΛ]; push_cast at hlq ⊢; rw [add_div]; linarith [hlq.2]
      · rw [ite_eq_right hpow] at hΛ
        have := ih (m + 1) _ _ _ _ a b c d (by omega) (by omega)
          (fun p hp1 hp2 hpp => hL p (by omega) (by omega) hpp) ?_ h
        · rwa [show m + 1 + k = m + (k + 1) by omega] at this
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [thS_succ, ite_eq_right hnp]; linarith
        · rw [thS_succ, ite_eq_right hnp]; linarith
        · rw [ppS_succ, ite_eq_right hnp, hΛ]; linarith
        · rw [ppS_succ, ite_eq_right hnp, hΛ]; linarith

/-! ### Checkpoints -/

theorem leSq_spec {a b n cN cD : ℕ} (hcD : 0 < cD) (h : leSq a b n cN cD = true) :
    (a : ℝ) / S - (b : ℝ) / S ≤ (cN : ℝ) / cD * √(n : ℝ) := by
  have hS := S_pos
  have hR : 0 ≤ (cN : ℝ) / cD * √(n : ℝ) := by positivity
  have nonpositive (hab : (a : ℝ) ≤ b) : (a : ℝ) / S - (b : ℝ) / S ≤ 0 :=
    sub_nonpos.mpr (div_le_div_of_nonneg_right hab hS.le)
  unfold leSq at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (nonpositive (by exact_mod_cast Nat.le_of_ble_eq_true h)).trans hR
  · have h' := Nat.le_of_ble_eq_true h
    by_cases hab : a ≤ b
    · exact (nonpositive (by exact_mod_cast hab)).trans hR
    · push Not at hab
      have hcast : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := by push_cast [hab.le]; ring
      have h'' : (((a - b : ℕ) : ℝ)) ^ 2 * (cD : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 * (cN : ℝ) ^ 2 * n := by
        exact_mod_cast h'
      rw [hcast] at h''
      rw [← sub_div]
      have hcD' : (0 : ℝ) < cD := by exact_mod_cast hcD
      have hlhs : 0 ≤ ((a : ℝ) - b) / S := div_nonneg (by have : (b : ℝ) < a := by exact_mod_cast
        hab
                                                          linarith) hS.le
      have hsq : (((a : ℝ) - b) / S) ^ 2 ≤ ((cN : ℝ) / cD * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_mul_eq_mul_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact (pow_le_pow_iff_left₀ hlhs hR two_ne_zero).1 hsq

/-- The bounds at real `t`. -/
def Rt (cN cD tN tD : ℕ) (t : ℝ) : Prop :=
  thS ⌊t⌋₊ + ppS ⌊t⌋₊ - t ≤ (cN : ℝ) / cD * √t ∧ t - (thS ⌊t⌋₊ + ppS ⌊t⌋₊) ≤ (cN : ℝ) / cD * √t ∧
    thS ⌊t⌋₊ ≤ t ∧ t - thS ⌊t⌋₊ ≤ (tN : ℝ) / tD * √t

theorem window_ok {n G tlo thi plo phi a b c d cN cD tN tD : ℕ} (hn : 1 ≤ n) (hcD : 0 < cD) (htD : 0
  < tD)
    (h0 : Inv n tlo thi plo phi) (h1 : Inv (n + G) a b c d) (hw : winOK n (n + G) tlo plo b d cN cD
      tN tD = true)
    {t : ℝ} (ht1 : (n : ℝ) ≤ t) (ht2 : t < ((n + G : ℕ) : ℝ)) : Rt cN cD tN tD t := by
  have hS := S_pos
  unfold winOK at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw
  have l1 := leSq_spec hcD w1
  have l2 := leSq_spec hcD w2
  have l4 := leSq_spec htD w4
  have w3' : (b : ℝ) ≤ S * n := by exact_mod_cast Nat.le_of_ble_eq_true w3
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have hfl1 : n ≤ ⌊t⌋₊ := Nat.le_floor ht1
  have hfl2 : ⌊t⌋₊ ≤ n + G := by
    have := Nat.floor_lt ht0 |>.2 ht2; omega
  have hsq : √(n : ℝ) ≤ √t := Real.sqrt_le_sqrt ht1
  have hcn : 0 ≤ (cN : ℝ) / cD := by positivity
  have htn : 0 ≤ (tN : ℝ) / tD := by positivity
  obtain ⟨a0, a1, a2, a3⟩ := h0
  obtain ⟨b0, b1, b2, b3⟩ := h1
  have m1 := thS_mono hfl1; have m2 := thS_mono hfl2; have m3 := ppS_mono hfl1; have m4 := ppS_mono
    hfl2
  have eS : ∀ x : ℕ, ((S * x : ℕ) : ℝ) / S = x := fun x => by push_cast; field_simp
  rw [eS] at l1 l2 l4
  push_cast at l1 l2 l4 ht2
  rw [add_div] at l1 l2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hsq hcn; linarith
  · have := mul_le_mul_of_nonneg_left hsq hcn; linarith
  · have : (b : ℝ) / S ≤ n := by rw [div_le_iff₀ hS]; linarith
    linarith
  · have := mul_le_mul_of_nonneg_left hsq htn; linarith

theorem log_chain_lo {n G LL : ℕ} (hn : 1 ≤ n) (h : (LL : ℝ) / S ≤ Real.log n) :
    ((LL + S * G / (n + G) : ℕ) : ℝ) / S ≤ Real.log ((n + G : ℕ) : ℝ) := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnG : (0 : ℝ) < ((n + G : ℕ) : ℝ) := by push_cast; positivity
  have h1 : ((S * G / (n + G) : ℕ) : ℝ) ≤ (S : ℝ) * G / ((n + G : ℕ) : ℝ) := by
    rw [le_div_iff₀ hnG]; exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : (G : ℝ) / ((n + G : ℕ) : ℝ) ≤ Real.log ((n + G : ℕ) : ℝ) - Real.log n := by
    rw [← Real.log_div hnG.ne' hn'.ne']
    have := Real.one_sub_inv_le_log_of_pos (x := ((n + G : ℕ) : ℝ) / n) (by positivity)
    rw [inv_div] at this
    have e : 1 - (n : ℝ) / ((n + G : ℕ) : ℝ) = (G : ℝ) / ((n + G : ℕ) : ℝ) := by
      field_simp; push_cast; ring
    linarith
  push_cast at h1 ⊢
  rw [add_div]
  have : ((S * G / (n + G) : ℕ) : ℝ) / S ≤ (G : ℝ) / ((n : ℝ) + G) := by
    rw [div_le_iff₀ hS]
    field_simp at h1 ⊢
    nlinarith
  push_cast at this h2
  linarith

theorem log_chain_hi {n G LH : ℕ} (hn : 1 ≤ n) (h : Real.log n ≤ (LH : ℝ) / S) :
    Real.log ((n + G : ℕ) : ℝ) ≤ ((LH + (S * G + n - 1) / n : ℕ) : ℝ) / S := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (S : ℝ) * G / n ≤ (((S * G + n - 1) / n : ℕ) : ℝ) := by
    rw [div_le_iff₀ hn']
    have : S * G ≤ (S * G + n - 1) / n * n := by
      have := Nat.div_add_mod' (S * G + n - 1) n
      have hm := Nat.mod_lt (S * G + n - 1) (by omega : 0 < n)
      omega
    exact_mod_cast this
  have h2 : Real.log ((n + G : ℕ) : ℝ) - Real.log n ≤ (G : ℝ) / n := by
    rw [← Real.log_div (by positivity) hn'.ne']
    have := Real.log_le_sub_one_of_pos (x := ((n + G : ℕ) : ℝ) / n) (by positivity)
    have e : ((n + G : ℕ) : ℝ) / n - 1 = (G : ℝ) / n := by field_simp; push_cast; ring
    linarith
  have : (G : ℝ) / n ≤ (((S * G + n - 1) / n : ℕ) : ℝ) / S := by
    rw [le_div_iff₀ hS]
    have e : (G : ℝ) / n * S = (S : ℝ) * G / n := by ring
    rw [e]; exact h1
  push_cast at h2 ⊢
  rw [add_div]
  linarith

theorem outer_spec {cN cD tN tD : ℕ} (hcD : 0 < cD) (htD : 0 < tD) :
    ∀ (gs : List (ℕ × ℕ × ℕ)) (n tlo thi plo phi LL LH n' tlo' thi' plo' phi' LL' LH' : ℕ),
    1 ≤ n → n + (gs.map (fun g => g.1)).sum ≤ 1000000 → Inv n tlo thi plo phi →
    (LL : ℝ) / S ≤ Real.log n → Real.log n ≤ (LH : ℝ) / S →
    outer cN cD tN tD n tlo thi plo phi LL LH gs = some (n', tlo', thi', plo', phi', LL', LH') →
    (∀ t : ℝ, (n : ℝ) ≤ t → t < n' → Rt cN cD tN tD t) ∧ Inv n' tlo' thi' plo' phi' ∧
      (LL' : ℝ) / S ≤ Real.log n' ∧ Real.log n' ≤ (LH' : ℝ) / S := by
  intro gs
  induction gs with
  | nil =>
    intro n tlo thi plo phi LL LH n' tlo' thi' plo' phi' LL' LH' _ _ hI hL hH h
    simp only [outer, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun t h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _), hI, hL, hH⟩
  | cons g gs ih =>
    obtain ⟨G, L1, H1⟩ := g
    intro n tlo thi plo phi LL LH n' tlo' thi' plo' phi' LL' LH' hn hsum hI hL hH h
    simp only [List.map_cons, List.sum_cons] at hsum
    have hS := S_pos
    have hS0 : (0 : ℕ) < S := by unfold S; norm_num
    unfold outer at h
    simp only at h
    by_cases hc : L1 = 0 ∨ (chkLow L1 S (n + G) = true ∧ chkStep H1 S 1 (n + G) = true)
    swap
    · rw [ite_eq_right hc] at h; exact absurd h (by simp)
    rw [ite_eq_left hc] at h
    -- the log bounds at `n + G`
    have hlog : ((if L1 = 0 then LL + S * G / (n + G) else L1 : ℕ) : ℝ) / S ≤ Real.log ((n + G : ℕ)
      : ℝ) ∧
        Real.log ((n + G : ℕ) : ℝ) ≤ ((if L1 = 0 then LH + (S * G + n - 1) / n else H1 : ℕ) : ℝ) / S
          := by
      by_cases h0 : L1 = 0
      · simp only [h0, ite_true]
        exact ⟨log_chain_lo hn hL, log_chain_hi hn hH⟩
      · simp only [h0, ite_false]
        rcases hc with hc | ⟨hc1, hc2⟩
        · exact absurd hc h0
        · have hpos : 0 < n + G := by omega
          exact ⟨le_log_of_chk hS0 hpos hc1, (log_lt_of_chk hS0 hpos hc2).le.trans (by simp)⟩
    set LLe := (if L1 = 0 then LL + S * G / (n + G) else L1 : ℕ) with hLLe
    set LHe := (if L1 = 0 then LH + (S * G + n - 1) / n else H1 : ℕ) with hLHe
    rcases hin : inner (if G = 1 then LLe else LL) LHe n tlo thi plo phi G with _ | ⟨a, b, c, d⟩
    · rw [hin] at h; simp at h
    rw [hin] at h
    simp only at h
    by_cases hw : winOK n (n + G) tlo plo b d cN cD tN tD = true
    swap
    · rw [ite_eq_right hw] at h; exact absurd h (by simp)
    rw [ite_eq_left hw] at h
    -- primes in the window
    have hp : ∀ p : ℕ, n < p → p ≤ n + G → p.Prime →
        ((if G = 1 then LLe else LL : ℕ) : ℝ) / S ≤ Real.log p ∧ Real.log p ≤ (LHe : ℝ) / S := by
      intro p hp1 hp2 _
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have hle : Real.log p ≤ Real.log ((n + G : ℕ) : ℝ) :=
        Real.log_le_log hp0 (by exact_mod_cast hp2)
      refine ⟨?_, hle.trans hlog.2⟩
      by_cases hG : G = 1
      · rw [ite_eq_left hG]
        have : p = n + G := by omega
        rw [this]; exact hlog.1
      · rw [ite_eq_right hG]
        exact hL.trans (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hp1.le))
    have hI1 := inner_spec G n tlo thi plo phi a b c d hn (by omega) hp hI hin
    obtain ⟨ihR, ihI, ihL, ihH⟩ := ih (n + G) a b c d LLe LHe n' tlo' thi' plo' phi' LL' LH' (by
      omega)
      (by omega) hI1 hlog.1 hlog.2 h
    refine ⟨fun t ht1 ht2 => ?_, ihI, ihL, ihH⟩
    by_cases htG : t < ((n + G : ℕ) : ℝ)
    · exact window_ok hn hcD htD hI hI1 hw ht1 htG
    · push Not at htG
      exact ihR t htG ht2

theorem resEq_spec {r : Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} {a' b' c' d' e' f' g' : ℕ}
    (h : resEq r a' b' c' d' e' f' g' = true) : r = some (a', b', c', d', e', f', g') := by
  rcases r with _ | ⟨a, b, c, d, e, f, g⟩
  · simp [resEq] at h
  · simp only [resEq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    rw [Nat.beq_eq] at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h6 h7
    rfl

end TernaryGoldbach.Prelim.SmallTab
