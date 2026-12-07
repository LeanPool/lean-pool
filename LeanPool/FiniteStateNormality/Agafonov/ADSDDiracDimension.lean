/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension

/-!
# Finite-state dimensions for a Dirac reference law

For a point-mass letter distribution, fairness forces every wager
multiplier on the supported letter to be one. Unsupported letters can
therefore be used to make capital grow, but only when they occur
infinitely often. This gives the exact zero-or-one classification of
the two finite-state dimensions in Section IV of
Huang–Lutz–Mayordomo–Stull, *Asymptotic Divergences and Strong Dichotomy*.
-/

@[expose] public section



namespace Agafonov

open Filter
open scoped BigOperators
noncomputable section

open Classical in
/-- Number of occurrences of letters outside the Dirac support in a prefix. -/
private def diracBadCount {b : ℕ} (S : ℕ → Fin b) (a : Fin b) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (if S i ≠ a then 1 else 0)

open Classical in
/-- The count of unsupported letters changes by one exactly at such a letter. -/
private theorem diracBadCount_succ {b : ℕ} (S : ℕ → Fin b) (a : Fin b)
    (n : ℕ) :
    diracBadCount S a (n + 1) =
      diracBadCount S a n + (if S n ≠ a then 1 else 0) := by
  classical
  simp only [diracBadCount, Finset.sum_range_succ]

open Classical in
/-- The number of unsupported letters in a prefix is monotone in its length. -/
private theorem diracBadCount_mono {b : ℕ} (S : ℕ → Fin b) (a : Fin b)
    {n m : ℕ} (hnm : n ≤ m) :
    diracBadCount S a n ≤ diracBadCount S a m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show n + (d + 1) = (n + d) + 1 by omega,
        diracBadCount_succ]
      omega

open Classical in
/-- Infinitely many unsupported positions force the unsupported-letter
count to tend to infinity. -/
private theorem diracBadCount_tendsto {b : ℕ} (S : ℕ → Fin b) (a : Fin b)
    (hInf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a) :
    Tendsto (fun n => diracBadCount S a n) atTop atTop := by
  have hexists : ∀ K N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ K ≤ diracBadCount S a n := by
    intro K
    induction K with
    | zero =>
        intro N
        exact ⟨N, le_rfl, Nat.zero_le _⟩
    | succ K ih =>
        intro N
        obtain ⟨n, hnN, hnK⟩ := ih N
        obtain ⟨m, hnm, hmBad⟩ := hInf n
        refine ⟨m + 1, by omega, ?_⟩
        have hmono := diracBadCount_mono S a hnm
        rw [diracBadCount_succ, ite_eq_left hmBad]
        omega
  apply Filter.tendsto_atTop.2
  intro K
  obtain ⟨N, _hN, hK⟩ := hexists K 0
  filter_upwards [eventually_ge_atTop N] with n hn
  exact le_trans hK (diracBadCount_mono S a hn)

open Classical in
/-- A bad letter in a prefix makes its Dirac word probability zero
at every longer prefix. -/
private theorem dirac_wordMass_prefix_zero {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (k : ℕ) (hk : S k ≠ a) (n : ℕ) (hn : k + 1 ≤ n) :
    α.wordMass (prefixList S n) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add]
  apply α.wordMass_eq_zero_of_mem (hzero (S k) hk)
  exact List.mem_append_left _ (by
    change S k ∈ List.ofFn (fun i : Fin (k + 1) => S i)
    exact List.mem_ofFn.mpr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)

open Classical in
/-- At any exponent other than one, a prefix containing an unsupported
letter has zero gale value. -/
private theorem dirac_galeValue_zero_after_bad {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    {Q : Type*} (G : WeightedGambler α Q) {s : ℝ} (hs : s ≠ 1)
    (k : ℕ) (hk : S k ≠ a) (n : ℕ) (hn : k + 1 ≤ n) :
    G.galeValue s G.start (prefixList S n) = 0 := by
  have hmass := dirac_wordMass_prefix_zero α a S hzero k hk n hn
  have hexp : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp [WeightedGambler.galeValue, hmass, Real.zero_rpow hexp]

open Classical in
/-- Fairness under a Dirac law forces the multiplier on its supported
letter to be exactly one. -/
private theorem dirac_factor_eq_one {b : ℕ} {α : LetterDistribution b}
    (a : Fin b) (ha : α.prob a = 1)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    {Q : Type*} (G : WeightedGambler α Q) :
    ∀ q : Q, G.factor q a = 1 := by
  intro q
  have hsum :
      (∑ c : Fin b, α.prob c * G.factor q c) =
        α.prob a * G.factor q a := by
    calc
      (∑ c : Fin b, α.prob c * G.factor q c) =
          ∑ c : Fin b, (if c = a then α.prob a * G.factor q a else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : c = a
        · subst c
          simp
        · simp [hc, hzero c hc]
      _ = α.prob a * G.factor q a := by simp
  have hf := G.fair q
  rw [hsum, ha] at hf
  simpa using hf

open Classical in
/-- A row multiplied only by supported letters has unit capital when
the supported-letter multiplier is one. -/
private theorem dirac_capital_one_of_all_a {b : ℕ} {α : LetterDistribution b}
    (a : Fin b) {Q : Type*} (G : WeightedGambler α Q)
    (hfactor : ∀ q : Q, G.factor q a = 1) :
    ∀ q : Q, ∀ w : List (Fin b),
      (∀ c ∈ w, c = a) → G.capital q w = 1 := by
  intro q w
  induction w generalizing q with
  | nil =>
      intro _
      simp [WeightedGambler.capital]
  | cons c w ih =>
      intro hw
      have hc : c = a := hw c (by simp)
      have hw' : ∀ d ∈ w, d = a := by
        intro d hd
        exact hw d (by simp [hd])
      subst c
      change G.factor q a * G.capital (G.step q a) w = 1
      simp only [hfactor q, ih (G.step q a) hw', one_mul]

open Classical in
/-- The word probability of a word consisting only of the supported
letter is one. -/
private theorem dirac_wordMass_one_of_all_a {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (ha : α.prob a = 1) :
    ∀ w : List (Fin b), (∀ c ∈ w, c = a) → α.wordMass w = 1 := by
  intro w
  induction w with
  | nil =>
      intro _
      simp
  | cons c w ih =>
      intro hw
      have hc : c = a := hw c (by simp)
      have hw' : ∀ d ∈ w, d = a := by
        intro d hd
        exact hw d (by simp [hd])
      subst c
      simp [ha, ih hw']

open Classical in
/-- Once the input is constantly the supported letter, a fair gambler's
capital is constant along every later prefix. -/
private theorem dirac_capital_eventually_constant {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    {Q : Type*} (G : WeightedGambler α Q)
    (hfactor : ∀ q : Q, G.factor q a = 1)
    (htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → S n = a) :
    ∃ (N : ℕ) (C : ℝ), ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList S n) = C := by
  obtain ⟨N, hN⟩ := htail
  refine ⟨N, G.capital G.start (prefixList S N), ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add, G.capital_append]
  have hword : ∀ c ∈ prefixList (fun i => S (N + i)) d, c = a := by
    intro c hc
    change c ∈ List.ofFn (fun i : Fin d => S (N + i)) at hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact hN (N + i) (by omega)
  have htailCapital :
      G.capital (G.run G.start (prefixList S N))
        (prefixList (fun i => S (N + i)) d) = 1 :=
    dirac_capital_one_of_all_a a G hfactor
      (G.run G.start (prefixList S N))
      (prefixList (fun i => S (N + i)) d) hword
  rw [htailCapital]
  simp

open Classical in
/-- With only finitely many unsupported input letters, no finite-state
gale succeeds at any exponent. -/
private theorem dirac_no_galeSucceeds_of_eventually_a {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    {Q : Type*} (G : WeightedGambler α Q) (s : ℝ)
    (htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → S n = a) :
    ¬ G.GaleSucceeds s S := by
  have hfactor := dirac_factor_eq_one a ha hzero G
  by_cases hs : s = 1
  · subst s
    obtain ⟨N, C, hC⟩ :=
      dirac_capital_eventually_constant α a S G hfactor htail
    intro hsuccess
    obtain ⟨n, hn, hgt⟩ := hsuccess C N
    have hvalue : G.galeValue 1 G.start (prefixList S n) = C := by
      simp [WeightedGambler.galeValue, hC n hn]
    rw [hvalue] at hgt
    exact (lt_irrefl C hgt)
  · by_cases hbad : ∃ k : ℕ, S k ≠ a
    · obtain ⟨k, hk⟩ := hbad
      intro hsuccess
      obtain ⟨n, hn, hgt⟩ := hsuccess 0 (k + 1)
      have hvalue :=
        dirac_galeValue_zero_after_bad α a S hzero G hs k hk n hn
      rw [hvalue] at hgt
      exact (lt_irrefl 0 hgt)
    · have hall : ∀ k : ℕ, S k = a := by
        intro k
        by_contra hk
        exact hbad ⟨k, hk⟩
      intro hsuccess
      obtain ⟨n, _hn, hgt⟩ := hsuccess 1 0
      have hmass : α.wordMass (prefixList S n) = 1 := by
        apply dirac_wordMass_one_of_all_a α a ha
        intro c hc
        change c ∈ List.ofFn (fun i : Fin n => S i) at hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact hall i
      have hcapital : G.capital G.start (prefixList S n) = 1 := by
        apply dirac_capital_one_of_all_a a G hfactor G.start
          (prefixList S n)
        intro c hc
        change c ∈ List.ofFn (fun i : Fin n => S i) at hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact hall i
      have hvalue : G.galeValue s G.start (prefixList S n) = 1 := by
        simp [WeightedGambler.galeValue, hmass, hcapital]
      rw [hvalue] at hgt
      exact (lt_irrefl 1 hgt)

open Classical in
/-- If unsupported letters occur only finitely often, the ordinary
success-exponent set is empty. -/
private theorem dirac_successExponents_eq_empty {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → S n = a) :
    finiteStateSuccessExponents α S = ∅ := by
  ext s
  constructor
  · rintro ⟨_hs, Q, _hQ, G, _hRat, hsuccess⟩
    exact (dirac_no_galeSucceeds_of_eventually_a α a S ha hzero G s htail)
      hsuccess
  · simp

open Classical in
/-- If unsupported letters occur only finitely often, the strong
success-exponent set is empty as well. -/
private theorem dirac_strongSuccessExponents_eq_empty {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → S n = a) :
    finiteStateStrongSuccessExponents α S = ∅ := by
  ext s
  constructor
  · rintro ⟨_hs, Q, _hQ, G, _hRat, hstrong⟩
    exact (dirac_no_galeSucceeds_of_eventually_a α a S ha hzero G s htail)
      hstrong.succeeds
  · simp

open Classical in
/-- The explicit one-state strategy has unit multiplier on the supported
letter and multiplier two on every unsupported letter. -/
private theorem dirac_exists_strong_gambler_at_one {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (hInf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a) :
    ∃ G : WeightedGambler α Unit,
      G.RationalWagers ∧ G.GaleSucceedsStrongly 1 S := by
  let G : WeightedGambler α Unit := {
    step := fun _ _ => ()
    start := ()
    factor := fun _ c => if c = a then 1 else 2
    factor_nonneg := by
      intro q c
      split <;> norm_num
    fair := by
      intro q
      calc
        (∑ c : Fin b, α.prob c * (if c = a then 1 else 2)) =
            ∑ c : Fin b, (if c = a then α.prob a else 0) := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : c = a
          · subst c
            simp
          · simp [hc, hzero c hc]
        _ = 1 := by simp [ha]
  }
  have hrat : G.RationalWagers := by
    intro q c
    by_cases hc : c = a
    · subst c
      exact ⟨1, by simp [WeightedGambler.wager, G, ha]⟩
    · exact ⟨0, by simp [WeightedGambler.wager, G, hzero c hc]⟩
  have hfactor (q : Unit) (c : Fin b) :
      G.factor q c = if c = a then 1 else 2 := rfl
  have hcapital (n : ℕ) :
      G.capital G.start (prefixList S n) = (2 : ℝ) ^ diracBadCount S a n := by
    induction n with
    | zero =>
        simp [diracBadCount, WeightedGambler.capital]
    | succ n ih =>
        rw [G.capital_prefix_succ S G.start n, ih, diracBadCount_succ,
          hfactor]
        by_cases hn : S n = a
        · simp [hn]
        · simp [hn, pow_succ]
  have hvalue (n : ℕ) :
      G.galeValue 1 G.start (prefixList S n) =
        (2 : ℝ) ^ diracBadCount S a n := by
    simp [WeightedGambler.galeValue, hcapital n]
  have hfun :
      (fun n : ℕ => G.galeValue 1 G.start (prefixList S n)) =
        (fun n : ℕ => (2 : ℝ) ^ diracBadCount S a n) := by
    funext n
    exact hvalue n
  refine ⟨G, hrat, ?_⟩
  change Tendsto (fun n : ℕ => G.galeValue 1 G.start (prefixList S n))
    atTop atTop
  rw [hfun]
  exact
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (diracBadCount_tendsto S a hInf)

open Classical in
/-- Any ordinary success exponent for a Dirac law with infinitely many
unsupported input letters must equal one. -/
private theorem dirac_success_exponent_eq_one {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (hInf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a)
    {s : ℝ} (hs : s ∈ finiteStateSuccessExponents α S) : s = 1 := by
  rcases hs with ⟨_hs, Q, _hQ, G, _hRat, hsuccess⟩
  obtain ⟨k, _hk, hk⟩ := hInf 0
  by_contra hsne
  obtain ⟨n, hn, hgt⟩ := hsuccess 0 (k + 1)
  have hvalue := dirac_galeValue_zero_after_bad α a S hzero G hsne k hk n hn
  rw [hvalue] at hgt
  exact (lt_irrefl 0 hgt)

open Classical in
/-- Any strong success exponent for a Dirac law with infinitely many
unsupported input letters must equal one. -/
private theorem dirac_strongSuccess_exponent_eq_one {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (hInf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a)
    {s : ℝ} (hs : s ∈ finiteStateStrongSuccessExponents α S) : s = 1 := by
  rcases hs with ⟨hs0, Q, hQ, G, hRat, hstrong⟩
  exact dirac_success_exponent_eq_one α a S hzero hInf
    ⟨hs0, Q, hQ, G, hRat, hstrong.succeeds⟩

open Classical in
/-- With infinitely many unsupported input letters, the ordinary
success-exponent set is exactly the singleton containing one. -/
private theorem dirac_successExponents_eq_singleton {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (hInf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a) :
    finiteStateSuccessExponents α S = {1} := by
  ext s
  constructor
  · intro hs
    have hEq := dirac_success_exponent_eq_one α a S hzero hInf hs
    simp [hEq]
  · intro hs
    have hEq : s = 1 := by simpa using hs
    subst s
    obtain ⟨G, hrat, hstrong⟩ :=
      dirac_exists_strong_gambler_at_one α a S ha hzero hInf
    exact ⟨by norm_num, Unit, inferInstance, G, hrat, hstrong.succeeds⟩

open Classical in
/-- With infinitely many unsupported input letters, the strong
success-exponent set is exactly the singleton containing one. -/
private theorem dirac_strongSuccessExponents_eq_singleton {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (ha : α.prob a = 1)
    (hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0)
    (hInf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a) :
    finiteStateStrongSuccessExponents α S = {1} := by
  ext s
  constructor
  · intro hs
    have hEq := dirac_strongSuccess_exponent_eq_one α a S hzero hInf hs
    simp [hEq]
  · intro hs
    have hEq : s = 1 := by simpa using hs
    subst s
    obtain ⟨G, hrat, hstrong⟩ :=
      dirac_exists_strong_gambler_at_one α a S ha hzero hInf
    exact ⟨by norm_num, Unit, inferInstance, G, hrat, hstrong⟩

open Classical in
/-- For a Dirac reference law, both finite-state dimensions are one exactly
when unsupported letters occur infinitely often; otherwise both are zero.
This is the boundary classification accompanying the Section IV dimension
baseline of Huang–Lutz–Mayordomo–Stull.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (part). -/
theorem finiteStateDimension_dirac_classification {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (S : ℕ → Fin b)
    (ha : α.prob a = 1) :
    finiteStateDimension α S =
        (if ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a then 1 else 0) ∧
      finiteStateStrongDimension α S =
        (if ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a then 1 else 0) := by
  have hzero : ∀ c : Fin b, c ≠ a → α.prob c = 0 := by
    intro c hc
    have hsum := α.sum_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha] at hsum
    have h0 : ∑ x ∈ Finset.univ.erase a, α.prob x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => α.nonneg x)).mp h0 c
      (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
  classical
  by_cases hInf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S n ≠ a
  · have hOrd := dirac_successExponents_eq_singleton α a S ha hzero hInf
    have hStrong :=
      dirac_strongSuccessExponents_eq_singleton α a S ha hzero hInf
    constructor
    · rw [ite_eq_left hInf]
      simp [finiteStateDimension, hOrd]
    · rw [ite_eq_left hInf]
      simp [finiteStateStrongDimension, hStrong]
  · have htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → S n = a := by
      by_contra h
      push Not at h
      exact hInf h
    have hOrd := dirac_successExponents_eq_empty α a S ha hzero htail
    have hStrong := dirac_strongSuccessExponents_eq_empty α a S ha hzero htail
    constructor
    · rw [ite_eq_right hInf]
      simp [finiteStateDimension, hOrd]
    · rw [ite_eq_right hInf]
      simp [finiteStateStrongDimension, hStrong]

end
end Agafonov
