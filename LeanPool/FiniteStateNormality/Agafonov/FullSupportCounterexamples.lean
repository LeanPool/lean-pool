/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.SupportBoundaryExample
public import LeanPool.FiniteStateNormality.Agafonov.WeightedAgafonov
public import Mathlib.Data.Nat.Log

/-!
# Agafonov's and Postnikova's theorems fail without full support

Source: Xiang Huang, Jack H. Lutz, Elvira Mayordomo and Donald M. Stull, *Selection and
Agafonov's theorem* (manuscript, 2019; cited as HLMS), Section 2 (Theorem 2.3) and Section 3.2,
pp. 6–7. The completed paper assumes full support; its Examples 1 and 2 are the counterexamples
of this module.

The manuscript starts from an unrestricted letter law. Here the law is the point mass at `0`
(`SupportBoundaryExample.zeroLaw`). The input `markedStream` has ones exactly at the positions
`2^k` and `2^k + 1` for `k ≥ 3`, and zeros elsewhere.

* `markedStream_normal`: the input is normal for the point mass at `0`, because its ones have
  density zero (`isWeightedNormal_of_sparse_difference`);
* `prevOne`: the two-state selector that keeps a symbol exactly when the previous symbol is `1`;
* `prevOne_produces`, `prevOne_infiniteOutput`: the selector outputs `1010…` and never stops;
* `alternating_not_normal`: `1010…` is not normal for the point mass at `0`;
* `arbitrary_support_agafonov_false`: the arbitrary-support form of Agafonov's theorem is
  false. The full-support form is `Agafonov.weighted_agafonov`;
* `postnikova_forward_arbitrary_support_false`: the forward direction of Postnikova's theorem
  (Theorem 2.3) is false without full support, already for the suffix selector of the word `1`.
-/

@[expose] public section



namespace Agafonov
open Filter Topology

/-- If `p` implies `q ∨ r` on a list, the `p`-count is at most the sum of the other two. -/
theorem countP_le_countP_add {β : Type*} (l : List β) (p q r : β → Bool)
    (h : ∀ i ∈ l, p i = true → q i = true ∨ r i = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    have hpa := h a List.mem_cons_self
    simp only [List.countP_cons]
    by_cases hp : p a = true <;> by_cases hq : q a = true <;> by_cases hr : r a = true <;>
      simp_all <;> omega

/-- Windows at which two streams differ. -/
def differenceCount {b : ℕ} (x y : ℕ → Fin b) (L n : ℕ) : ℕ :=
  (List.range n).countP (fun i => decide (∃ j < L, x (i + j) ≠ y (i + j)))

/-- Two streams have the same block counts up to the windows at which they differ. -/
theorem blockCount_le_add_differenceCount {b : ℕ} (x y : ℕ → Fin b) (w : List (Fin b))
    (n : ℕ) : blockCount x w n ≤ blockCount y w n + differenceCount x y w.length n := by
  unfold blockCount differenceCount
  apply countP_le_countP_add
  intro i _ hi
  by_cases hd : ∃ j < w.length, x (i + j) ≠ y (i + j)
  · exact Or.inr (by simpa using hd)
  · left
    simp only [not_exists, not_and, not_not] at hd
    have he : prefixList (fun j => x (i + j)) w.length =
        prefixList (fun j => y (i + j)) w.length := by
      simp only [prefixList]
      exact List.ofFn_inj.mpr (funext fun j => hd j j.isLt)
    rw [← he]; exact hi

theorem differenceCount_comm {b : ℕ} (x y : ℕ → Fin b) (L n : ℕ) :
    differenceCount x y L n = differenceCount y x L n := by
  unfold differenceCount
  congr 1; funext i; simp only [ne_comm]

/-- Normality is unchanged by a change on windows of density zero. -/
theorem isWeightedNormal_of_sparse_difference {b : ℕ} (α : LetterDistribution b)
    {x y : ℕ → Fin b} (hy : IsWeightedNormal α y)
    (hd : ∀ L, Tendsto (fun n : ℕ => (differenceCount x y L n : ℝ) / n) atTop (𝓝 0)) :
    IsWeightedNormal α x := by
  intro w
  have hD := hd w.length
  have hY := hy w
  have hup : Tendsto (fun n : ℕ => (blockCount y w n : ℝ) / n +
      (differenceCount x y w.length n : ℝ) / n) atTop (𝓝 (α.wordMass w)) := by
    simpa using hY.add hD
  have hlo : Tendsto (fun n : ℕ => (blockCount y w n : ℝ) / n -
      (differenceCount x y w.length n : ℝ) / n) atTop (𝓝 (α.wordMass w)) := by
    simpa using hY.sub hD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun n => ?_) (fun n => ?_)
  · have h := blockCount_le_add_differenceCount y x w n
    rw [differenceCount_comm] at h
    have h' : (blockCount y w n : ℝ) ≤ blockCount x w n + differenceCount x y w.length n := by
      exact_mod_cast h
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · have h := blockCount_le_add_differenceCount x y w n
    have h' : (blockCount x w n : ℝ) ≤ blockCount y w n + differenceCount x y w.length n := by
      exact_mod_cast h
    rw [← add_div]
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg n)

namespace HLMSSupportExample
open SupportBoundaryExample

/-- The marked positions `2^k` and `2^k + 1`, `k ≥ 3`. -/
def IsMark (n : ℕ) : Prop := ∃ k, 3 ≤ k ∧ (n = 2 ^ k ∨ n = 2 ^ k + 1)

open Classical in
/-- Ones exactly at the marked positions. -/
noncomputable def markedStream (n : ℕ) : Fin 2 := if IsMark n then 1 else 0

/-- Two numbers `2^j + e` and `2^k + d` with `j, k ≥ 3` and `e, d ≤ 2` agree only trivially. -/
theorem pow_add_eq {j k e d : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k) (he : e ≤ 2) (hd : d ≤ 2)
    (h : 2 ^ j + e = 2 ^ k + d) : j = k ∧ e = d := by
  have h8j : 8 ≤ 2 ^ j := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h8k : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this; omega
  · subst heq; exact ⟨rfl, by omega⟩
  · have : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hgt
    rw [pow_succ] at this; omega

theorem markedStream_eq_one_iff (n : ℕ) : markedStream n = 1 ↔ IsMark n := by
  unfold markedStream; split <;> simp_all

theorem isMark_pow_add_one {k : ℕ} (hk : 3 ≤ k) : IsMark (2 ^ k + 1) := ⟨k, hk, Or.inr rfl⟩

theorem not_isMark_pow_add_two {k : ℕ} (hk : 3 ≤ k) : ¬ IsMark (2 ^ k + 2) := by
  rintro ⟨j, hj, h | h⟩
  · have := pow_add_eq (e := 0) (d := 2) hj hk (by norm_num) le_rfl (by omega); omega
  · have := pow_add_eq (e := 1) (d := 2) hj hk (by norm_num) le_rfl (by omega); omega

theorem eq_one_of_ne_zero' {t : Fin 2} (h : t ≠ 0) : t = 1 := by
  fin_cases t
  · exact absurd rfl h
  · rfl

/-- Windows of length `L` among the first `n` that meet a mark: at most `2L(log₂(n+L)+1)`. -/
theorem differenceCount_le (L n : ℕ) :
    differenceCount markedStream (fun _ => 0) L n ≤ L * ((Nat.log 2 (n + L) + 1) * 2) := by
  classical
  set S : Finset ℕ := (Finset.range L ×ˢ (Finset.range (Nat.log 2 (n + L) + 1) ×ˢ
    Finset.range 2)).image (fun t => 2 ^ t.2.1 + t.2.2 - t.1) with hS
  have hmem : ∀ i, i < n → (∃ j < L, markedStream (i + j) ≠ 0) → i ∈ S := by
    rintro i hi ⟨j, hj, hne⟩
    have hm := (markedStream_eq_one_iff (i + j)).mp (eq_one_of_ne_zero' hne)
    obtain ⟨k, -, hk⟩ := hm
    have hle : 2 ^ k ≤ n + L := by omega
    have hkl : k ≤ Nat.log 2 (n + L) := Nat.le_log_of_pow_le (by norm_num) hle
    rw [hS, Finset.mem_image]
    rcases hk with hk | hk
    · exact ⟨(j, k, 0), by simp; omega, by simp; omega⟩
    · exact ⟨(j, k, 1), by simp; omega, by simp; omega⟩
  unfold differenceCount
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  calc _ ≤ S.card := by
        apply Finset.card_le_card
        intro i hi
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
        exact hmem i hi.1 hi.2
    _ ≤ _ := by
        refine Finset.card_image_le.trans ?_
        simp [Finset.card_product]

theorem natLog_mul_log_two_le {N : ℕ} (hN : N ≠ 0) :
    (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
  have h := Nat.pow_log_le_self 2 hN
  have h' : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast h
  calc (Nat.log 2 N : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 N) := by
        rw [Real.log_pow]
    _ ≤ Real.log N := Real.log_le_log (by positivity) h'

theorem tendsto_log_add_div (L : ℕ) :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + L) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(L : ℝ)) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (L : ℝ) tendsto_natCast_atTop_atTop)
  refine h.congr fun n => ?_
  simp

/-- The marked windows have density zero. -/
theorem differenceCount_tendsto (L : ℕ) :
    Tendsto (fun n : ℕ => (differenceCount markedStream (fun _ => 0) L n : ℝ) / n)
      atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : Tendsto (fun n : ℕ => (2 * L / Real.log 2) * (Real.log ((n : ℝ) + L) / n) +
      (2 * L : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_log_add_div L).const_mul (2 * L / Real.log 2)).add
      ((tendsto_one_div_atTop_nhds_zero_nat).const_mul (2 * L : ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : n + L ≠ 0 := by omega
  have hc : (differenceCount markedStream (fun _ => 0) L n : ℝ) ≤
      L * ((Nat.log 2 (n + L) + 1) * 2) := by exact_mod_cast differenceCount_le L n
  have hl := natLog_mul_log_two_le hN
  push_cast at hl
  have hlog : (Nat.log 2 (n + L) : ℝ) ≤ Real.log ((n : ℝ) + L) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; exact hl
  rw [div_le_iff₀ hnR]
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc (differenceCount markedStream (fun _ => 0) L n : ℝ)
      ≤ L * ((Nat.log 2 (n + L) + 1) * 2) := hc
    _ ≤ L * ((Real.log ((n : ℝ) + L) / Real.log 2 + 1) * 2) := by gcongr
    _ = ((2 * L / Real.log 2) * (Real.log ((n : ℝ) + L) / n) +
        (2 * L : ℝ) * (1 / (n : ℝ))) * n := by
        field_simp

/-- **The input is generic.** The marked stream is normal for the point mass at `0`. -/
theorem markedStream_normal : IsWeightedNormal zeroLaw markedStream :=
  isWeightedNormal_of_sparse_difference zeroLaw zero_normal differenceCount_tendsto

/-- Keep a symbol exactly when the previous symbol is `1`. The state is the last symbol read. -/
def prevOne : Selector (Fin 2) (Fin 2) where
  step _ a := a
  keep q := q == 1
  start := 0

/-- The output after reading the first `n` input symbols. -/
noncomputable abbrev output (n : ℕ) : List (Fin 2) :=
  prevOne.select prevOne.start (prefixList markedStream n)

/-- `1010…`. -/
def alternating (i : ℕ) : Fin 2 := if i % 2 = 0 then 1 else 0

theorem prefixList_succ_tail {β : Type*} (x : ℕ → β) (n : ℕ) :
    prefixList x (n + 1) = prefixList x n ++ [x n] := by
  rw [prefix_add]; simp [prefixList]

/-- Whether the selector keeps input position `n`. -/
noncomputable abbrev keepsAt (n : ℕ) : Bool :=
  prevOne.keep (prevOne.run prevOne.start (prefixList markedStream n))

theorem output_succ (n : ℕ) :
    output (n + 1) = output n ++ (if keepsAt n then [markedStream n] else []) := by
  rw [output, prefixList_succ_tail, Selector.select_append]
  cases h : keepsAt n <;> simp_all [Selector.select]

theorem keepsAt_iff (n : ℕ) :
    keepsAt n = true ↔ ∃ k, 3 ≤ k ∧ (n = 2 ^ k + 1 ∨ n = 2 ^ k + 2) := by
  cases n with
  | zero =>
    simp only [keepsAt, prefixList, List.ofFn_zero, Selector.run_nil]
    simp only [prevOne, beq_iff_eq]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨k, -, h | h⟩ <;> exact absurd h.symm (Nat.succ_ne_zero _)
  | succ m =>
    rw [keepsAt, prefixList_succ_tail, Selector.run_append]
    simp only [prevOne, Selector.run, beq_iff_eq, markedStream_eq_one_iff, IsMark]
    constructor
    · rintro ⟨k, hk, h | h⟩ <;> exact ⟨k, hk, by omega⟩
    · rintro ⟨k, hk, h | h⟩ <;> exact ⟨k, hk, by omega⟩

/-- The output has odd length exactly after reading `2^k + 2` symbols. -/
theorem output_length_odd_iff (n : ℕ) :
    (output n).length % 2 = 1 ↔ ∃ k, 3 ≤ k ∧ n = 2 ^ k + 2 := by
  induction n with
  | zero =>
    simp only [output, prefixList, List.ofFn_zero, Selector.select_nil, List.length_nil]
    constructor
    · intro h; omega
    · rintro ⟨k, -, h⟩; exact absurd h.symm (Nat.succ_ne_zero _)
  | succ n ih =>
    rw [output_succ]
    by_cases hkp : keepsAt n = true
    · simp only [hkp, ite_true, List.length_append, List.length_singleton]
      obtain ⟨k, hk, h | h⟩ := (keepsAt_iff n).mp hkp
      · have hn : ¬ ∃ k', 3 ≤ k' ∧ n = 2 ^ k' + 2 := by
          rintro ⟨k', hk', h'⟩
          have := pow_add_eq (e := 1) (d := 2) hk hk' (by norm_num) le_rfl (by omega); omega
        have h0 : (output n).length % 2 = 0 := by
          have := mt ih.mp hn; omega
        exact ⟨fun _ => ⟨k, hk, by omega⟩, fun _ => by omega⟩
      · have h1 := ih.mpr ⟨k, hk, h⟩
        constructor
        · intro h2; omega
        · rintro ⟨k', hk', h'⟩
          have := pow_add_eq (e := 1) (d := 0) hk hk' (by norm_num) (by norm_num) (by omega)
          omega
    · simp only [hkp, Bool.false_eq_true, ite_false, List.append_nil]
      rw [ih]
      constructor
      · rintro ⟨k, hk, h⟩; exact absurd ((keepsAt_iff n).mpr ⟨k, hk, Or.inr h⟩) hkp
      · rintro ⟨k, hk, h⟩; exact absurd ((keepsAt_iff n).mpr ⟨k, hk, Or.inl (by omega)⟩) hkp

/-- **The selector outputs `1010…`.** -/
theorem prevOne_produces : prevOne.Produces markedStream alternating := by
  intro n
  change output n = prefixList alternating (output n).length
  induction n with
  | zero => simp [output, prefixList]
  | succ n ih =>
    rw [output_succ]
    by_cases hkp : keepsAt n = true
    · simp only [hkp, ite_true, List.length_append, List.length_singleton]
      rw [prefixList_succ_tail, ← ih]
      congr 2
      obtain ⟨k, hk, h | h⟩ := (keepsAt_iff n).mp hkp
      · have hn : ¬ ∃ k', 3 ≤ k' ∧ n = 2 ^ k' + 2 := by
          rintro ⟨k', hk', h'⟩
          have := pow_add_eq (e := 1) (d := 2) hk hk' (by norm_num) le_rfl (by omega); omega
        have h0 : (output n).length % 2 = 0 := by
          have := mt (output_length_odd_iff n).mp hn; omega
        rw [(markedStream_eq_one_iff n).mpr (h ▸ isMark_pow_add_one hk)]
        simp [alternating, h0]
      · have h1 := (output_length_odd_iff n).mpr ⟨k, hk, h⟩
        have hx : markedStream n = 0 := by
          unfold markedStream; rw [ite_eq_right (h ▸ not_isMark_pow_add_two hk)]
        rw [hx]; simp [alternating, h1]
    · simp only [hkp, Bool.false_eq_true, ite_false, List.append_nil]; exact ih

/-- **The selector never stops.** -/
theorem prevOne_infiniteOutput : prevOne.InfiniteOutput markedStream := by
  intro K
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨n, hn⟩ := ih
    set m := 2 ^ (n + 3) + 1 with hm
    have hnm : n ≤ m := by
      have : n + 3 < 2 ^ (n + 3) := Nat.lt_two_pow_self
      omega
    have hk : keepsAt m = true := (keepsAt_iff m).mpr ⟨n + 3, by omega, Or.inl rfl⟩
    refine ⟨m + 1, ?_⟩
    change K + 1 ≤ (output (m + 1)).length
    rw [output_succ]
    simp only [hk, ite_true, List.length_append, List.length_singleton]
    have := Selector.select_prefix_length_mono prevOne prevOne.start markedStream hnm
    change K ≤ (output n).length at hn
    change (output n).length ≤ (output m).length at this
    omega

theorem alternating_shift (m : ℕ) : (fun i => alternating (2 * m + i)) = alternating := by
  funext i; simp [alternating]

theorem alternating_blockCount (m : ℕ) : blockCount alternating [1] (2 * m) = m := by
  induction m with
  | zero => simp [blockCount]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, blockCount_add, ih, alternating_shift]
    rfl

/-- **The output is not generic.** `1010…` is not normal for the point mass at `0`. -/
theorem alternating_not_normal : ¬ IsWeightedNormal zeroLaw alternating := by
  intro h
  have h1 := h [1]
  rw [zero_wordMass] at h1
  have hne : [(1 : Fin 2)] ≠ List.replicate [(1 : Fin 2)].length 0 := by decide
  rw [ite_eq_right hne] at h1
  have hg : Tendsto (fun m : ℕ => 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * (m + 1))) tendsto_id
  have h2 := h1.comp hg
  have h3 : (fun m : ℕ => (blockCount alternating [1] (2 * (m + 1)) : ℝ) /
      ((2 * (m + 1) : ℕ) : ℝ)) = fun _ => (1 / 2 : ℝ) := by
    funext m
    rw [alternating_blockCount]
    push_cast
    field_simp
  have h4 : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 0) := by
    rw [← h3]; exact h2
  have := tendsto_nhds_unique tendsto_const_nhds h4
  norm_num at this

/-- **Checked counterexample (Section 3.2).** For the point mass at `0`, a normal input, a
two-state selector with infinite output, and a selected sequence that is not normal. -/
theorem agafonov_counterexample :
    IsWeightedNormal zeroLaw markedStream ∧ prevOne.InfiniteOutput markedStream ∧
      prevOne.Produces markedStream alternating ∧ ¬ IsWeightedNormal zeroLaw alternating :=
  ⟨markedStream_normal, prevOne_infiniteOutput, prevOne_produces, alternating_not_normal⟩

/-- **Section 3.2.** Agafonov's theorem for an unrestricted letter law, as the manuscript's
Section 3.2 sets it up, is false. Full support (`Agafonov.weighted_agafonov`) is needed. -/
theorem arbitrary_support_agafonov_false :
    ¬ ∀ {b : ℕ} {Q : Type} [Fintype Q] (α : LetterDistribution b) (M : Selector (Fin b) Q)
      {x y : ℕ → Fin b}, IsWeightedNormal α x → M.InfiniteOutput x → M.Produces x y →
        IsWeightedNormal α y :=
  fun h => alternating_not_normal
    (h zeroLaw prevOne markedStream_normal prevOne_infiniteOutput prevOne_produces)

/-- Two selectors related by a state map that commutes with reading and keeps the same keep
decisions select the same words. -/
theorem select_eq_of_simulation {β Q R : Type*} (M : Selector β Q) (N : Selector β R)
    (f : Q → R) (hstep : ∀ q a, f (M.step q a) = N.step (f q) a)
    (hkeep : ∀ q, N.keep (f q) = M.keep q) (q : Q) (u : List β) :
    N.select (f q) u = M.select q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [Selector.select, hkeep, ← hstep, ih]

/-- The literal suffix selector for the context `1` selects exactly what `prevOne` selects. -/
theorem suffixSelector_one_select (u : List (Fin 2)) :
    (suffixSelector ![(1 : Fin 2)]).select (suffixSelector ![(1 : Fin 2)]).start u =
      prevOne.select prevOne.start u := by
  cases u with
  | nil => rfl
  | cons a u =>
    have hsim := select_eq_of_simulation prevOne (suffixSelector ![(1 : Fin 2)])
      (fun p => ((0 : Fin 2), ![p]))
      (fun q a => by
        simp only [prevOne, suffixSelector, Selector.warmup, contextSelector]
        refine Prod.ext (Fin.ext rfl) ?_
        funext j; fin_cases j; simp [contextStep])
      (fun q => by
        simp only [prevOne, suffixSelector, Selector.warmup, contextSelector]
        fin_cases q <;> decide) a u
    have h1 : (suffixSelector ![(1 : Fin 2)]).select (suffixSelector ![(1 : Fin 2)]).start
        (a :: u) = (suffixSelector ![(1 : Fin 2)]).select ((0 : Fin 2), ![a]) u := by
      simp only [Selector.select, suffixSelector, Selector.warmup, contextSelector]
      have hc : contextStep ![(1 : Fin 2)] a = ![a] := by
        funext j; fin_cases j; simp [contextStep]
      simp [Fin.last, hc]
    have h2 : prevOne.select prevOne.start (a :: u) = prevOne.select a u := by
      simp [Selector.select, prevOne]
    rw [h1, h2]
    exact hsim

theorem suffixSelector_one_produces :
    (suffixSelector ![(1 : Fin 2)]).Produces markedStream alternating := by
  intro n
  rw [suffixSelector_one_select]
  exact prevOne_produces n

theorem suffixSelector_one_infiniteOutput :
    (suffixSelector ![(1 : Fin 2)]).InfiniteOutput markedStream := by
  intro k
  obtain ⟨n, hn⟩ := prevOne_infiniteOutput k
  exact ⟨n, by rw [suffixSelector_one_select]; exact hn⟩

/-- `1010…` is not even simply normal for the point mass at `0`. -/
theorem alternating_not_simply : ¬ IsSimplyWeightedNormal zeroLaw alternating := by
  intro h
  have h1 := h 1
  have hp : zeroLaw.prob 1 = 0 := by simp [zeroLaw]
  rw [hp] at h1
  have hg : Tendsto (fun m : ℕ => 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * (m + 1))) tendsto_id
  have h2 := h1.comp hg
  have h3 : (fun m : ℕ => (blockCount alternating [1] (2 * (m + 1)) : ℝ) /
      ((2 * (m + 1) : ℕ) : ℝ)) = fun _ => (1 / 2 : ℝ) := by
    funext m
    rw [alternating_blockCount]
    push_cast
    field_simp
  have h4 : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 0) := by
    rw [← h3]; exact h2
  have := tendsto_nhds_unique tendsto_const_nhds h4
  norm_num at this

/-- **HLMS Theorem 2.3, forward direction, without full support.** For the point mass at `0`
the marked stream is normal, but it is not a collective relative to the suffix rules: selection
after the context `1` is infinite and yields `1010…`, which is not simply normal. -/
theorem postnikova_forward_counterexample :
    IsWeightedNormal zeroLaw markedStream ∧
      (suffixSelector ![(1 : Fin 2)]).InfiniteOutput markedStream ∧
      (suffixSelector ![(1 : Fin 2)]).Produces markedStream alternating ∧
      ¬ IsSimplyWeightedNormal zeroLaw alternating :=
  ⟨markedStream_normal, suffixSelector_one_infiniteOutput, suffixSelector_one_produces,
    alternating_not_simply⟩

/-- The forward direction of HLMS Theorem 2.3 for an unrestricted letter law is false. -/
theorem postnikova_forward_arbitrary_support_false :
    ¬ ∀ {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b), IsWeightedNormal α x →
      ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b, (suffixSelector u).InfiniteOutput x →
        ∀ y : ℕ → Fin b, (suffixSelector u).Produces x y → IsSimplyWeightedNormal α y :=
  fun h => alternating_not_simply (h zeroLaw markedStream markedStream_normal 1 one_pos
    ![1] suffixSelector_one_infiniteOutput alternating suffixSelector_one_produces)

end HLMSSupportExample
end Agafonov
