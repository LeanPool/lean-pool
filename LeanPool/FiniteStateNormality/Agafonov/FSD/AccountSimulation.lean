/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SetDimension
public import Mathlib.Data.Fintype.Sigma

/-!
# Reset simulation by a single account

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 4.5–4.6.
The simulated wager is the conditional wager of a fresh equal-weight
mixture within each block. Its capital pays for each reset and for
at most one partial block.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

noncomputable section

namespace Compressor

open Classical in
/-- Read the word stored in a partial block (DLLM 4.5 and 7.8). -/
def Buffer.word {m : ℕ} (z : Buffer m) : Word := List.ofFn z.2

open Classical in
/-- Store a word shorter than a block (DLLM 4.5 and 7.8). -/
def Buffer.ofWord {m : ℕ} (u : Word) (h : u.length < m) : Buffer m :=
  ⟨⟨u.length, h⟩, u.get⟩

open Classical in
/-- Reading a stored word recovers it (DLLM 4.5 and 7.8). -/
@[simp] theorem Buffer.word_ofWord {m : ℕ} (u : Word) (h : u.length < m) :
    (Buffer.ofWord u h).word = u := List.ofFn_get u

open Classical in
/-- The stored word is shorter than a block (DLLM 4.5 and 7.8). -/
theorem Buffer.word_length_lt {m : ℕ} (z : Buffer m) : z.word.length < m := by
  simpa only [Buffer.word, List.length_ofFn] using z.1.isLt

open Classical in
/-- There are exactly `2^m - 1` incomplete binary blocks (DLLM 4.5 and 7.8). -/
theorem buffer_card (m : ℕ) : Fintype.card (Buffer m) = 2 ^ m - 1 := by
  change Fintype.card (Σ n : Fin m, Fin n.val → Bool) = _
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hp : 0 < (2 : ℕ)^m := by positivity
    omega

end Compressor

open Compressor (Buffer buffer_card)

open Classical in
private def mixture (G : Gambler) (q : Fin G.states) (u : Word) : ℚ :=
  (∑ j, G.multiplier j q u) / (G.accounts : ℚ)

open Classical in
private theorem account_count_pos (G : Gambler) : 0 < (G.accounts : ℚ) := by
  exact_mod_cast G.positive

open Classical in
private theorem mixture_nonneg (G : Gambler) (q : Fin G.states) (u : Word) :
    0 ≤ mixture G q u :=
  div_nonneg (Finset.sum_nonneg (fun j _ => G.multiplier_nonneg j q u))
    (account_count_pos G).le

open Classical in
private theorem mixture_nil (G : Gambler) (q : Fin G.states) : mixture G q [] = 1 := by
  simp only [mixture, Gambler.multiplier, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact div_self (account_count_pos G).ne'

open Classical in
private theorem mixture_children (G : Gambler) (q : Fin G.states) (u : Word) :
    mixture G q (u ++ [false]) + mixture G q (u ++ [true]) = 2 * mixture G q u := by
  simp only [mixture, ← add_div, ← mul_div_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Gambler.multiplier_append, Gambler.multiplier, Bool.false_eq_true, ite_false,
    ite_true, mul_one]
  ring

open Classical in
private theorem return_le_count_mul_mixture (G : Gambler) (q : Fin G.states)
    (j : Fin G.accounts) (u : Word) : G.multiplier j q u ≤ (G.accounts : ℚ) * mixture G q u := by
  have h := Finset.single_le_sum (f := fun i => G.multiplier i q u)
    (fun i _ => G.multiplier_nonneg i q u) (Finset.mem_univ j)
  unfold mixture
  rwa [mul_comm, div_mul_cancel₀ _ (account_count_pos G).ne']

open Classical in
private def resetBet (G : Gambler) (q : Fin G.states) (u : Word) : ℚ :=
  if 0 < mixture G q u then mixture G q (u ++ [true]) / (2 * mixture G q u) else 1/2

open Classical in
private theorem resetBet_mem (G : Gambler) (q : Fin G.states) (u : Word) :
    0 ≤ resetBet G q u ∧ resetBet G q u ≤ 1 := by
  unfold resetBet
  split
  · rename_i hp
    have hd : 0 < 2 * mixture G q u := mul_pos (by norm_num) hp
    refine ⟨div_nonneg (mixture_nonneg G q _) hd.le, (div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul, ← mixture_children]
    exact le_add_of_nonneg_left (mixture_nonneg G q _)
  · norm_num

open Classical in
private theorem reset_telescope (G : Gambler) (q : Fin G.states) (u : Word) (b : Bool) :
    mixture G q u * (2 * (if b then resetBet G q u else 1 - resetBet G q u)) =
      mixture G q (u ++ [b]) := by
  have hsum := mixture_children G q u
  unfold resetBet
  by_cases hp : 0 < mixture G q u
  · rw [ite_eq_left hp]
    have hcancel : 2 * mixture G q u *
        (mixture G q (u ++ [true]) / (2 * mixture G q u)) =
          mixture G q (u ++ [true]) :=
      mul_div_cancel₀ _ (mul_pos (by norm_num) hp).ne'
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      linear_combination -hsum - hcancel
    · simp only [ite_true]
      linear_combination hcancel
  · have hz : mixture G q u = 0 := le_antisymm (le_of_not_gt hp) (mixture_nonneg G q u)
    have hfalse := mixture_nonneg G q (u ++ [false])
    have htrue := mixture_nonneg G q (u ++ [true])
    cases b <;> simp only [hz, zero_mul] <;> linarith

open Classical in
private def resetState (G : Gambler) (m : ℕ) :
    Fin G.states × Buffer m ≃ Fin (Fintype.card (Fin G.states × Buffer m)) :=
  Fintype.equivFin _

open Classical in
private def emptyBuffer {m : ℕ} (hm : 0 < m) : Buffer m :=
  Buffer.ofWord [] hm

open Classical in
private def simulator (G : Gambler) {m : ℕ} (hm : 0 < m) : Gambler where
  states := Fintype.card (Fin G.states × Buffer m)
  accounts := 1
  positive := Nat.zero_lt_succ 0
  start := resetState G m (G.start, emptyBuffer hm)
  step p b :=
    let (q, z) := (resetState G m).symm p
    let u := z.word ++ [b]
    if h : u.length < m then resetState G m (q, Buffer.ofWord u h)
    else resetState G m (G.runFrom q u, emptyBuffer hm)
  bet p _ :=
    let (q, z) := (resetState G m).symm p
    resetBet G q z.word
  bet_mem p _ := resetBet_mem G ((resetState G m).symm p).1 ((resetState G m).symm p).2.word
  seed _ := 1
  seed_nonneg _ := zero_le_one

open Classical in
private theorem sim_bet (G : Gambler) {m : ℕ} (hm : 0 < m)
    (q : Fin G.states) (z : Buffer m) (j : Fin (simulator G hm).accounts) :
    (simulator G hm).bet (resetState G m (q,z)) j = resetBet G q z.word := by
  simp only [simulator, Equiv.symm_apply_apply]

open Classical in
private theorem sim_step (G : Gambler) {m : ℕ} (hm : 0 < m)
    (q : Fin G.states) (z : Buffer m) (b : Bool) :
    (simulator G hm).step (resetState G m (q,z)) b =
      if h : (z.word ++ [b]).length < m then
        resetState G m (q, Buffer.ofWord (z.word ++ [b]) h)
      else resetState G m (G.runFrom q (z.word ++ [b]), emptyBuffer hm) := by
  simp only [simulator, Equiv.symm_apply_apply]

open Classical in
private theorem sim_local (G : Gambler) {m : ℕ} (hm : 0 < m) (q : Fin G.states)
    (u : Word) (hu : u.length ≤ m) (j : Fin (simulator G hm).accounts) :
    (simulator G hm).multiplier j (resetState G m (q, emptyBuffer hm)) u = mixture G q u ∧
    (simulator G hm).runFrom (resetState G m (q, emptyBuffer hm)) u =
      if h : u.length < m then resetState G m (q, Buffer.ofWord u h)
      else resetState G m (G.runFrom q u, emptyBuffer hm) := by
  induction u using List.reverseRecOn with
  | nil =>
    simp only [Gambler.multiplier, mixture_nil, Gambler.runFrom, List.foldl_nil,
      List.length_nil, dite_eq_left hm, emptyBuffer]
    exact ⟨True.intro, rfl⟩
  | append_singleton u b ih =>
    have hlen : u.length < m := by
      rw [List.length_append, List.length_singleton] at hu
      omega
    obtain ⟨hret, hrun⟩ := ih hlen.le
    rw [dite_eq_left hlen] at hrun
    constructor
    · erw [Gambler.multiplier_append (simulator G hm) j
        (resetState G m (q, emptyBuffer hm)) u [b], hret, hrun]
      change mixture G q u *
        (2 * (if b then (simulator G hm).bet (resetState G m (q, Buffer.ofWord u hlen)) j
          else 1 - (simulator G hm).bet (resetState G m (q, Buffer.ofWord u hlen)) j) * 1) = _
      erw [sim_bet G hm q (Buffer.ofWord u hlen) j, Buffer.word_ofWord, mul_one]
      exact reset_telescope G q u b
    · erw [Gambler.runFrom_append (simulator G hm) (resetState G m (q, emptyBuffer hm))
        u [b], hrun]
      change (simulator G hm).step (resetState G m (q, Buffer.ofWord u hlen)) b = _
      erw [sim_step G hm q (Buffer.ofWord u hlen) b, Buffer.word_ofWord]

open Classical in
private theorem sim_dominates_return (G : Gambler) {m : ℕ} (hm : 0 < m)
    (i : Fin G.accounts) (j : Fin (simulator G hm).accounts)
    (q : Fin G.states) (w : Word) :
    G.multiplier i q w ≤ (G.accounts : ℚ) ^ (w.length / m + 1) *
      (simulator G hm).multiplier j (resetState G m (q, emptyBuffer hm)) w := by
  induction hw : w.length using Nat.strong_induction_on generalizing w q with
  | ind n ih =>
    by_cases hshort : w.length < m
    · have hn : n < m := hw ▸ hshort
      rw [Nat.div_eq_of_lt hn, zero_add, pow_one, (sim_local G hm q w hshort.le j).1]
      exact return_le_count_mul_mixture G q i w
    · let u := w.take m
      let v := w.drop m
      have hu : u.length = m := by
        simp only [u, List.length_take]
        exact min_eq_left (le_of_not_gt hshort)
      have hjoin : u ++ v = w := List.take_append_drop m w
      have hlen : m + v.length = w.length := by
        simpa only [List.length_append, hu] using congrArg List.length hjoin
      have hlt : v.length < n := by omega
      obtain ⟨hret, hrun⟩ := sim_local G hm q u hu.le j
      rw [dite_eq_right (by rw [hu]; exact lt_irrefl m)] at hrun
      have ihv := ih v.length hlt (G.runFrom q u) v rfl
      have hdiv : w.length / m = v.length / m + 1 := by
        rw [← hlen, Nat.add_comm m, Nat.add_div_right _ hm]
      rw [← hw, hdiv, pow_succ, ← hjoin]
      erw [Gambler.multiplier_append G i q u v,
        Gambler.multiplier_append (simulator G hm) j (resetState G m (q, emptyBuffer hm)) u v,
        hret, hrun]
      calc
        _ ≤ ((G.accounts : ℚ) * mixture G q u) *
            ((G.accounts : ℚ) ^ (v.length / m + 1) *
              (simulator G hm).multiplier j (resetState G m (G.runFrom q u, emptyBuffer hm)) v) :=
          mul_le_mul (return_le_count_mul_mixture G q i u) ihv
            (G.multiplier_nonneg i _ _) (mul_nonneg (account_count_pos G).le (mixture_nonneg G q u))
        _ = _ := by ring

open Classical in
private theorem sim_dominates_capital (G : Gambler) {m : ℕ} (hm : 0 < m) (w : Word) :
    G.capital w ≤ (∑ i, G.seed i) * (G.accounts : ℚ) ^ (w.length / m + 1) *
      (simulator G hm).capital w := by
  let H := simulator G hm
  let j := H.sole rfl
  have hH : H.capital w = H.multiplier j (resetState G m (G.start, emptyBuffer hm)) w := by
    rw [H.capital_single rfl]
    exact one_mul _
  change G.capital w ≤ _ * H.capital w
  rw [hH, Gambler.capital, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sim_dominates_return G hm i j G.start w) (G.seed_nonneg i)

open Classical in
private theorem power_allowance (G : Gambler) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hk : (G.accounts : ℝ) ≤ (2 : ℝ) ^ (ε * m)) (n : ℕ) :
    (G.accounts : ℝ) ^ (n / m + 1) ≤ (G.accounts : ℝ) * (2 : ℝ) ^ (ε * n) := by
  have hq : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have hup : (G.accounts : ℝ) ^ (n / m) ≤ (2 : ℝ) ^ (ε * n) := by
    calc
      _ ≤ ((2 : ℝ) ^ (ε * m)) ^ (n / m) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
      _ = (2 : ℝ) ^ (ε * (((n / m : ℕ) : ℝ) * m)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hq hε.le)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg _)

open Classical in
private theorem sim_dominates_gale (G : Gambler) {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hk : (G.accounts : ℝ) ≤ (2 : ℝ) ^ (ε * m)) (s : ℝ) (w : Word) :
    G.gale s w ≤ ((∑ i, (G.seed i : ℝ)) * G.accounts) * (simulator G hm).gale (s + ε) w := by
  have hc : (G.capital w : ℝ) ≤ (∑ i, (G.seed i : ℝ)) *
      (G.accounts : ℝ) ^ (w.length / m + 1) * ((simulator G hm).capital w : ℝ) := by
    exact_mod_cast sim_dominates_capital G hm w
  have hseed : 0 ≤ ∑ i, (G.seed i : ℝ) :=
    Finset.sum_nonneg (fun i _ => by exact_mod_cast G.seed_nonneg i)
  have hcapital : 0 ≤ ((simulator G hm).capital w : ℝ) := by
    exact_mod_cast (simulator G hm).capital_nonneg w
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hpow := power_allowance G m hε hk w.length
  rw [Gambler.gale, (simulator G hm).gale_rescale s (s+ε), Gambler.gale,
    show s + ε - s = ε by ring]
  calc
    _ ≤ (2 : ℝ) ^ ((s - 1) * w.length) * ((∑ i, (G.seed i : ℝ)) *
        (G.accounts : ℝ) ^ (w.length / m + 1) * ((simulator G hm).capital w : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg h₂.le _)
    _ ≤ (2 : ℝ) ^ ((s - 1) * w.length) * ((∑ i, (G.seed i : ℝ)) *
        ((G.accounts : ℝ) * (2 : ℝ) ^ (ε * w.length)) * ((simulator G hm).capital w : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hseed) hcapital) (Real.rpow_nonneg h₂.le _)
    _ = _ := by ring

open Classical in
/-- One reset account simulates the success of all original accounts (DLLM 4.5). -/
theorem accountSimulation_holds : accountSimulationStatement := by
  intro G ε hε _
  let m := max 1 ⌈Real.logb 2 G.accounts / ε⌉₊
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hceil : Real.logb 2 G.accounts / ε ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.logb 2 G.accounts / ε⌉₊)
  have hk : (G.accounts : ℝ) ≤ (2 : ℝ) ^ (ε * m) := by
    have hlog := (div_le_iff₀ hε).mp hceil
    rw [mul_comm ε]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast G.positive)).mp hlog
  refine ⟨simulator G hm, ?_, rfl, ?_⟩
  · change Fintype.card (Fin G.states × Buffer m) = _
    rw [Fintype.card_prod, Fintype.card_fin, buffer_card]
  · intro s _ S h M N
    let c : ℝ := (∑ i, (G.seed i : ℝ)) * G.accounts
    have hc : 0 ≤ c := mul_nonneg
      (Finset.sum_nonneg (fun i _ => by exact_mod_cast G.seed_nonneg i)) (Nat.cast_nonneg _)
    obtain ⟨n, hn, hv⟩ := h (c * M) N
    refine ⟨n, hn, lt_of_mul_lt_mul_left ?_ hc⟩
    exact hv.trans_le (sim_dominates_gale G hm hε hk s (pref S n))

open Classical in
/-- One-account success exponents for classes of binary streams (DLLM 4.6). -/
def oneAccountExponents (X : Set Sequence) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ G : Gambler, G.accounts = 1 ∧ ∀ S ∈ X, Succeeds (G.gale s) S}

open Classical in
/-- Above the dimension a single account can succeed on the entire class (DLLM 4.6). -/
theorem mem_oneAccountExponents_of_dim_lt {X : Set Sequence} {t : ℝ} (ht : paperDim X < t) :
    t ∈ oneAccountExponents X := by
  by_cases h : 1 < t
  · exact ⟨(zero_le_one.trans h.le), Gambler.neutral 1 zero_le_one, rfl,
      fun S _ => neutral_succeeds h S⟩
  · let s := (paperDim X + t) / 2
    let ε := t - s
    have hds : paperDim X < s := by dsimp [s]; linarith
    have hs : 0 < s := (paperDim_nonneg X).trans_lt hds
    have hst : s < t := by dsimp [s]; linarith
    have hε : 0 < ε := sub_pos.mpr hst
    have hε' : ε < 1 := by dsimp [ε]; linarith [le_of_not_gt h]
    obtain ⟨_, G, hG⟩ := mem_exponents_of_dim_lt hds
    obtain ⟨H, _, hH, hsim⟩ := accountSimulation_holds G ε hε hε'
    refine ⟨(hs.trans hst).le, H, hH, fun S hS => ?_⟩
    have he : s + ε = t := by dsimp [ε]; ring
    rw [← he]
    exact hsim s ⟨hs.le, hst.le.trans (le_of_not_gt h)⟩ S (hG S hS)

open Classical in
/-- Restricting to a single account preserves every class dimension (DLLM 4.6). -/
theorem oneAccountDimension_holds : oneAccountDimensionStatement := by
  intro X
  change sInf (oneAccountExponents X) = paperDim X
  have hs : oneAccountExponents X ⊆ exponents X := by
    rintro s ⟨hs, G, _, hG⟩
    exact ⟨hs, G, hG⟩
  have hne : (oneAccountExponents X).Nonempty :=
    ⟨2, mem_oneAccountExponents_of_dim_lt ((paperDim_le_one X).trans_lt (by norm_num))⟩
  refine le_antisymm ?_ (csInf_le_csInf (exponents_bddBelow X) hne hs)
  apply le_of_forall_pos_le_add
  intro η hη
  exact csInf_le ((exponents_bddBelow X).mono hs)
    (mem_oneAccountExponents_of_dim_lt (lt_add_of_pos_right _ hη))


end

end Agafonov.FSD
