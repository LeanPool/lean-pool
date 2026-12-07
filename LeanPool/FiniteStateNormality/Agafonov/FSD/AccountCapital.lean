/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.StatementsDLLM
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rational account capital

Dai, Lathrop, Lutz and Mayordomo (2004), Examples 3.5–3.6 and
Lemmas 3.7, 3.11, 4.1–4.2. Unit-seed multipliers compose across word
boundaries. The product of state spaces keeps the accounts independent.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

namespace Gambler

open Classical in
/-- The control state threads through a concatenation (DLLM, Section 3). -/
theorem runFrom_append (G : Gambler) (q : Fin G.states) (u v : Word) :
    G.runFrom q (u ++ v) = G.runFrom (G.runFrom q u) v :=
  List.foldl_append

open Classical in
/-- Unit-seed returns multiply across a concatenation (DLLM, Section 3). -/
theorem multiplier_append (G : Gambler) (j : Fin G.accounts) (q : Fin G.states)
    (u v : Word) :
    G.multiplier j q (u ++ v) =
      G.multiplier j q u * G.multiplier j (G.runFrom q u) v := by
  induction u generalizing q with
  | nil => simp [multiplier, runFrom]
  | cons a u ih =>
    simp only [List.cons_append, multiplier, runFrom, List.foldl_cons, ih, mul_assoc]

open Classical in
/-- Each account's return is nonnegative (DLLM, Section 3). -/
theorem multiplier_nonneg (G : Gambler) (j : Fin G.accounts) (q : Fin G.states) (w : Word) :
    0 ≤ G.multiplier j q w := by
  induction w generalizing q with
  | nil => exact zero_le_one
  | cons b w ih =>
    have h : 0 ≤ (if b then G.bet q j else 1 - G.bet q j) := by
      cases b
      · exact sub_nonneg.mpr (G.bet_mem q j).2
      · exact (G.bet_mem q j).1
    exact mul_nonneg (mul_nonneg (by norm_num) h) (ih _)

open Classical in
/-- Total capital is nonnegative (DLLM, Section 3). -/
theorem capital_nonneg (G : Gambler) (w : Word) : 0 ≤ G.capital w :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (G.seed_nonneg j) (G.multiplier_nonneg j G.start w))

open Classical in
/-- The two children have twice the total capital of their parent (DLLM, Section 3). -/
theorem capital_children (G : Gambler) (w : Word) :
    G.capital (w ++ [false]) + G.capital (w ++ [true]) = 2 * G.capital w := by
  unfold capital
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [multiplier_append, multiplier, Bool.false_eq_true, ite_false, ite_true, mul_one]
  ring

open Classical in
/-- The sole account index in a one-account gambler (DLLM, Section 4). -/
def sole (G : Gambler) (h : G.accounts = 1) : Fin G.accounts :=
  ⟨0, by rw [h]; exact Nat.zero_lt_succ 0⟩

open Classical in
/-- A one-account capital is the seed times that account's return (DLLM 4.2). -/
theorem capital_single (G : Gambler) (h : G.accounts = 1) (w : Word) :
    G.capital w = G.seed (G.sole h) * G.multiplier (G.sole h) G.start w := by
  unfold capital
  refine Finset.sum_eq_single (G.sole h) (fun j _ hne => ?_) (by simp)
  exact (hne (Fin.ext (by have := j.isLt; omega))).elim

open Classical in
/-- Isolate and retain the original seed of one account (DLLM, Section 4). -/
def account (G : Gambler) (j : Fin G.accounts) : Gambler where
  states := G.states
  accounts := 1
  positive := Nat.zero_lt_succ 0
  start := G.start
  step := G.step
  bet q _ := G.bet q j
  bet_mem q _ := G.bet_mem q j
  seed _ := G.seed j
  seed_nonneg _ := G.seed_nonneg j

open Classical in
private theorem account_return (G : Gambler) (j : Fin G.accounts) (i : Fin (G.account j).accounts)
    (q : Fin G.states) (w : Word) :
    (G.account j).multiplier i q w = G.multiplier j q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    simp only [multiplier]
    change _ * (G.account j).multiplier i (G.step q b) w = _ * _
    rw [ih]
    rfl

open Classical in
/-- Isolating an account preserves its balance on every word (DLLM, Section 4). -/
theorem account_capital (G : Gambler) (j : Fin G.accounts) (w : Word) :
    (G.account j).capital w = G.seed j * G.multiplier j G.start w := by
  rw [capital_single _ rfl]
  exact congrArg (fun r => G.seed j * r)
    (account_return G j ((G.account j).sole rfl) G.start w)

open Classical in
/-- The one-state neutral account with a prescribed nonnegative seed (DLLM, Section 3). -/
def neutral (c : ℚ) (hc : 0 ≤ c) : Gambler where
  states := 1
  accounts := 1
  positive := Nat.zero_lt_succ 0
  start := 0
  step _ _ := 0
  bet _ _ := 1 / 2
  bet_mem _ _ := by norm_num
  seed _ := c
  seed_nonneg _ := hc

open Classical in
private theorem neutral_return (c : ℚ) (hc : 0 ≤ c) (i q : Fin 1) (w : Word) :
    (neutral c hc).multiplier i q w = 1 := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    change 2 * (if b then (1/2 : ℚ) else 1 - 1/2) *
      (neutral c hc).multiplier i (0 : Fin 1) w = 1
    rw [ih]
    cases b <;> norm_num

open Classical in
/-- Neutral betting preserves the seed (DLLM, Section 3). -/
theorem neutral_capital (c : ℚ) (hc : 0 ≤ c) (w : Word) : (neutral c hc).capital w = c := by
  rw [capital_single _ rfl]
  exact (congrArg (fun r => c * r)
    (neutral_return c hc ((neutral c hc).sole rfl) (neutral c hc).start w)).trans
    (mul_one c)

open Classical in
private def pairState (G H : Gambler) :
    Fin G.states × Fin H.states ≃ Fin (G.states * H.states) :=
  finProdFinEquiv

open Classical in
private def pairedBet (G H : Gambler) (q : Fin G.states × Fin H.states) :
    Fin G.accounts ⊕ Fin H.accounts → ℚ
  | .inl j => G.bet q.1 j
  | .inr j => H.bet q.2 j

open Classical in
private def pairedSeed (G H : Gambler) : Fin G.accounts ⊕ Fin H.accounts → ℚ
  | .inl j => G.seed j
  | .inr j => H.seed j

open Classical in
private def paired (G H : Gambler) : Gambler where
  states := G.states * H.states
  accounts := G.accounts + H.accounts
  positive := Nat.add_pos_left G.positive _
  start := pairState G H (G.start, H.start)
  step q b :=
    let p := (pairState G H).symm q
    pairState G H (G.step p.1 b, H.step p.2 b)
  bet q j := pairedBet G H ((pairState G H).symm q) (finSumFinEquiv.symm j)
  bet_mem q j := by
    cases h : finSumFinEquiv.symm j with
    | inl i => exact G.bet_mem _ i
    | inr i => exact H.bet_mem _ i
  seed j := pairedSeed G H (finSumFinEquiv.symm j)
  seed_nonneg j := by
    cases h : finSumFinEquiv.symm j with
    | inl i => exact G.seed_nonneg i
    | inr i => exact H.seed_nonneg i

open Classical in
private theorem paired_return_left (G H : Gambler) (j : Fin G.accounts)
    (q : Fin G.states) (r : Fin H.states) (w : Word) :
    (paired G H).multiplier (finSumFinEquiv (.inl j)) (pairState G H (q,r)) w =
      G.multiplier j q w := by
  induction w generalizing q r with
  | nil => rfl
  | cons b w ih =>
    simp only [multiplier]
    have hstep : (paired G H).step (pairState G H (q,r)) b =
        pairState G H (G.step q b,H.step r b) := by
      simp only [paired, Equiv.symm_apply_apply]
    rw [hstep, ih]
    simp only [paired, Equiv.symm_apply_apply, pairedBet]

open Classical in
private theorem paired_return_right (G H : Gambler) (j : Fin H.accounts)
    (q : Fin G.states) (r : Fin H.states) (w : Word) :
    (paired G H).multiplier (finSumFinEquiv (.inr j)) (pairState G H (q,r)) w =
      H.multiplier j r w := by
  induction w generalizing q r with
  | nil => rfl
  | cons b w ih =>
    simp only [multiplier]
    have hstep : (paired G H).step (pairState G H (q,r)) b =
        pairState G H (G.step q b,H.step r b) := by
      simp only [paired, Equiv.symm_apply_apply]
    rw [hstep, ih]
    simp only [paired, Equiv.symm_apply_apply, pairedBet]

open Classical in
private theorem paired_capital (G H : Gambler) (w : Word) :
    (paired G H).capital w = G.capital w + H.capital w := by
  unfold capital
  let e : Fin G.accounts ⊕ Fin H.accounts ≃ Fin (G.accounts + H.accounts) := finSumFinEquiv
  let f (j : Fin (G.accounts + H.accounts)) :=
    (paired G H).seed j * (paired G H).multiplier j (paired G H).start w
  change (∑ j, f j) = _
  rw [← e.sum_comp f, Fintype.sum_sum_type]
  dsimp only [f, e]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _
  · rw [show (paired G H).start = pairState G H (G.start,H.start) from rfl, paired_return_left]
    simp [paired, pairedSeed]
  · rw [show (paired G H).start = pairState G H (G.start,H.start) from rfl, paired_return_right]
    simp [paired, pairedSeed]

open Classical in
private def funded (G : Gambler) (c : ℚ) (hc : 0 ≤ c) : Gambler :=
  { G with seed := fun j => c * G.seed j
           seed_nonneg := fun j => mul_nonneg hc (G.seed_nonneg j) }

open Classical in
private theorem funded_capital (G : Gambler) (c : ℚ) (hc : 0 ≤ c) (w : Word) :
    (funded G c hc).capital w = c * G.capital w := by
  simp only [capital, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (c * G.seed j) * (funded G c hc).multiplier j G.start w = _
  have h (q : Fin G.states) (v : Word) :
      (funded G c hc).multiplier j q v = G.multiplier j q v := by
    induction v generalizing q with
    | nil => rfl
    | cons a v ih =>
      change (2 * (if a then G.bet q j else 1 - G.bet q j)) *
        (funded G c hc).multiplier j (G.step q a) v =
        (2 * (if a then G.bet q j else 1 - G.bet q j)) * G.multiplier j (G.step q a) v
      rw [ih]
  rw [h, mul_assoc]

end Gambler

open Classical in
/-- The last-bit gambler yields the four stated balances (DLLM 3.5). -/
theorem lastBitExample_holds : lastBitExampleStatement := by
  unfold lastBitExampleStatement
  simp only [Gambler.capital_single _ (by rfl : lastBitGambler.accounts = 1)]
  change (1 : ℚ) * 1 = 1 ∧
    (1 : ℚ) * (2 * (2/3) * 1) = 4/3 ∧
    (1 : ℚ) * (2 * (2/3) * (2 * (1/3) * 1)) = 8/9 ∧
    (1 : ℚ) * (2 * (2/3) * (2 * (1/3) * (2 * (1 - 1/3) * 1))) = 32/27
  norm_num

open Classical in
/-- The two accounts in the opposite-bet example each start with half a unit (DLLM 3.6). -/
theorem opposite_capital_eq (w : Word) :
    oppositeBets.capital w =
      (1/2 : ℚ) * oppositeBets.multiplier (0 : Fin 2) (0 : Fin 1) w +
        (1/2 : ℚ) * oppositeBets.multiplier (1 : Fin 2) (0 : Fin 1) w := by
  change (∑ j : Fin 2, (1/2 : ℚ) * oppositeBets.multiplier j (0 : Fin 1) w) = _
  rw [Fin.sum_univ_two]

open Classical in
/-- Opposite initial wagers yield the four stated balances (DLLM 3.6). -/
theorem oppositeBetsExample_holds : oppositeBetsExampleStatement := by
  unfold oppositeBetsExampleStatement
  simp only [opposite_capital_eq]
  change (1/2 : ℚ) * (2 * (1 - 1/3) * (2 * (1 - 1/3) * 1)) +
      (1/2 : ℚ) * (2 * (1 - 2/3) * (2 * (1 - 2/3) * 1)) = 10/9 ∧
    (1/2 : ℚ) * (2 * (1/3) * (2 * (1/3) * 1)) +
      (1/2 : ℚ) * (2 * (2/3) * (2 * (2/3) * 1)) = 10/9 ∧
    (1/2 : ℚ) * (2 * (1 - 1/3) * 1) + (1/2 : ℚ) * (2 * (1 - 2/3) * 1) = 1 ∧
    (1/2 : ℚ) * (2 * (1/3) * 1) + (1/2 : ℚ) * (2 * (2/3) * 1) = 1
  norm_num

open Classical in
/-- A product control adds the two independent capital processes (DLLM 3.7). -/
theorem addAccounts_holds : addAccountsStatement := by
  intro G H
  exact ⟨G.paired H, rfl, rfl, G.paired_capital H⟩

open Classical in
/-- Positive rational wagers approximate the original per-letter returns
while preserving the initial capital (DLLM 3.11). -/
theorem positiveApproximation_preserving_initial_capital (G : Gambler)
    (hone : G.accounts = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Gambler, H.accounts = 1 ∧ H.nonvanishing ∧ H.capital [] = G.capital [] ∧
      ∀ w, (2 : ℝ) ^ (-ε * w.length) * G.capital w ≤ H.capital w := by
  let a := (2 : ℝ) ^ (-ε)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have haone : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)
  have hi (q : Fin G.states) (j : Fin G.accounts) :
      a * (G.bet q j : ℝ) < 1 - a * (1 - (G.bet q j : ℝ)) := by linarith
  choose p hplo hphi using fun q j => exists_rat_btwn (hi q j)
  have hmem (q : Fin G.states) (j : Fin G.accounts) :
      0 < p q j ∧ p q j < 1 := by
    have hglo : 0 ≤ (G.bet q j : ℝ) := by exact_mod_cast (G.bet_mem q j).1
    have hghi : (G.bet q j : ℝ) ≤ 1 := by exact_mod_cast (G.bet_mem q j).2
    constructor
    · exact_mod_cast (mul_nonneg ha.le hglo).trans_lt (hplo q j)
    · exact_mod_cast (hphi q j).trans_le (sub_le_self _ (mul_nonneg ha.le (sub_nonneg.mpr hghi)))
  let H : Gambler :=
    { G with bet := p
             bet_mem := fun q j => ⟨(hmem q j).1.le, (hmem q j).2.le⟩ }
  have hfac (q : Fin G.states) (j : Fin G.accounts) (b : Bool) :
      a * (2 * (if b then (G.bet q j : ℝ) else 1 - G.bet q j)) ≤
        2 * (if b then (p q j : ℝ) else 1 - p q j) := by
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      linarith [hphi q j]
    · simp only [ite_true]
      linarith [hplo q j]
  have hret (j : Fin G.accounts) (q : Fin G.states) (w : Word) :
      (2 : ℝ) ^ (-ε * w.length) * (G.multiplier j q w : ℝ) ≤ H.multiplier j q w := by
    induction w generalizing q with
    | nil => simp [Gambler.multiplier]
    | cons b w ih =>
      simp only [Gambler.multiplier, Rat.cast_mul, Rat.cast_ofNat, List.length_cons,
        Nat.cast_succ, mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hcast (x : ℚ) : ((if b then x else 1 - x : ℚ) : ℝ) =
          if b then (x : ℝ) else 1 - x := by cases b <;> simp
      rw [hcast, hcast]
      change _ ≤ 2 * (if b then (p q j : ℝ) else 1 - p q j) *
        (H.multiplier j (G.step q b) w : ℝ)
      calc
        _ = (a * (2 * (if b then (G.bet q j : ℝ) else 1 - G.bet q j))) *
            ((2 : ℝ) ^ (-ε * w.length) * (G.multiplier j (G.step q b) w : ℝ)) := by
              dsimp [a]
              ring
        _ ≤ _ := mul_le_mul (hfac q j b) (ih _) (by
          have hh : 0 ≤ (G.multiplier j (G.step q b) w : ℝ) := by
            exact_mod_cast G.multiplier_nonneg j (G.step q b) w
          positivity) (by
            cases b
            · simp only [Bool.false_eq_true, ite_false]
              have hp : (p q j : ℝ) ≤ 1 := by exact_mod_cast (hmem q j).2.le
              positivity
            · simp only [ite_true]
              have hp : 0 ≤ (p q j : ℝ) := by exact_mod_cast (hmem q j).1.le
              positivity)
  have hseed : H.capital [] = G.capital [] := rfl
  refine ⟨H, hone, hmem, hseed, fun w => ?_⟩
  simp only [Gambler.capital, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hret j G.start w) (by exact_mod_cast G.seed_nonneg j)

open Classical in
/-- Positive rational wagers approximate the original per-letter returns (DLLM 3.11). -/
theorem positiveApproximation_holds : positiveApproximationStatement := by
  intro G hone ε hε
  obtain ⟨H, hH, hpos, _, hcap⟩ := positiveApproximation_preserving_initial_capital G hone ε hε
  exact ⟨H, hH, hpos, hcap⟩

open Classical in
/-- Nonnegative rational linear combinations are realized by one multi-account machine (DLLM 4.1).
-/
theorem linearCombination_holds : linearCombinationStatement := by
  intro s _ n G c hc
  have h (n : ℕ) (G : Fin n → Gambler) (c : Fin n → ℚ) (hc : ∀ i, 0 ≤ c i) :
      ∃ H : Gambler, ∀ w, H.capital w = ∑ i, c i * (G i).capital w := by
    induction n with
    | zero =>
      exact ⟨Gambler.neutral 0 le_rfl, fun w => by rw [Gambler.neutral_capital]; simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih (G ∘ Fin.succ) (c ∘ Fin.succ) (fun i => hc i.succ)
      let L := (G 0).funded (c 0) (hc 0)
      obtain ⟨H, _, _, hH⟩ := addAccounts_holds L K
      exact ⟨H, fun w => by rw [hH, hK, Gambler.funded_capital, Fin.sum_univ_succ]; rfl⟩
  obtain ⟨H, hH⟩ := h n G c hc
  refine ⟨H, fun w => ?_⟩
  simp only [Gambler.gale, hH, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

open Classical in
/-- Each positive-parent ratio is one of the finitely many state wagers (DLLM 4.2). -/
theorem finiteRatios_holds : finiteRatiosStatement := by
  intro G h
  apply (Set.finite_range (fun q => 2 * G.bet q (G.sole h))).subset
  rintro r ⟨w, hpos, rfl⟩
  refine ⟨G.runFrom G.start w, ?_⟩
  have he : G.capital (w ++ [true]) =
      (2 * G.bet (G.runFrom G.start w) (G.sole h)) * G.capital w := by
    simp only [G.capital_single h, G.multiplier_append, Gambler.multiplier, ite_true, mul_one]
    ring
  rw [he, mul_div_cancel_right₀ _ hpos.ne']


end Agafonov.FSD
