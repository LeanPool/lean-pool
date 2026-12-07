/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SlidingSum
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
## Finite-state likelihood of the sliding block sample

Mixing the word law over initial states bounds the observed average
block log wager by the negative empirical entropy plus a state-count term.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open scoped BigOperators
noncomputable section
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- The fair wager product along a finite trajectory. -/
def stateWordLaw (G : WeightedGambler α Q) (q : Q) : List (Fin b)→ℝ
  | [] => 1
  | a::w => G.wager q a * stateWordLaw G (G.step q a) w

/-- A gambler's word likelihood equals source mass times capital. -/
theorem stateWordLaw_eq_capital (G : WeightedGambler α Q) (q : Q) (w : List (Fin b)) :
    stateWordLaw G q w=α.wordMass w * G.capital q w := by
  induction w generalizing q with
  | nil => simp [stateWordLaw,WeightedGambler.capital]
  | cons a w ih =>
    rw [stateWordLaw,ih,LetterDistribution.wordMass_cons,WeightedGambler.capital]
    unfold WeightedGambler.wager
    ring

private theorem stateWordLaw_nonneg (G : WeightedGambler α Q) (q : Q) (w : List (Fin b)) :
    0 ≤ stateWordLaw G q w := by
  induction w generalizing q with
  | nil => exact zero_le_one
  | cons a w ih =>
    exact mul_nonneg (mul_nonneg (α.nonneg a) (G.factor_nonneg q a)) (ih _)

private def wordByHead {A : Type*} (n : ℕ) :
    (A × (Fin n→A)) ≃ (Fin (n+1)→A) where
  toFun z := Fin.cons z.1 z.2
  invFun w := (w 0,fun i => w i.succ)
  left_inv z := by simp
  right_inv w := by
    funext j
    refine Fin.cases ?_ (fun i=> ?_) j <;> simp

/-- The block wager product is a probability distribution for each
fixed starting state, including when some wagers vanish. -/
private theorem sum_stateWordLaw (G : WeightedGambler α Q) (q : Q) (n : ℕ) :
    ∑ w : Fin n→Fin b, stateWordLaw G q (List.ofFn w)=1 := by
  classical
  induction n generalizing q with
  | zero =>
    let u : Fin 0→Fin b := Fin.elim0
    have E : (Finset.univ : Finset (Fin 0→Fin b))={u} := by
      ext z
      have K : z=u := Subsingleton.elim _ _
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact K
    rw [E,Finset.sum_singleton]
    simp [stateWordLaw]
  | succ n ih =>
    rw [← (wordByHead (A:=Fin b) n).sum_comp
      (fun w => stateWordLaw G q (List.ofFn w)), Fintype.sum_prod_type]
    simp only [wordByHead,Equiv.coe_fn_mk,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,stateWordLaw]
    simp_rw [← Finset.mul_sum, ih,mul_one]
    exact G.fair q

private def mixtureWordLaw [Fintype Q] (G : WeightedGambler α Q) {n : ℕ}
    (w : Fin n → Fin b) : ℝ :=
  (∑ q : Q, stateWordLaw G q (List.ofFn w))/(Fintype.card Q : ℝ)

private theorem mixtureWordLaw_nonneg [Fintype Q] (G : WeightedGambler α Q)
    {n : ℕ} (w : Fin n → Fin b) : 0 ≤ mixtureWordLaw G w :=
  div_nonneg (Finset.sum_nonneg (fun q _ => stateWordLaw_nonneg G q _)) (Nat.cast_nonneg _)

private theorem mixtureWordLaw_sum [Fintype Q] (G : WeightedGambler α Q)
    (n : ℕ) : ∑ w : Fin n→Fin b, mixtureWordLaw G w=1 := by
  have hc : (0:ℝ) < Fintype.card Q :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨G.start⟩)
  unfold mixtureWordLaw
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [sum_stateWordLaw, hc.ne']

private theorem stateWordLaw_le_mixture [Fintype Q] (G : WeightedGambler α Q)
    {n : ℕ} (q : Q) (w : Fin n → Fin b) :
    stateWordLaw G q (List.ofFn w) ≤ (Fintype.card Q : ℝ)*mixtureWordLaw G w := by
  have hc : (0:ℝ) < Fintype.card Q :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨G.start⟩)
  have U : stateWordLaw G q (List.ofFn w) ≤
      ∑ p : Q, stateWordLaw G p (List.ofFn w) :=
    Finset.single_le_sum (fun p _ => stateWordLaw_nonneg G p _) (Finset.mem_univ q)
  unfold mixtureWordLaw
  rwa [mul_comm (Fintype.card Q : ℝ), div_mul_cancel₀ _ hc.ne']

/-- Direct Gibbs inequality including zeros outside the sample support. -/
private theorem mean_log_le_self {A : Type*} [Fintype A] (p v : A → ℝ)
    (pn : ∀ a, 0 ≤ p a) (vn : ∀ a, 0 ≤ v a)
    (ps : ∑ a, p a = 1) (vs : ∑ a, v a = 1)
    (support : ∀ a, 0 < p a → 0 < v a) :
    (∑ a, p a * Real.log (v a)) ≤ ∑ a, p a * Real.log (p a) := by
  have point (a : A) : p a * Real.log (v a) ≤ p a * Real.log (p a)+(v a-p a) := by
    by_cases H : p a=0
    · simpa [H] using vn a
    · have pa := lt_of_le_of_ne (pn a) (Ne.symm H)
      have va := support a pa
      have C := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos va pa)) (pn a)
      rw [Real.log_div va.ne' pa.ne',mul_sub] at C
      have E : p a * (v a / p a) = v a := by
        field_simp [H]
      rw [mul_sub,E,mul_one] at C
      exact sub_le_iff_le_add.mp C |>.trans_eq (add_comm _ _)
  calc
    _ ≤ ∑ a, (p a * Real.log (p a)+(v a-p a)) :=
      Finset.sum_le_sum (fun a _ => point a)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ps,vs,sub_self,add_zero]

private def wordSampleLaw {A ι : Type*} (I : Finset ι) (obs : ι → A) (a : A) : ℝ := by
  classical
  exact ((I.filter fun i=>obs i=a).card : ℝ)/(I.card : ℝ)

private theorem wordSampleLaw_nonneg {A ι : Type*} (I : Finset ι) (obs : ι → A) (a : A) :
    0≤wordSampleLaw I obs a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem wordSampleLaw_sum {A ι : Type*} [Fintype A] (I : Finset ι)
    (nonempty : I.Nonempty) (obs : ι → A) : ∑ a, wordSampleLaw I obs a=1 := by
  classical
  have M : (I : Set ι).MapsTo obs (Finset.univ : Finset A) := fun _ _ => Finset.mem_univ _
  have C := Finset.card_eq_sum_card_fiberwise M
  have R :
      (∑ a : A, ((I.filter fun i=>obs i=a).card : ℝ))=(I.card : ℝ) := by
    exact_mod_cast C.symm
  unfold wordSampleLaw
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,R,← div_eq_mul_inv]
  exact div_self (Nat.cast_ne_zero.mpr nonempty.card_pos.ne')

private theorem avg_log_eq_sample {A ι : Type*} [Fintype A]
    (I : Finset ι) (obs : ι → A) (v : A → ℝ) :
    (∑ i∈I, Real.log (v (obs i)))/(I.card : ℝ) =
    ∑ a : A, wordSampleLaw I obs a * Real.log (v a) := by
  classical
  unfold wordSampleLaw
  calc
    _ = (∑ a : A, ∑ _i∈I.filter (fun i=>obs i=a), Real.log (v a))/(I.card : ℝ) := by
      rw [Finset.sum_fiberwise' I obs]
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- Average block log wager is at most the state overhead minus
empirical entropy. The only positivity required is on observed words
from their actual starting states; unobserved wagers may vanish. -/
private theorem sampled_gambler_log_bound [Fintype Q]
    (G : WeightedGambler α Q) {n : ℕ} {ι : Type*}
    (I : Finset ι) (nonempty : I.Nonempty)
    (obs : ι → Fin n → Fin b) (state : ι → Q)
    (positive : ∀ i ∈ I, 0 < stateWordLaw G (state i) (List.ofFn (obs i))) :
    (∑ i∈I, Real.log (stateWordLaw G (state i) (List.ofFn (obs i))))/(I.card : ℝ) ≤
      Real.log (Fintype.card Q : ℝ) +
        ∑ w : Fin n→Fin b, wordSampleLaw I obs w * Real.log (wordSampleLaw I obs w) := by
  classical
  let v := mixtureWordLaw G (n:=n)
  have c : (0:ℝ)<Fintype.card Q := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨G.start⟩)
  have samplePos (i : ι) (hi : i∈I) : 0<v (obs i) := by
    have E := (positive i hi).trans_le (stateWordLaw_le_mixture G (state i) (obs i))
    exact pos_of_mul_pos_right E c.le
  have HS (w : Fin n→Fin b) (wp : 0<wordSampleLaw I obs w) : 0<v w := by
    let P := fun i => obs i=w
    let J := @Finset.filter _ P (fun _ => Classical.propDecidable _) I
    have hc : 0 < J.card := by
      change (0:ℝ) < (J.card : ℝ)/(I.card : ℝ) at wp
      by_cases pos : 0<J.card
      · exact pos
      · have zero : J.card=0 := by omega
        rw [zero,Nat.cast_zero,zero_div] at wp
        exact False.elim (lt_irrefl _ wp)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
    have hJ : i∈I ∧ obs i=w :=
      (@Finset.mem_filter _ P (fun _=>Classical.propDecidable _) I i).mp hi
    obtain ⟨iI,eq⟩ := hJ
    exact eq ▸ samplePos i iI
  have sumLaw := mean_log_le_self (wordSampleLaw I obs) v
    (wordSampleLaw_nonneg I obs) (mixtureWordLaw_nonneg G)
    (wordSampleLaw_sum I nonempty obs) (mixtureWordLaw_sum G n) HS
  have mass : (0:ℝ)<(I.card : ℝ) := Nat.cast_pos.mpr nonempty.card_pos
  calc
    _ ≤ (∑ i∈I, (Real.log (Fintype.card Q : ℝ) + Real.log (v (obs i))))/(I.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ mass.le
      apply Finset.sum_le_sum
      intro i hi
      have E := Real.log_le_log (positive i hi) (stateWordLaw_le_mixture G (state i) (obs i))
      rwa [Real.log_mul c.ne' (samplePos i hi).ne'] at E
    _ = Real.log (Fintype.card Q : ℝ) + ∑ w : Fin n→Fin b,
      wordSampleLaw I obs w * Real.log (v w) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,add_div,avg_log_eq_sample]
      rw [mul_comm (I.card : ℝ),mul_div_cancel_right₀ _ mass.ne']
    _ ≤ _ := add_le_add_right sumLaw _

private theorem nat_range_countP_eq_card (q : ℕ → Bool) (N : ℕ) :
    (List.range N).countP q = ((Finset.range N).filter fun n => q n=true).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.countP_append,Finset.range_add_one,
      Finset.filter_insert]
    cases h : q N <;> simp [h, ih]

/-- A sliding word is read forwards, even if it crosses the cutoff. -/
def gamblerBlockAt (x : ℕ → Fin b) (i n : ℕ) : Fin n→Fin b :=
  fun j=>x (i+j.val)

private theorem gambler_sample_eq_empirical (x : ℕ → Fin b) (N n : ℕ)
    (w : Fin n → Fin b) :
    wordSampleLaw (Finset.range N) (fun i=>gamblerBlockAt x i n) w=empiricalLaw x N n w := by
  classical
  unfold wordSampleLaw empiricalLaw wordCount
  rw [Finset.card_range,nat_range_countP_eq_card]
  congr 1
  apply congrArg fun f : Finset ℕ => (f.card : ℝ)
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,decide_eq_true_eq,List.length_ofFn,
    prefixList,List.ofFn_injective.eq_iff]
  rfl

/-- The finite-state likelihood bound on precisely the pinned sliding
sample, with all starts below N. -/
theorem gambler_empirical_log_bound [Fintype Q] (G : WeightedGambler α Q)
    (x : ℕ → Fin b) (N n : ℕ) (hN : 0 < N) (state : ℕ → Q)
    (positive : ∀ i < N, 0 < stateWordLaw G (state i) (List.ofFn (gamblerBlockAt x i n))) :
    (∑ i ∈ Finset.range N, Real.log (stateWordLaw G (state i)
      (List.ofFn (gamblerBlockAt x i n))))/(N : ℝ) ≤
      Real.log (Fintype.card Q : ℝ) +
        ∑ w : Fin n→Fin b, empiricalLaw x N n w * Real.log (empiricalLaw x N n w) := by
  have E := sampled_gambler_log_bound G (Finset.range N)
    (⟨0,Finset.mem_range.mpr hN⟩) (fun i=>gamblerBlockAt x i n) state
    (fun i hi=>positive i (Finset.mem_range.mp hi))
  simpa only [Finset.card_range,gambler_sample_eq_empirical] using E

end
end Agafonov.Algthermo
/-!
## Actual wager scores on the tape

The sliding block likelihood is the sum of the corresponding
letter scores of the one actual finite-state trajectory.
-/
namespace Agafonov.Algthermo
open scoped BigOperators
noncomputable section

variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- Actual state just before the tape letter at time i. -/
private def wagerState (G : WeightedGambler α Q) (x : ℕ → Fin b) (i : ℕ) : Q :=
  G.run G.start (prefixList x i)

private def wagerLog (G : WeightedGambler α Q) (x : ℕ → Fin b) (i : ℕ) : ℝ :=
  Real.log (G.wager (wagerState G x i) (x i))

private theorem stateWordLaw_append (G : WeightedGambler α Q) (q : Q)
    (u v : List (Fin b)) :
    stateWordLaw G q (u++v)=stateWordLaw G q u * stateWordLaw G (G.run q u) v := by
  induction u generalizing q with
  | nil => simp [stateWordLaw, WeightedGambler.run, Selector.run]
  | cons a u ih =>
    simp [stateWordLaw,WeightedGambler.run, WeightedGambler.machine,Selector.run,ih,mul_assoc]

private theorem wagerState_later (G : WeightedGambler α Q) (x : ℕ → Fin b) (i j : ℕ) :
    wagerState G x (i+j)=G.run (wagerState G x i) (List.ofFn (gamblerBlockAt x i j)) := by
  unfold wagerState
  rw [prefix_add]
  exact G.machine.run_append G.start _ _

private theorem wagerState_succ (G : WeightedGambler α Q) (x : ℕ → Fin b) (i : ℕ) :
    wagerState G x (i+1) = G.step (wagerState G x i) (x i) := by
  rw [wagerState_later]
  rfl

private theorem wager_prefix_product (G : WeightedGambler α Q) (x : ℕ → Fin b) (i n : ℕ) :
    stateWordLaw G G.start (prefixList x (i+n)) =
      stateWordLaw G G.start (prefixList x i) *
        stateWordLaw G (wagerState G x i) (List.ofFn (gamblerBlockAt x i n)) := by
  rw [prefix_add,stateWordLaw_append]
  rfl

/-- If the gambler ever loses all capital, no success witness can use it.
With full letter support, every actual completed word thus has positive wager mass. -/
private theorem positive_word_of_success (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (hα : ∀ a, 0 < α.prob a) (s : ℝ) (wins : G.GaleSucceeds s x)
    (i : ℕ) : 0 < stateWordLaw G G.start (prefixList x i) := by
  have αpos (w : List (Fin b)) : 0<α.wordMass w := by
    induction w with
    | nil => simp
    | cons a w ih => exact mul_pos (hα a) ih
  have pos : 0<G.capital G.start (prefixList x i) := by
    rcases lt_or_eq_of_le (G.capital_nonneg G.start (prefixList x i)) with H|H
    · exact H
    · obtain ⟨j,ij,hj⟩ := wins 0 i
      have killed := G.eventual_zero_of_zero_prefix x i H.symm j ij
      simp [WeightedGambler.galeValue,killed] at hj
  rw [stateWordLaw_eq_capital]
  exact mul_pos (αpos _) pos

/-- Survival on the supplied tape forces positive mass for each
observed block from its real state, not from every hypothetical state. -/
private theorem positive_observed_word (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (survives : ∀ j, 0 < stateWordLaw G G.start (prefixList x j))
    (i n : ℕ) : 0<stateWordLaw G (wagerState G x i) (List.ofFn (gamblerBlockAt x i n)) := by
  have W := survives (i+n)
  rw [wager_prefix_product] at W
  exact pos_of_mul_pos_right W (survives i).le

private theorem positive_observed_wager (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (survives : ∀ j, 0 < stateWordLaw G G.start (prefixList x j))
    (i : ℕ) : 0<G.wager (wagerState G x i) (x i) := by
  have W := positive_observed_word G x survives i 1
  simpa [gamblerBlockAt,List.ofFn_succ,stateWordLaw] using W

/-- A block's log wager is the sum of actual tape log wagers for that
block. This identity includes the positions past the sampling cutoff. -/
private theorem observed_block_log_sum (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (survives : ∀ j, 0 < stateWordLaw G G.start (prefixList x j))
    (i n : ℕ) :
    Real.log (stateWordLaw G (wagerState G x i) (List.ofFn (gamblerBlockAt x i n))) =
      ∑ j ∈ Finset.range n, wagerLog G x (i+j) := by
  induction n generalizing i with
  | zero => simp [stateWordLaw]
  | succ n ih =>
    have W : List.ofFn (gamblerBlockAt x i (n+1)) =
        x i :: List.ofFn (gamblerBlockAt x (i+1) n) := by
      rw [List.ofFn_succ]
      congr 1
      apply congrArg (List.ofFn (n:=n))
      funext j
      change x (i+(j.val+1))=x (i+1+j.val)
      congr 1
      omega
    rw [W,stateWordLaw,← wagerState_succ,
      Real.log_mul (positive_observed_wager G x survives i).ne'
        (positive_observed_word G x survives (i+1) n).ne',ih,Finset.range_add_one']
    rw [Finset.sum_insert,Finset.sum_map]
    · change wagerLog G x i + _ = wagerLog G x (i+0) + _
      rw [Nat.add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change wagerLog G x (i+1+j) = wagerLog G x (i+(j+1))
      congr 1
      omega
    · intro H
      obtain ⟨j,_,E⟩ := Finset.mem_map.mp H
      change j+1=0 at E
      omega

/-- The finite table uniformly bounds absolute losses (and gains),
irrespective of the chronology. At actual positive wagers no
totalized logarithm is used. -/
private def wagerLogBound [Fintype Q] (G : WeightedGambler α Q) : ℝ :=
  ∑ q : Q, ∑ a : Fin b, |Real.log (G.wager q a)|

private theorem wagerLogBound_nonneg [Fintype Q] (G : WeightedGambler α Q) :
    0≤wagerLogBound G :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private theorem actual_wagerLog_bounded [Fintype Q] (G : WeightedGambler α Q)
    (x : ℕ → Fin b) (i : ℕ) : |wagerLog G x i| ≤ wagerLogBound G := by
  unfold wagerLog wagerLogBound
  calc
    _ ≤ ∑ a : Fin b, |Real.log (G.wager (wagerState G x i) a)| :=
      Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ (x i))
    _ ≤ _ := Finset.single_le_sum (f:=fun q : Q => ∑ a : Fin b, |Real.log (G.wager q a)|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (Finset.mem_univ (wagerState G x i))

/-- The actual cumulative log wager is the log probability of the
whole word assigned by the actual initial state. -/
private theorem cumulative_wager_log (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (survives : ∀ j, 0 < stateWordLaw G G.start (prefixList x j)) (n : ℕ) :
    Real.log (stateWordLaw G G.start (prefixList x n)) =
      ∑ i∈Finset.range n, wagerLog G x i := by
  have W := observed_block_log_sum G x survives 0 n
  have E : wagerState G x 0=G.start := rfl
  have P : List.ofFn (gamblerBlockAt x 0 n)=prefixList x n := by
    unfold prefixList
    apply congrArg (List.ofFn (n:=n))
    funext j
    exact congrArg x (Nat.zero_add j.val)
  simpa only [E,P,Nat.zero_add] using W

/-- Under uniform weighting, the scale-s gale score is s times the
uniform surprisal plus the exact cumulative log wager. -/
private theorem uniform_gale_log {b : ℕ} (hb : 0 < b)
    (G : WeightedGambler (LetterDistribution.uniform b hb) Q) (x : ℕ → Fin b)
    (survives : ∀ j, 0 < stateWordLaw G G.start (prefixList x j)) (s : ℝ) (n : ℕ) :
    Real.log (G.galeValue s G.start (prefixList x n)) =
      s * (n : ℝ) * Real.log (b : ℝ) + ∑ i∈Finset.range n, wagerLog G x i := by
  let w := prefixList x n
  let bm := (LetterDistribution.uniform b hb).wordMass w
  let cap := G.capital G.start w
  have bpos : (0:ℝ)<(b:ℝ) := Nat.cast_pos.mpr hb
  have wlength : w.length=n := by simp [w,prefixList]
  have bmeq : bm=((b:ℝ)^n)⁻¹ := by
    simp only [bm,LetterDistribution.uniform_wordMass,wlength]
  have bposWord : 0<bm := bmeq.symm ▸ inv_pos.mpr (pow_pos bpos n)
  have cpos : 0<cap := by
    have W := survives n
    rw [stateWordLaw_eq_capital] at W
    exact pos_of_mul_pos_right W bposWord.le
  have bLog : Real.log bm = -((n:ℝ)*Real.log (b:ℝ)) := by
    rw [bmeq,Real.log_inv,Real.log_pow]
  have LogWord : bm.log + cap.log = ∑ i∈Finset.range n, wagerLog G x i := by
    have H := cumulative_wager_log G x survives n
    rw [stateWordLaw_eq_capital,Real.log_mul bposWord.ne' cpos.ne'] at H
    exact H
  change Real.log (bm^(1-s)*cap)=_
  rw [Real.log_mul (Real.rpow_pos_of_pos bposWord _).ne' cpos.ne',
    Real.log_rpow bposWord,← LogWord,bLog]
  ring

/-- An exact finite upper bound on the initial uniform gale, expressed
through the overlapping empirical block entropy. The same finite-state
loss constant works for every cutoff and block length. -/
private theorem uniform_gale_empirical_log_bound {b : ℕ} (hb : 0 < b)
    {Q : Type*} [Fintype Q]
    (G : WeightedGambler (LetterDistribution.uniform b hb) Q)
    (x : ℕ → Fin b) (s : ℝ) (success : G.GaleSucceeds s x)
    (N m : ℕ) (hN : 0 < N) (hm : 0 < m) :
    Real.log (G.galeValue s G.start (prefixList x N)) / (N : ℝ) ≤
      s * Real.log (b : ℝ) +
      (Real.log (Fintype.card Q : ℝ) +
        ∑ w : Fin m → Fin b, empiricalLaw x N m w * Real.log (empiricalLaw x N m w)) /
        (m : ℝ) + (m : ℝ) * wagerLogBound G / (N : ℝ) := by
  have hp : ∀ j, 0 < stateWordLaw G G.start (prefixList x j) := by
    apply positive_word_of_success G x _ s success
    intro a
    exact inv_pos.mpr (Nat.cast_pos.mpr hb)
  have hneg (i : ℕ) : wagerLog G x i ≤ 0 := by
    apply Real.log_nonpos
    · exact (positive_observed_wager G x hp i).le
    · rw [← G.fair (wagerState G x i)]
      exact Finset.single_le_sum
        (fun a _ => mul_nonneg ((LetterDistribution.uniform b hb).nonneg a) (G.factor_nonneg _ a))
        (Finset.mem_univ (x i))
  have hmin (i : ℕ) : -wagerLogBound G ≤ wagerLog G x i :=
    (abs_le.mp (actual_wagerLog_bounded G x i)).1
  have h := gambler_empirical_log_bound G x N m hN (wagerState G x)
    (fun i _ => positive_observed_word G x hp i m)
  simp_rw [observed_block_log_sum G x hp] at h
  have H := prefix_average_le_of_sliding_score (wagerLog G x) (wagerLogBound G) _
    (wagerLogBound_nonneg G) hneg hmin N m hN hm h
  rw [uniform_gale_log hb G x hp, add_div]
  have e : s * (N : ℝ) * Real.log (b : ℝ) / (N : ℝ) =
      s * Real.log (b : ℝ) := by
    have hNp : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
    field_simp [hNp]
  rw [e, add_assoc]
  exact add_le_add_right H _

/-- The fixed table contributes an error of order one over the cutoff,
uniformly over cutoffs for each fixed block length. -/
theorem exists_uniform_gale_loss {b : ℕ} (hb : 0 < b)
    {Q : Type*} [Fintype Q]
    (G : WeightedGambler (LetterDistribution.uniform b hb) Q)
    (x : ℕ → Fin b) (s : ℝ) (success : G.GaleSucceeds s x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ N m : ℕ, 0 < N → 0 < m →
      Real.log (G.galeValue s G.start (prefixList x N)) / (N : ℝ) ≤
        s * Real.log (b : ℝ) +
        (Real.log (Fintype.card Q : ℝ) +
          ∑ w : Fin m → Fin b, empiricalLaw x N m w * Real.log (empiricalLaw x N m w)) /
          (m : ℝ) + (m : ℝ) * L / (N : ℝ) :=
  ⟨wagerLogBound G, wagerLogBound_nonneg G,
    fun N m hN hm => uniform_gale_empirical_log_bound hb G x s success N m hN hm⟩


end
end Agafonov.Algthermo
