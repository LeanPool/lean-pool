/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Concentration
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Emission
public import LeanPool.FiniteStateNormality.Agafonov.NivenSourceConventions
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Enumeration
public import LeanPool.FiniteStateNormality.Agafonov.NivenWindowCounting
public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Finite good mass and explicit thresholds

Álvarez, Becher and Carton, JCSS 103 (2019), Propositions 18–19
and Lemma 21. The count of tests includes every nonempty pattern
of each permitted length. The analytic and rational schedules use
the stronger finite-pattern tail estimate of Lemma 16.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem range_shorter {a l n r : ℕ} {ε : ℝ}
    (h : ConcentrationRange a l n ε) (hr : 0 < r) (hrl : r ≤ l) :
    ConcentrationRange a r n ε := by
  obtain ⟨ha,_hl,hn,hm,hlo,hhi⟩ := h
  have hd : n/l ≤ n/r := Nat.div_le_div_left hrl hr
  have hm' : 0 < n/r := hm.trans_le hd
  have hdR : ((n/l : ℕ) : ℝ) ≤ ((n/r : ℕ) : ℝ) := by exact_mod_cast hd
  have hmR : 0 < ((n/l : ℕ) : ℝ) := by exact_mod_cast hm
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hp : (a : ℝ)^r ≤ (a : ℝ)^l := pow_le_pow_right₀ haR hrl
  have haP : 0 < (a : ℝ) := lt_of_lt_of_le zero_lt_one haR
  refine ⟨ha,hr,hn,hm',?_,?_⟩
  · exact (div_le_div_of_nonneg_left (by norm_num) hmR hdR).trans hlo
  · exact hhi.trans ((inv_le_inv₀ (pow_pos haP _) (pow_pos haP _)).mpr hp)

private theorem tail_shorter {a r l n : ℕ} {ε : ℝ}
    (ha : 2 ≤ a) (hr : 0 < r) (hrl : r ≤ l) :
    patternTailFactor a r n ε ≤ Real.exp (-(ε^2*(n : ℝ)/(3*(l : ℝ)))) := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hA : (2 : ℝ) ≤ (a : ℝ)^r := by
    calc
      _ ≤ (a : ℝ) := haR
      _ = (a : ℝ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlR : 0 < (l : ℝ) := by exact_mod_cast (hr.trans_le hrl)
  have hrlR : (r : ℝ) ≤ l := by exact_mod_cast hrl
  have hmul : 2*(r : ℝ) ≤ (a : ℝ)^r*(l : ℝ) := by
    calc
      _ ≤ 2*(l : ℝ) := mul_le_mul_of_nonneg_left hrlR (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hlR.le
  unfold patternTailFactor
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply (div_le_div_iff₀ (show 0 < 3*(l : ℝ) by positivity)
    (show 0 < 6*(r : ℝ) by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hmul
    (show 0 ≤ 3*ε^2*(n : ℝ) by positivity)
  nlinarith only [h]

private abbrev TestIndex (a t l : ℕ) :=
  Fin t × (Σ j : Fin l, Fin (j.val+1) → Fin a)

private def testBad (a t l n : ℕ) (ε : ℝ) (i : TestIndex a t l) :
    Set (StreamPair a) :=
  (goodEvent (enumerateDriver a i.1.val).2 ε (List.ofFn i.2.2) n)ᶜ

private theorem good_compl_union (a t l n : ℕ) (ε : ℝ) :
    (goodSet a ε t l n)ᶜ = ⋃ i : TestIndex a t l, testBad a t l n ε i := by
  classical
  ext p
  change (¬ ∀ i, i < t → ∀ u : List (Fin a), 0 < u.length → u.length ≤ l →
      p ∈ goodEvent (enumerateDriver a i).2 ε u n) ↔ _
  constructor
  · intro h
    by_contra hn
    apply h
    intro i hi u hu hul
    let j : Fin l := ⟨u.length-1,by omega⟩
    have hj : j.val+1 = u.length := by dsimp [j]; omega
    let v : Fin (j.val+1) → Fin a := fun k => u.get (Fin.cast hj k)
    have hv : List.ofFn v = u := by
      apply List.ext_getElem
      · exact List.length_ofFn.trans hj
      · intro k hk hk'
        rw [List.getElem_ofFn]
        rfl
    by_contra hbad
    apply hn
    apply Set.mem_iUnion.mpr
    refine ⟨(⟨i,hi⟩,⟨j,v⟩),?_⟩
    change p ∉ goodEvent (enumerateDriver a i).2 ε (List.ofFn v) n
    rw [hv]
    exact hbad
  · intro h hg
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    change p ∉ goodEvent (enumerateDriver a i.1.val).2 ε (List.ofFn i.2.2) n at hi
    apply hi
    exact hg i.1.val i.1.isLt (List.ofFn i.2.2)
      (by rw [List.length_ofFn]; omega)
      (by rw [List.length_ofFn]; have hj := i.2.1.isLt; omega)

private theorem test_card_le (a t l : ℕ) (ha : 2 ≤ a) :
    Fintype.card (TestIndex a t l) ≤ t*l*a^l := by
  classical
  change Fintype.card (Fin t × (Σ j : Fin l, Fin (j.val+1) → Fin a)) ≤ _
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.card_fun]
  have h : (∑ j : Fin l, a^(j.val+1)) ≤ l*a^l := by
    calc
      _ ≤ ∑ _j : Fin l, a^l := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.pow_le_pow_of_le (by omega) (by have hj := j.isLt; omega)
      _ = _ := by simp
  exact (Nat.mul_le_mul_left t h).trans_eq (by ring)

private theorem test_bad_bound (a t l n : ℕ) (ha : 0 < a) (ε : ℝ)
    (h : ConcentrationRange a l n ε) (i : TestIndex a t l) :
    MeasurableSet (testBad a t l n ε i) ∧
      (pairMeasure a ha).real (testBad a t l n ε i) <
        2*(l : ℝ)*Real.exp (-(ε^2*(n : ℝ)/(3*(l : ℝ)))) := by
  let u := List.ofFn i.2.2
  let M := (enumerateDriver a i.1.val).2
  have hr : 0 < u.length := by simp [u]
  have hrl : u.length ≤ l := by
    simp only [u,List.length_ofFn]
    have hj := i.2.1.isLt
    omega
  have hrange := range_shorter h hr hrl
  obtain ⟨hm,hbad⟩ := emission_bad_mass a n ha ((enumerateDriver a i.1.val).1+1) M u ε
  refine ⟨hm.compl,?_⟩
  change (pairMeasure a ha).real (goodEvent M ε u n)ᶜ < _
  rw [hbad]
  have hcon := (fixedPatternConcentrationStatement_holds a n u ε hrange).2
  have hpow : 0 < (a : ℝ)^n := by positivity
  have hdiv : (badWordCount u n ε : ℝ)/(a : ℝ)^n <
      2*(u.length : ℝ)*patternTailFactor a u.length n ε := by
    apply (div_lt_iff₀ hpow).mpr
    calc
      _ < 2*(u.length : ℝ)*(a : ℝ)^n*patternTailFactor a u.length n ε := hcon
      _ = _ := by ring
  apply hdiv.trans_le
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hrl) (by norm_num))
    (tail_shorter h.1 hr hrl) (Real.exp_pos _).le (by positivity)

private theorem test_polynomial_le (a t l : ℕ) (ha : 2 ≤ a) (hl : 0 < l) :
    (t : ℝ)*(l : ℝ)*(a : ℝ)^l*(l : ℝ) ≤ (t : ℝ)*(a : ℝ)^(3*l-1) := by
  have hp : l ≤ a^(l-1) := by
    have hh : l-1 < a^(l-1) := Nat.lt_pow_self (by omega : 1 < a)
    omega
  have hpR : (l : ℝ) ≤ (a : ℝ)^(l-1) := by exact_mod_cast hp
  have hsq : (l : ℝ)*(l : ℝ) ≤ (a : ℝ)^(l-1)*(a : ℝ)^(l-1) :=
    mul_le_mul hpR hpR (Nat.cast_nonneg _) (by positivity)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  calc
    _ = (t : ℝ)*(a : ℝ)^l*((l : ℝ)*(l : ℝ)) := by ring
    _ ≤ (t : ℝ)*(a : ℝ)^l*((a : ℝ)^(l-1)*(a : ℝ)^(l-1)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (t : ℝ)*(a : ℝ)^(l+(l-1)+(l-1)) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ haR (by omega)) (Nat.cast_nonneg _)

/-- Proposition 18. A crude bound on the number of length-r tests
already fits the repaired prefactor, using the sharper Lemma 16. -/
theorem finiteGoodMassStatement_holds : finiteGoodMassStatement := by
  intro a t l n ha ε ht h
  classical
  let : IsProbabilityMeasure (pairMeasure a ha) := by
    unfold pairMeasure unifMeasure
    infer_instance
  have hl := h.2.1
  let E : ℝ := Real.exp (-(ε^2*(n : ℝ)/(3*(l : ℝ))))
  have hmeas : MeasurableSet (goodSet a ε t l n) := by
    have hh : MeasurableSet (goodSet a ε t l n)ᶜ := by
      rw [good_compl_union]
      exact MeasurableSet.iUnion (fun i => (test_bad_bound a t l n ha ε h i).1)
    simpa only [compl_compl] using hh.compl
  have hbad : (pairMeasure a ha).real (goodSet a ε t l n)ᶜ ≤
      ∑ i : TestIndex a t l, (pairMeasure a ha).real (testBad a t l n ε i) := by
    rw [good_compl_union]
    exact measureReal_iUnion_fintype_le _
  have hsum : (∑ i : TestIndex a t l, (pairMeasure a ha).real (testBad a t l n ε i)) <
      (Fintype.card (TestIndex a t l) : ℝ)*(2*(l : ℝ)*E) := by
    calc
      _ < ∑ _i : TestIndex a t l, (2*(l : ℝ)*E) := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨(⟨0,ht⟩,⟨⟨0,hl⟩,fun _ => ⟨0,ha⟩⟩),Finset.mem_univ _⟩
        · intro i _
          exact (test_bad_bound a t l n ha ε h i).2
      _ = _ := by simp [nsmul_eq_mul]
  have hc : (Fintype.card (TestIndex a t l) : ℝ) ≤
      (t : ℝ)*(l : ℝ)*(a : ℝ)^l := by
    exact_mod_cast test_card_le a t l h.1
  have hpre := test_polynomial_le a t l h.1 hl
  have hstrict : (pairMeasure a ha).real (goodSet a ε t l n)ᶜ <
      2*(t : ℝ)*(a : ℝ)^(3*l-1)*E := by
    apply (hbad.trans_lt hsum).trans_le
    calc
      _ ≤ ((t : ℝ)*(l : ℝ)*(a : ℝ)^l)*(2*(l : ℝ)*E) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((t : ℝ)*(l : ℝ)*(a : ℝ)^l*(l : ℝ))*(2*E) := by ring
      _ ≤ ((t : ℝ)*(a : ℝ)^(3*l-1))*(2*E) :=
        mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = _ := by ring
  have hmass := measureReal_add_measureReal_compl (μ := pairMeasure a ha) hmeas
  rw [probReal_univ] at hmass
  change 1 - 2*(t : ℝ)*(a : ℝ)^(3*l-1)*E <
    (pairMeasure a ha).real (goodSet a ε t l n)
  linarith

/-! ## Shared numerical estimates -/

private theorem floor_half (n l : ℕ) (hl : 0 < l) (hn : l ≤ n) :
    n ≤ 2*(n/l)*l := by
  have hq := Nat.div_pos hn hl
  have hm := Nat.mod_add_div n l
  have hr := Nat.mod_lt n hl
  have hp := Nat.mul_le_mul_left l (show 1 ≤ n/l by omega)
  have he : 2*(n/l)*l = l*(n/l)+l*(n/l) := by ring
  rw [Nat.mul_one] at hp
  rw [he]
  omega

private theorem large_power_square (m : ℕ) (hm : 32 ≤ m) :
    36*(m+1)^2 ≤ 2^(m-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => decide
  | succ k ih =>
      have he : 32+(k+1)-1 = (32+k-1)+1 := by omega
      change 36*(32+(k+1)+1)^2 ≤ 2^(32+(k+1)-1)
      rw [he, pow_succ' (2 : ℕ) (32+k-1)]
      have hquad : 36*(32+(k+1)+1)^2 ≤ 2*(36*(32+k+1)^2) := by
        nlinarith [Nat.zero_le k]
      exact hquad.trans (Nat.mul_le_mul_left 2 (ih (by omega)))

private theorem large_alphabet_power (a m : ℕ) (ha : 2 ≤ a) (hm : 32 ≤ m) :
    36*a*(m+1)^2 ≤ a^m := by
  have hp := large_power_square m hm
  have hbase : 2^(m-1) ≤ a^(m-1) := Nat.pow_le_pow_left ha _
  calc
    _ = a*(36*(m+1)^2) := by ring
    _ ≤ a*a^(m-1) := Nat.mul_le_mul_left _ (hp.trans hbase)
    _ = _ := by
      rw [← pow_succ' a,show m-1+1 = m by omega]

private theorem log_alphabet_bounds (a : ℕ) (ha : 2 ≤ a) :
    (1/2 : ℝ) ≤ Real.log (a : ℝ) ∧ Real.log (a : ℝ) ≤ a := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have haP : 0 < (a : ℝ) := by linarith
  have hi : (a : ℝ)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact (inv_le_inv₀ haP (by norm_num : 0 < (2 : ℝ))).mpr (by exact haR)
  exact ⟨by linarith [Real.one_sub_inv_le_log_of_pos haP],Real.log_le_self haP.le⟩

private theorem prefactor_bound (a n l : ℕ) (ha : 2 ≤ a) (hl : 0 < l)
    (hpow : a ^ (3 * l) ≤ n) :
    2*(n : ℝ)*(a : ℝ)^(3*l-1) ≤ (n : ℝ)^2 := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hpowR : (a : ℝ)^(3*l) ≤ (n : ℝ) := by exact_mod_cast hpow
  have he : 3*l = (3*l-1)+1 := by omega
  rw [he,pow_succ] at hpowR
  calc
    _ = (n : ℝ)*(2*(a : ℝ)^(3*l-1)) := by ring
    _ ≤ (n : ℝ)*((a : ℝ)^(3*l-1)*(a : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ (a : ℝ)*(a : ℝ)^(3*l-1) := mul_le_mul_of_nonneg_right haR (by positivity)
        _ = _ := mul_comm _ _
    _ ≤ (n : ℝ)*(n : ℝ) := mul_le_mul_of_nonneg_left hpowR (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Proposition 19: the common exponential-budget argument for both schedules. -/
theorem good_mass_of_exponent (a n l : ℕ) (ha : 0 < a) (ε : ℝ)
    (h : ConcentrationRange a l n ε) (hpow : a ^ (3 * l) ≤ n)
    (hexp : 4 * Real.log (n : ℝ) ≤ ε ^ 2 * (n : ℝ) / (3 * (l : ℝ))) :
    1 - ((n : ℝ)^2)⁻¹ ≤ (pairMeasure a ha (goodSet a ε n l n)).toReal := by
  have hn := h.2.2.1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb := finiteGoodMassStatement_holds a n l n ha ε hn h
  have hpre := prefactor_bound a n l h.1 h.2.1 hpow
  have he : Real.exp (-(ε^2*(n : ℝ)/(3*(l : ℝ)))) ≤
      ((n : ℝ)^4)⁻¹ := by
    calc
      _ ≤ Real.exp (-(4*Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp)
      _ = _ := by
        rw [Real.exp_neg]
        have hlog : Real.log ((n : ℝ)^4) = 4*Real.log (n : ℝ) := by
          norm_num [Real.log_pow]
        rw [← hlog, Real.exp_log (pow_pos hnR 4)]
  have hbudget : 2*(n : ℝ)*(a : ℝ)^(3*l-1)*
      Real.exp (-(ε^2*(n : ℝ)/(3*(l : ℝ)))) ≤ ((n : ℝ)^2)⁻¹ := by
    calc
      _ ≤ (n : ℝ)^2*((n : ℝ)^4)⁻¹ :=
        mul_le_mul hpre he (Real.exp_pos _).le (sq_nonneg _)
      _ = _ := by
        field_simp [hnR.ne']
  linarith

/-! ## Rational schedule at explicit powers -/

private theorem rational_power_bound (a s : ℕ) (ha : 2 ≤ a) (hs : 96 ≤ s) :
    16*a*s^2 ≤ a^(s/2) := by
  -- A stronger elementary induction at half the exponent.
  have hh (k : ℕ) : 16*(2*(48+k)+1)^2 ≤ 2^(48+k-1) := by
    induction k with
    | zero => decide
    | succ k ih =>
        rw [show 48+k.succ-1 = (48+k-1)+1 by omega,
          pow_succ' (2 : ℕ) (48+k-1)]
        have hquad : 16*(2*(48+k.succ)+1)^2 ≤ 2*(16*(2*(48+k)+1)^2) := by
          nlinarith [Nat.zero_le k]
        exact hquad.trans (Nat.mul_le_mul_left 2 ih)
  have hm' : 48 ≤ s/2 := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm'
  have hlt : s ≤ 2*(48+k)+1 := by omega
  have hsquare := Nat.pow_le_pow_left hlt 2
  have hnum : 16*s^2 ≤ 2^(s/2-1) := by
    rw [hk]
    exact (Nat.mul_le_mul_left _ hsquare).trans (hh k)
  calc
    _ = a*(16*s^2) := by ring
    _ ≤ a*a^(s/2-1) := Nat.mul_le_mul_left _
      (hnum.trans (Nat.pow_le_pow_left ha _))
    _ = _ := by rw [← pow_succ' a,show s/2-1+1 = s/2 by omega]

/-- Proposition 19, rational schedule: both concentration hypotheses and the
exponential budget are established by integer powers. -/
theorem rational_schedule_estimates (a s : ℕ) (ha : 2 ≤ a) (hs : 96 ≤ s) :
    ConcentrationRange a (s/4) (a^s) (((a : ℝ)^(s/4))⁻¹) ∧
      a^(3*(s/4)) ≤ a^s ∧
      4*Real.log ((a^s : ℕ) : ℝ) ≤
        (((a : ℝ)^(s/4))⁻¹)^2*((a^s : ℕ) : ℝ)/(3*((s/4 : ℕ) : ℝ)) := by
  let l := s/4
  let H := a^s
  let A : ℝ := a
  let ε : ℝ := (A^l)⁻¹
  have hl : 0 < l := by dsimp [l]; omega
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have haR : 2 ≤ A := by
    change (2 : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha
  have hA : 0 < A := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hpow := rational_power_bound a s ha hs
  have hsR : (96 : ℝ) ≤ s := by exact_mod_cast hs
  have hl_s : (l : ℝ) ≤ s := by exact_mod_cast (show l ≤ s by dsimp [l]; omega)
  have hbase : 16*A*(s : ℝ)^2 ≤ A^(s/2) := by
    change 16*(a : ℝ)*(s : ℝ)^2 ≤ (a : ℝ)^(s/2)
    exact_mod_cast hpow
  have hlarge : 16*A*(s : ℝ)^2 ≤ A^(s-l) :=
    hbase.trans (pow_le_pow_right₀ (by linarith) (by dsimp [l]; omega))
  have hlarge' : 16*A*(s : ℝ)^2 ≤ A^(s-2*l) :=
    hbase.trans (pow_le_pow_right₀ (by linarith) (by dsimp [l]; omega))
  have hlH : l ≤ H := by
    have hlt : s < a^s := Nat.lt_pow_self (by omega : 1 < a)
    dsimp [l,H]
    omega
  have hm : 0 < H/l := Nat.div_pos hlH hl
  have hmR : 0 < ((H/l : ℕ) : ℝ) := by exact_mod_cast hm
  have hfloor : (H : ℝ) ≤ 2*((H/l : ℕ) : ℝ)*(l : ℝ) := by
    exact_mod_cast floor_half H l hl hlH
  have hε : 0 < ε := inv_pos.mpr (pow_pos hA _)
  have he : ε*(H : ℝ) = A^(s-l) := by
    have hh : s = (s-l)+l := by dsimp [l]; omega
    have hH' : (H : ℝ) = A^(s-l)*A^l := by
      change ((a^s : ℕ) : ℝ) = (a : ℝ)^(s-l)*(a : ℝ)^l
      rw [Nat.cast_pow,← pow_add,← hh]
    rw [hH']
    dsimp [ε]
    field_simp [ne_of_gt (pow_pos hA l)]
  have hεH : 12*(l : ℝ) ≤ ε*(H : ℝ) := by
    rw [he]
    apply le_trans _ hlarge
    have hAs : 2*(s : ℝ) ≤ A*(s : ℝ) :=
      mul_le_mul_of_nonneg_right haR (Nat.cast_nonneg _)
    nlinarith [mul_nonneg (show 0 ≤ A*(s : ℝ) by positivity)
      (show 0 ≤ (s : ℝ)-1 by linarith)]
  have hεfloor := mul_le_mul_of_nonneg_left hfloor hε.le
  have hlower : 6 ≤ ε*((H/l : ℕ) : ℝ) := by
    by_contra hc
    have hlt : ε*((H/l : ℕ) : ℝ) < 6 := lt_of_not_ge hc
    have hlt' := mul_lt_mul_of_pos_right hlt hlR
    nlinarith only [hεH,hεfloor,hlt']
  have hcon : ConcentrationRange a l H ε :=
    ⟨ha,hl,hH,hm,(div_le_iff₀ hmR).mpr hlower,le_rfl⟩
  have he' : ε^2*(H : ℝ) = A^(s-2*l) := by
    have hh : s = (s-2*l)+2*l := by dsimp [l]; omega
    have hH' : (H : ℝ) = A^(s-2*l)*(A^l)^2 := by
      change ((a^s : ℕ) : ℝ) = (a : ℝ)^(s-2*l)*((a : ℝ)^l)^2
      rw [Nat.cast_pow,← pow_mul,← pow_add,Nat.mul_comm l 2,← hh]
    rw [hH']
    dsimp [ε]
    field_simp [ne_of_gt (pow_pos hA l)]
  have hlog : Real.log (H : ℝ) = (s : ℝ)*Real.log A := by
    change Real.log ((a^s : ℕ) : ℝ) = _
    rw [Nat.cast_pow,Real.log_pow]
  have hlogA := (log_alphabet_bounds a ha).2
  have hspos : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hlog_bound : Real.log (H : ℝ) ≤ (s : ℝ)*A := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left hlogA hspos
  have hexp : 4*Real.log (H : ℝ) ≤ ε^2*(H : ℝ)/(3*(l : ℝ)) := by
    rw [he']
    apply (le_div_iff₀ (show 0 < 3*(l : ℝ) by positivity)).mpr
    apply le_trans _ hlarge'
    have hmul := mul_le_mul_of_nonneg_right hlog_bound
      (show 0 ≤ 12*(l : ℝ) by positivity)
    have hmul' := mul_le_mul_of_nonneg_left hl_s
      (show 0 ≤ 12*(s : ℝ)*A by positivity)
    nlinarith only [hmul,hmul',show 0 ≤ A*(s : ℝ)^2 by positivity]
  exact ⟨hcon,Nat.pow_le_pow_of_le (by omega) (by omega),hexp⟩

/-- Rational counterpart of Proposition 19 at all s ≥ 96. -/
theorem rationalThresholdStatement_holds : rationalThresholdStatement := by
  intro a s ha h hs
  obtain ⟨hr,hpow,hexp⟩ := rational_schedule_estimates a s h hs
  exact ⟨hr,good_mass_of_exponent a (a^s) (s/4) ha _ hr hpow hexp⟩

/-! ## Analytic schedule -/

/-- Proposition 19: the analytic length and deviation satisfy both concentration
inequalities and the exponent budget for n ≥ a^96. -/
theorem analytic_schedule_estimates (a n : ℕ) (ha : 2 ≤ a) (hn : a ^ 96 ≤ n) :
    ConcentrationRange a (analyticLength a n) n (analyticEpsilon a n) ∧
      a^(3*analyticLength a n) ≤ n ∧
      4*Real.log (n : ℝ) ≤
        (analyticEpsilon a n)^2*(n : ℝ)/(3*(analyticLength a n : ℝ)) := by
  let A : ℝ := a
  let N : ℝ := n
  let L : ℝ := Real.log A
  let u : ℝ := Real.log N/L
  let l := analyticLength a n
  let ε := analyticEpsilon a n
  have haR : 2 ≤ A := by
    change (2 : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha
  have haP : 0 < A := by linarith
  have hNlarge : (8 : ℝ) ≤ N := by
    have h8 : 8 ≤ a^96 := by
      exact (show 8 ≤ 2^96 by decide).trans (Nat.pow_le_pow_left ha _)
    change (8 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (h8.trans hn)
  have hN : 0 < N := by linarith
  have hLn := log_alphabet_bounds a ha
  have hLlo : (1/2 : ℝ) ≤ L := hLn.1
  have hLhi : L ≤ A := hLn.2
  have hL : 0 < L := by linarith
  have hu : 96 ≤ u := by
    have hp : A^96 ≤ N := by
      change (a : ℝ)^96 ≤ (n : ℝ)
      exact_mod_cast hn
    have hlog := Real.log_le_log (pow_pos haP 96) hp
    rw [Real.log_pow] at hlog
    apply (le_div_iff₀ hL).mpr
    change (96 : ℝ) * Real.log A ≤ Real.log N
    exact_mod_cast hlog
  have huL : u*L = Real.log N := by
    dsimp [u]
    field_simp [hL.ne']
  have hlFloor : l = Nat.floor (u/3) := rfl
  have hl32 : 32 ≤ l := by
    rw [hlFloor]
    exact (Nat.le_floor_iff' (by decide : 32 ≠ 0)).mpr (by norm_num; linarith)
  have hl : 0 < l := by omega
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hlow : 3*(l : ℝ) ≤ u := by
    have h := Nat.floor_le (show 0 ≤ u/3 by linarith)
    rw [← hlFloor] at h
    linarith
  have hhigh : u < 3*((l : ℝ)+1) := by
    have h := Nat.lt_floor_add_one (u/3)
    rw [← hlFloor] at h
    linarith
  have hp : a^(3*l) ≤ n := by
    have hlog : ((3*l : ℕ) : ℝ)*Real.log A ≤ Real.log N := by
      rw [← huL,Nat.cast_mul]
      change (3*(l : ℝ))*L ≤ u*L
      exact mul_le_mul_of_nonneg_right hlow hL.le
    have hpow : A^(3*l) ≤ N := by
      apply (Real.log_le_log_iff (pow_pos haP _) hN).mp
      rw [Real.log_pow]
      exact hlog
    change (a : ℝ)^(3*l) ≤ (n : ℝ) at hpow
    exact_mod_cast hpow
  have hpow : A^(3*l) ≤ N := by
    change (a : ℝ)^(3*l) ≤ (n : ℝ)
    exact_mod_cast hp
  have hlarge : 36*A*((l : ℝ)+1)^2 ≤ A^l := by
    change 36*(a : ℝ)*((l : ℝ)+1)^2 ≤ (a : ℝ)^l
    exact_mod_cast large_alphabet_power a l ha hl32
  have hUsq : u^2 ≤ (3*((l : ℝ)+1))^2 := by
    have hu0 : 0 ≤ u := by linarith
    have hmul := mul_le_mul hhigh.le hhigh.le hu0 (by positivity : 0 ≤ 3*((l : ℝ)+1))
    nlinarith only [hmul]
  have hnumerator : 4*u^2*L ≤ A^l := by
    calc
      _ ≤ 4*(3*((l : ℝ)+1))^2*A :=
        mul_le_mul (mul_le_mul_of_nonneg_left hUsq (by norm_num)) hLhi
          hL.le (by positivity)
      _ = 36*A*((l : ℝ)+1)^2 := by ring
      _ ≤ _ := hlarge
  have hrootarg : 0 ≤ Real.log N*u/N := by
    have hu0 : 0 ≤ u := by linarith
    rw [← huL]
    exact div_nonneg (mul_nonneg (mul_nonneg hu0 hL.le) hu0) hN.le
  have hε0 : 0 ≤ ε := by dsimp [ε,analyticEpsilon]; positivity
  have hεsq : ε^2*N = 4*u^2*L := by
    change (2*Real.sqrt (Real.log N*u/N))^2*N = _
    rw [mul_pow,Real.sq_sqrt hrootarg,← huL]
    field_simp [hN.ne']
    ring
  have hεhi : ε ≤ (A^l)⁻¹ := by
    have hAp : 0 < A^l := pow_pos haP _
    have hh : ε^2*(A^l)^2 ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hnumerator (sq_nonneg (A^l))
      have hA3 : A^l*(A^l)^2 = A^(3*l) := by
        rw [← pow_mul,← pow_add]
        congr 1
        omega
      rw [← hεsq,hA3] at hmul
      have h := hmul.trans hpow
      by_contra hc
      have hlt : (1 : ℝ) < ε^2*(A^l)^2 := lt_of_not_ge hc
      have hlt' := mul_lt_mul_of_pos_right hlt hN
      nlinarith only [h,hlt']
    have hprod : ε*A^l ≤ 1 := by
      by_contra hc
      have hgt : 1 < ε*A^l := lt_of_not_ge hc
      have hmul := mul_lt_mul_of_pos_right hgt (show 0 < ε*A^l by linarith)
      nlinarith only [hh,hmul,hgt]
    rw [← one_div]
    exact (le_div_iff₀ hAp).mpr hprod
  have hlN : l ≤ n := by
    have hpowlt : 3*l < a^(3*l) := Nat.lt_pow_self (by omega : 1 < a)
    omega
  have hnP : 0 < n := hl.trans_le hlN
  have hm : 0 < n/l := Nat.div_pos hlN hl
  have hmR : 0 < ((n/l : ℕ) : ℝ) := by exact_mod_cast hm
  have hfloor : N ≤ 2*((n/l : ℕ) : ℝ)*(l : ℝ) := by
    change (n : ℝ) ≤ 2*((n/l : ℕ) : ℝ)*(l : ℝ)
    exact_mod_cast floor_half n l hl hlN
  have hNL : 4 ≤ N*L := by
    calc
      _ = 8*(1/2 : ℝ) := by norm_num
      _ ≤ N*L := mul_le_mul hNlarge hLlo (by norm_num) hN.le
  have hUsq' : (3*(l : ℝ))^2 ≤ u^2 := by
    have hmul := mul_le_mul hlow hlow (by positivity : 0 ≤ 3*(l : ℝ))
      (show 0 ≤ u by linarith)
    nlinarith only [hmul]
  have hεN : 12*(l : ℝ) ≤ ε*N := by
    have hh : (12*(l : ℝ))^2 ≤ (ε*N)^2 := by
      calc
        _ = 16*(3*(l : ℝ))^2 := by ring
        _ ≤ 16*u^2 := mul_le_mul_of_nonneg_left hUsq' (by norm_num)
        _ = 4*u^2*4 := by ring
        _ ≤ 4*u^2*(N*L) := mul_le_mul_of_nonneg_left hNL (by positivity)
        _ = _ := by
          calc
            _ = (4*u^2*L)*N := by ring
            _ = _ := by rw [← hεsq]; ring
    by_contra hc
    have hgt := lt_of_not_ge hc
    have hεN0 : 0 ≤ ε*N := mul_nonneg hε0 hN.le
    have hmul := mul_lt_mul_of_pos_right hgt (show 0 < 12*(l : ℝ) by positivity)
    have hmul' := mul_le_mul_of_nonneg_left hgt.le hεN0
    nlinarith only [hh,hmul,hmul']
  have hfloor' := mul_le_mul_of_nonneg_left hfloor hε0
  have hεm : 6 ≤ ε*((n/l : ℕ) : ℝ) := by
    by_contra hc
    have hlt : ε*((n/l : ℕ) : ℝ) < 6 := lt_of_not_ge hc
    have hlt' := mul_lt_mul_of_pos_right hlt hlR
    nlinarith only [hεN,hfloor',hlt']
  have hcon : ConcentrationRange a l n ε :=
    ⟨ha,hl,hnP,hm,(div_le_iff₀ hmR).mpr hεm,hεhi⟩
  have hexp : 4*Real.log N ≤ ε^2*N/(3*(l : ℝ)) := by
    apply (le_div_iff₀ (show 0 < 3*(l : ℝ) by positivity)).mpr
    rw [hεsq,← huL]
    have h := mul_le_mul_of_nonneg_right hlow
      (show 0 ≤ 4*u*L by positivity)
    nlinarith only [h]
  exact ⟨hcon,hp,hexp⟩

/-- Proposition 19 with the explicit sufficient threshold a^96. -/
theorem analyticThresholdStatement_holds : analyticThresholdStatement := by
  intro a n ha h hn
  obtain ⟨hr,hpow,hexp⟩ := analytic_schedule_estimates a n h hn
  refine ⟨hr,?_⟩
  rw [analyticGood,ite_eq_right (Nat.ne_of_gt hr.2.1)]
  exact good_mass_of_exponent a n (analyticLength a n) ha _ hr hpow hexp

/-! ## Passing from tested horizons to bounded domination -/

private theorem contained_prefix_nonempty {a : ℕ} (z : ℕ → Fin a)
    (w : List (Fin a)) (hw : 0 < w.length) (n : ℕ) :
    containedCount w (prefixList z n) = containedBlockCount z w n := by
  have hn : w ≠ [] := List.ne_nil_of_length_pos hw
  rw [containedCount, ite_eq_right hn, finiteSlidingCount, prefix_length,
    containedBlockCount, blockCount_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  exact finiteBlockIndicator_prefix z w n i (by omega)

private theorem contained_mono {a : ℕ} (z : ℕ → Fin a)
    (w : List (Fin a)) {m n : ℕ} (h : m ≤ n) :
    containedBlockCount z w m ≤ containedBlockCount z w n :=
  (blockCount_gap z w (Nat.sub_le_sub_right h _)).1

/-- Lemma 21: eventual domination at every cutoff, with a constant
independent of the tested pattern and the complete driver. -/
theorem good_horizon_domination (a : ℕ) (ha : 2 ≤ a)
    (H t l : ℕ → ℕ) (ε : ℕ → ℝ) (hH : StrictMono H)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ j, (H (j + 1) : ℝ) ≤ C * (H j : ℝ))
    (ht : Tendsto t atTop atTop) (hl : Tendsto l atTop atTop)
    (he : Tendsto ε atTop (𝓝 0)) (x y : ℕ → Fin a)
    (hg : ∀ j, (x, y) ∈ goodSet a (ε j) (t j) (l j) (H j)) :
    ∃ D : ℝ, 0 < D ∧ ∀ q (M : CompleteDriver a a (Fin q))
      (w : List (Fin a)), 0 < w.length → ∀ᶠ n in atTop,
        (containedBlockCount (M.emission x y) w n : ℝ) ≤
          D*(n : ℝ)*((a : ℝ)^w.length)⁻¹ := by
  obtain ⟨C,hCp,hC⟩ := hC
  refine ⟨2*C,by positivity,?_⟩
  intro q M w hw
  cases q with
  | zero => exact Fin.elim0 M.start
  | succ q =>
    obtain ⟨i,hi⟩ := enumerationStatement_holds a ha q M
    let P : ℝ := ((a : ℝ)^w.length)⁻¹
    have hP : 0 < P := by dsimp [P]; positivity
    obtain ⟨Ni,hNi⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (i+1)))
    obtain ⟨Nl,hNl⟩ := eventually_atTop.mp (hl.eventually (eventually_ge_atTop w.length))
    obtain ⟨Ne,hNe⟩ := Metric.tendsto_atTop.mp he P hP
    let J := max Ni (max Nl Ne)
    have htest (j : ℕ) (hj : J ≤ j) :
        (containedBlockCount (M.emission x y) w (H j) : ℝ) ≤
          2*P*(H j : ℝ) := by
      have hji : Ni ≤ j := (le_max_left _ _).trans hj
      have hjl : Nl ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
      have hje : Ne ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
      have hti := hNi j hji
      have htestj := hg j
      change ∀ i, i < t j → ∀ u : List (Fin a), 0 < u.length →
        u.length ≤ l j → (x,y) ∈ goodEvent (enumerateDriver a i).2 (ε j) u (H j) at htestj
      have hgood := htestj i (by omega) w hw (hNl j hjl)
      rw [hi] at hgood
      change |(containedCount w (M.emissionPrefix x y (H j)) : ℝ) -
        (H j : ℝ)/(a : ℝ)^w.length| < ε j*(H j : ℝ) at hgood
      rw [CompleteDriver.emissionPrefix,contained_prefix_nonempty _ w hw] at hgood
      have herr := hNe j hje
      rw [Real.dist_eq,sub_zero] at herr
      have hε : ε j ≤ P := (le_abs_self _).trans herr.le
      have hmul := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (H j))
      have hup := (abs_lt.mp hgood).2
      rw [div_eq_mul_inv] at hup
      change (containedBlockCount (M.emission x y) w (H j) : ℝ) -
        (H j : ℝ)*P < ε j*(H j : ℝ) at hup
      nlinarith only [hmul,hup]
    apply eventually_atTop.mpr
    refine ⟨H J,fun n hn => ?_⟩
    have hex : ∃ k, n < H k := by
      obtain ⟨K,hK⟩ := eventually_atTop.mp
        (hH.tendsto_atTop.eventually (eventually_ge_atTop (n+1)))
      exact ⟨K,by have hh := hK K le_rfl; omega⟩
    let k := Nat.find hex
    have hk : n < H k := Nat.find_spec hex
    have hJk : J < k := by
      by_contra hh
      have hm : H k ≤ H J := hH.monotone (Nat.le_of_not_gt hh)
      omega
    let j := k-1
    have hkj : j+1 = k := by omega
    have hJj : J ≤ j := by omega
    have hjn : H j ≤ n := by
      apply Nat.le_of_not_gt
      exact Nat.find_min hex (show j < Nat.find hex by change j < k; omega)
    have hnext : n < H (j+1) := by rw [hkj]; exact hk
    have hcount : (containedBlockCount (M.emission x y) w n : ℝ) ≤
        (containedBlockCount (M.emission x y) w (H (j+1)) : ℝ) := by
      exact_mod_cast contained_mono (M.emission x y) w hnext.le
    have hjnR : (H j : ℝ) ≤ n := by exact_mod_cast hjn
    calc
      _ ≤ (containedBlockCount (M.emission x y) w (H (j+1)) : ℝ) := hcount
      _ ≤ 2*P*(H (j+1) : ℝ) := htest (j+1) (by omega)
      _ ≤ 2*P*(C*(H j : ℝ)) := mul_le_mul_of_nonneg_left (hC j) (by positivity)
      _ ≤ 2*P*(C*(n : ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hjnR hCp.le) (by positivity)
      _ = _ := by change 2*P*(C*(n : ℝ)) = 2*C*(n : ℝ)*P; ring

/-- The bounded-domination normality criterion used in Lemma 21, isolated as a
remaining lemma rather than as an assumption hidden in a proof. -/
def BoundedNormalityStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ z : ℕ → Fin a, ∀ D : ℝ, 0 < D →
    (∀ w : List (Fin a), 0 < w.length → ∀ᶠ n in atTop,
      (containedBlockCount z w n : ℝ) ≤ D*(n : ℝ)*((a : ℝ)^w.length)⁻¹) →
    IsNormal z

/-- Lemma 21: conditional assembly of the horizon theorem. The two explicit
premises are the bounded-domination criterion and Theorem 1. -/
theorem goodHorizonNormal_of_lemmas
    (hd : BoundedNormalityStatement) (hc : theoremOneStatement) :
    goodHorizonNormalStatement := by
  intro a ha H t l ε hH hC ht hl he x y hg
  obtain ⟨D,hD,hbound⟩ := good_horizon_domination a ha H t l ε hH hC ht hl he x y hg
  have hall : AllTotalEmissionsNormal x y := by
    intro q M
    exact hd a ha (M.emission x y) D hD (hbound q M)
  let L : CompleteDriver a a (Fin 1) := ⟨0,fun _ => .inl (fun _ => 0)⟩
  let R : CompleteDriver a a (Fin 1) := ⟨0,fun _ => .inr (fun _ => 0)⟩
  have hrunL : ∀ n, L.run x y n = ⟨0,n,0⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [CompleteDriver.run,ih]; rfl
  have hrunR : ∀ n, R.run x y n = ⟨0,0,n⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [CompleteDriver.run,ih]; rfl
  have hL : L.emission x y = x := by
    funext n
    rw [CompleteDriver.emission,hrunL]
    rfl
  have hR : R.emission x y = y := by
    funext n
    rw [CompleteDriver.emission,hrunR]
    rfl
  have hx := hall 1 L
  have hy := hall 1 R
  rw [hL] at hx
  rw [hR] at hy
  exact ⟨hall,hx,hy,(hc a ha x y hx hy).2.2.2.2.2.mpr hall⟩

end

end Agafonov.Becher.A3
