/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Basic
public import LeanPool.OrdinaryChowla.Law.Actions
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exposing the prime residues in increasing order

A step may read every earlier prime residue. A shift by a multiple of
the earlier primes which is one modulo the new prime resamples the new
residue and leaves every earlier step unchanged. An exponential moment
then pays for choosing a record after all the residues have been read.
-/

@[expose] public section
open Finset
open scoped BigOperators
open Real (exp log)
noncomputable section
namespace Chowla.Combine
open Law

variable {S : Finset ℕ} {t : ℝ} {σ : Type*}

/-- A centered test of the next prime after the smaller residues are fixed. -/
structure Steps (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : Prop where
  bounded : ∀ p ∈ S, ∀ n, |F p n| ≤ 3
  stable : ∀ p ∈ S, ∀ r, (∀ q ∈ S, q ≤ p → q ∣ r) → ∀ n, F p (n + r) = F p n
  center : ∀ p ∈ S, ∀ r, (∀ q ∈ S, q < p → q ∣ r) → r ≡ 1 [MOD p] →
    ∀ n, ∑ j ∈ range p, F p (n + j * r) = 0

theorem I_average_shift {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

theorem bdd_exp {f : Obs} (hf : Bdd f) : Bdd fun X n => exp (f X n) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨exp a, fun X n => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (ha X n))⟩

variable {F : ℕ → ℕ → ℝ}

theorem Steps.exp_bdd (h : Steps S F) (A : Finset ℕ) (ha : A ⊆ S) (t : ℝ) :
    Bdd (fun _ n => exp (t * ∑ p ∈ A, F p n)) :=
  bdd_exp ((bdd_const t).mul (bdd_sum A (fun p _ n => F p n) fun p hp =>
    ⟨3, fun _ => h.bounded p (ha hp)⟩))

/-- A maximal prime can be integrated out directly in the ordinary law. -/
theorem Steps.exp_bound (h : Steps S F) (hp : ∀ p ∈ S, Nat.Prime p)
    (ht : |t| ≤ 1 / 3) (u : Cut) (b : ℕ) (A : Finset ℕ) (ha : A ⊆ S) :
    I u b (fun _ n => exp (t * ∑ p ∈ A, F p n)) ≤
      b * exp (A.card * (9 * t ^ 2)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert p A hlt ih =>
    have hp' := ha (mem_insert_self p A)
    have hA : A ⊆ S := subset_trans (subset_insert ..) ha
    have hn : p ∉ A := fun h => (hlt _ h).false
    let R := S.filter (· < p)
    have hc : Nat.Coprime p (Erase.modulus R) := by
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨hq, hqp⟩ := mem_filter.mp hq
      exact (Nat.coprime_primes (hp p hp') (hp q hq)).mpr hqp.ne'
    obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder hc 1 0
    have hd (q : ℕ) (hq : q ∈ S) (hqp : q < p) : q ∣ r :=
      dvd_trans (Erase.dvd_modulus (S := R) (mem_filter.mpr ⟨hq, hqp⟩))
        (Nat.modEq_zero_iff_dvd.mp hr')
    let f : Obs := fun _ n => exp (t * ∑ q ∈ insert p A, F q n)
    let g : Obs := fun _ n => exp (t * ∑ q ∈ A, F q n)
    have hf : Bdd f := h.exp_bdd _ ha t
    have hg : Bdd g := h.exp_bdd _ hA t
    have hh : (range p).Nonempty := nonempty_range_iff.mpr (hp p hp').ne_zero
    have hb := bdd_expect (range p) (fun j X n => f X (n + j * r)) fun j _ => hf.comp (· + j * r)
    change I u b f ≤ _
    rw [← I_average_shift u b hf (range p) hh (· * r)]
    calc
      _ ≤ I u b (fun X n => exp (9 * t ^ 2) * g X n) := by
        apply I_mono u b hb ((bdd_const _).mul hg)
        intro X n
        have he (j : ℕ) :
            f X (n + j * r) = exp (t * F p (n + j * r)) * g X n := by
          dsimp only [f, g]
          rw [sum_insert hn, mul_add, Real.exp_add]
          have hsum : (∑ q ∈ A, F q (n + j * r)) = ∑ q ∈ A, F q n := by
            refine sum_congr rfl fun q hq => h.stable q (hA hq) _ ?_ n
            exact fun z hz hle => dvd_mul_of_dvd_right (hd z hz (hle.trans_lt (hlt q hq))) j
          rw [hsum]
        simp only [he, ← expect_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [expect_eq_sum_div_card, card_range, div_le_iff₀
          (Nat.cast_pos.mpr (hp p hp').pos : 0 < (p : ℝ)), mul_comm]
        exact Erase.sum_exp_centered ht (h.center p hp' r hd hr n)
          (fun j _ => h.bounded p hp' _)
      _ = exp (9 * t ^ 2) * I u b g := I_const_mul _ _ _ hg
      _ ≤ exp (9 * t ^ 2) * (b * exp (A.card * (9 * t ^ 2))) :=
        mul_le_mul_of_nonneg_left (ih hA) (Real.exp_pos _).le
      _ = _ := by
        rw [card_insert_of_notMem hn, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
        ring

private theorem I_le_of_exp_le (u : Cut) (b : ℕ) {f : Obs} (hf : Bdd f) {a : ℝ}
    (h : I u b (fun X n => exp (f X n)) ≤ b * exp a) :
    I u b f ≤ b * a := by
  have hlin := I_mono u b ((hf.sub (bdd_const a)).add (bdd_const 1))
    ((bdd_exp hf).mul (bdd_const (exp (-a)))) (fun X n => by
      rw [← Real.exp_add, ← sub_eq_add_neg]
      exact Real.add_one_le_exp _)
  rw [I_add _ _ (hf.sub (bdd_const a)) (bdd_const 1), I_sub _ _ hf (bdd_const a),
    I_const, I_const, I_mul_const _ _ (bdd_exp hf)] at hlin
  have h' := hlin.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
  linarith only [h']

/-- Cost for selecting among D records when there are M prime rows. -/
def price (M D : ℕ) (t : ℝ) : ℝ := 9 * t + log D / M / t

theorem I_adapted [Fintype σ] (u : Cut) (b : ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, Nat.Prime p) (Z : ℕ → ℕ → σ) (G : σ → ℕ → ℕ → ℝ)
    (hG : ∀ d, Steps S (G d)) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => 𝔼 p ∈ S, G (Z X n) p n) ≤
      b * price S.card (Fintype.card σ) t := by
  let F (d : σ) : Obs := fun _ n => exp (t * ∑ p ∈ S, G d p n)
  let g : Obs := fun X n => ∑ p ∈ S, G (Z X n) p n
  have hF : ∀ d ∈ univ, Bdd (F d) := fun d _ => (hG d).exp_bdd S (subset_refl _) t
  have hg : Bdd g := bdd_sum S (fun p X n => G (Z X n) p n)
    (fun p h => ⟨3, fun X n => (hG _).bounded p h n⟩)
  have ht'' : |t| ≤ 1 / 3 := by rwa [abs_of_pos ht]
  let : Nonempty σ := ⟨Z 0 0⟩
  have hσ : 0 < (Fintype.card σ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have he : I u b (fun X n => exp (t * g X n)) ≤
      b * exp (log (Fintype.card σ) + S.card * (9 * t ^ 2)) := by
    refine (I_mono u b (bdd_exp ((bdd_const t).mul hg)) (bdd_sum univ F hF)
      (fun X n => single_le_sum (f := fun d => F d X n)
        (fun d _ => (Real.exp_pos _).le) (mem_univ (Z X n)))).trans ?_
    rw [I_sum _ _ _ _ hF]
    refine (sum_le_card_nsmul univ (fun d => I u b (F d))
      (b * exp (S.card * (9 * t ^ 2))) (fun d _ => (hG d).exp_bound hp ht'' u b S
        (subset_refl _))).trans ?_
    rw [card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log hσ]
    exact le_of_eq (by ring)
  have hav := I_le_of_exp_le u b ((bdd_const t).mul hg) he
  rw [I_const_mul _ _ _ hg] at hav
  simp only [expect_eq_sum_div_card, div_eq_mul_inv, price]
  rw [I_mul_const _ _ hg]
  field_simp
  linarith only [hav]

end Chowla.Combine
