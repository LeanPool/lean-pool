/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CorrelatedJoiningDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The maximal coupling and the finite predictor (Kamae 1973, Lemma 3.1)

Finite facts behind the coupled order-`m` Markov approximation in the proof of
Lemma 3.1 of T. Kamae, *Subsequences of normal sequences*, Israel J. Math. 16 (1973),
p. 136: the maximal coupling `maxCoupling P aStar q` is a probability law on
`Fin b × Bool` with marginals `P` and `Bernoulli q` and mass `min (P aStar) q` on
`(aStar, true)`; the predictor lies in `[0, 1]` and factors each `(m+1)`-block mass as
state mass times transition probability; and the `m`-block law is stationary for the
shift-register transition.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

variable {b : ℕ} (P : LetterDistribution b) (aStar : Fin b)
  (μ : BlockFamily Bool)

private theorem sum_prob_off :
    (∑ a ∈ (Finset.univ : Finset (Fin b)).erase aStar, P.prob a) =
      1 - P.prob aStar := by
  classical
  have h := (Finset.univ : Finset (Fin b)).sum_erase_add
    P.prob (Finset.mem_univ aStar)
  rw [P.sum_eq_one] at h
  linarith

private theorem sum_maxCoupling_off (q : ℝ) (y : Bool) :
    (∑ a ∈ (Finset.univ : Finset (Fin b)).erase aStar,
      maxCoupling P aStar q (a, y)) =
      (∑ a ∈ (Finset.univ : Finset (Fin b)).erase aStar, P.prob a) *
        (if y then q - min (P.prob aStar) q
         else 1 - P.prob aStar - q + min (P.prob aStar) q) /
        (1 - P.prob aStar) := by
  classical
  calc
    (∑ a ∈ (Finset.univ : Finset (Fin b)).erase aStar,
        maxCoupling P aStar q (a, y)) =
        ∑ a ∈ (Finset.univ : Finset (Fin b)).erase aStar,
          P.prob a *
            (if y then q - min (P.prob aStar) q
             else 1 - P.prob aStar - q + min (P.prob aStar) q) /
            (1 - P.prob aStar) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [maxCoupling, ite_eq_right (Finset.ne_of_mem_erase ha)]
    _ = (∑ a ∈ (Finset.univ : Finset (Fin b)).erase aStar, P.prob a) *
        (if y then q - min (P.prob aStar) q
         else 1 - P.prob aStar - q + min (P.prob aStar) q) /
        (1 - P.prob aStar) := by
      simp only [div_eq_mul_inv, mul_assoc]
      rw [← Finset.sum_mul]

/-- The maximal coupling kernel is nonnegative on the unit interval, as used in
Kamae 1973, Lemma 3.1, p. 136. -/
theorem maxCoupling_nonneg
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : Fin b × Bool) :
    0 ≤ maxCoupling P aStar q z := by
  rcases z with ⟨a, y⟩
  by_cases ha : a = aStar
  · subst a
    cases y with
    | false =>
        rw [maxCoupling, ite_eq_left rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact sub_nonneg.mpr (min_le_left _ _)
    | true =>
        rw [maxCoupling, ite_eq_left rfl]
        simp only [↓reduceIte]
        exact le_min hp0.le hq0
  · have hden : 0 ≤ 1 - P.prob aStar := (sub_pos.mpr hp1).le
    cases y with
    | false =>
        have hcoef :
            0 ≤ 1 - P.prob aStar - q + min (P.prob aStar) q := by
          by_cases hqp : q ≤ P.prob aStar
          · rw [min_eq_right hqp]
            linarith
          · have hpq : P.prob aStar ≤ q := le_of_lt (lt_of_not_ge hqp)
            rw [min_eq_left hpq]
            linarith
        rw [maxCoupling, ite_eq_right ha]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact div_nonneg (mul_nonneg (P.nonneg a) hcoef) hden
    | true =>
        have hcoef : 0 ≤ q - min (P.prob aStar) q :=
          sub_nonneg.mpr (min_le_right _ _)
        rw [maxCoupling, ite_eq_right ha]
        simp only [↓reduceIte]
        exact div_nonneg (mul_nonneg (P.nonneg a) hcoef) hden

/-- Summing the maximal coupling over the binary coordinate recovers the letter
law, as in Kamae 1973, Lemma 3.1, Step 3.2. -/
theorem maxCoupling_sum_snd
    (hp1 : P.prob aStar < 1) (q : ℝ) (a : Fin b) :
    ∑ y : Bool, maxCoupling P aStar q (a, y) = P.prob a := by
  classical
  have hden : 1 - P.prob aStar ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  rw [Fintype.sum_bool]
  by_cases ha : a = aStar
  · subst a
    simp only [maxCoupling, ↓reduceIte, Bool.false_eq_true]
    ring
  · simp only [maxCoupling, ha, ↓reduceIte, Bool.false_eq_true]
    field_simp [hden]
    ring

/-- Summing the maximal coupling over the letter coordinate recovers the
Bernoulli law, as in Kamae 1973, Lemma 3.1, Step 3.2. -/
theorem maxCoupling_sum_fst
    (hp1 : P.prob aStar < 1) (q : ℝ) (y : Bool) :
    ∑ a : Fin b, maxCoupling P aStar q (a, y) =
      if y then q else 1 - q := by
  classical
  have hden : 1 - P.prob aStar ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  rw [← (Finset.univ : Finset (Fin b)).sum_erase_add
    (fun a => maxCoupling P aStar q (a, y)) (Finset.mem_univ aStar)]
  rw [sum_maxCoupling_off P aStar q y, sum_prob_off P aStar]
  cases y with
  | false =>
      simp only [maxCoupling, Bool.false_eq_true, ↓reduceIte]
      field_simp [hden]
      ring
  | true =>
      simp only [maxCoupling, ↓reduceIte]
      field_simp [hden]
      ring

/-- The maximal coupling has total mass one, as in Kamae 1973, Lemma 3.1,
Step 3.2. -/
theorem maxCoupling_sum
    (hp1 : P.prob aStar < 1) (q : ℝ) :
    ∑ z : Fin b × Bool, maxCoupling P aStar q z = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ a : Fin b, ∑ y : Bool, maxCoupling P aStar q (a, y)) =
        ∑ a : Fin b, P.prob a := by
      apply Finset.sum_congr rfl
      intro a _
      exact maxCoupling_sum_snd P aStar hp1 q a
    _ = 1 := P.sum_eq_one

/-- The distinguished true atom of the maximal coupling has mass `min p q`, as
in Kamae 1973, Lemma 3.1, Step 3.2. -/
theorem maxCoupling_aStar_true (q : ℝ) :
    maxCoupling P aStar q (aStar, true) = min (P.prob aStar) q := by
  simp [maxCoupling]

private theorem law_snoc_eq_zero
    (m : ℕ) (v : Fin m → Bool) (hzero : μ.law m v = 0) (y : Bool) :
    μ.law (m + 1) (Fin.snoc v y) = 0 := by
  have hsum := μ.prefix_consistent m v
  rw [Fintype.sum_bool] at hsum
  have htrue := μ.nonneg (m + 1) (Fin.snoc v true)
  have hfalse := μ.nonneg (m + 1) (Fin.snoc v false)
  cases y <;> linarith

/-- The finite predictor is nonnegative, including on zero-mass states, as in
Kamae 1973, Lemma 3.1, Step 2.1. -/
theorem predictor_nonneg (m : ℕ) (v : Fin m → Bool) :
    0 ≤ predictor μ m v := by
  by_cases hzero : μ.law m v = 0
  · simp [predictor, hzero]
  · rw [predictor, ite_eq_right hzero]
    exact div_nonneg (μ.nonneg (m + 1) (Fin.snoc v true)) (μ.nonneg m v)

/-- The finite predictor is at most one by right consistency, as in Kamae 1973,
Lemma 3.1, Step 2.1. -/
theorem predictor_le_one (m : ℕ) (v : Fin m → Bool) :
    predictor μ m v ≤ 1 := by
  by_cases hzero : μ.law m v = 0
  · simp [predictor, hzero]
  · have hsplit := μ.prefix_consistent m v
    rw [Fintype.sum_bool] at hsplit
    have hdenpos : 0 < μ.law m v :=
      lt_of_le_of_ne (μ.nonneg m v) (Ne.symm hzero)
    have htruele : μ.law (m + 1) (Fin.snoc v true) ≤ μ.law m v := by
      linarith [μ.nonneg (m + 1) (Fin.snoc v false)]
    rw [predictor, ite_eq_right hzero]
    apply (div_le_iff₀ hdenpos).2
    simpa only [one_mul] using htruele

/-- Multiplying the finite predictor by the state mass gives the true extension
mass, including zero-mass states, as in Kamae 1973, Lemma 3.1, Step 2.1. -/
theorem law_mul_predictor (m : ℕ) (v : Fin m → Bool) :
    μ.law m v * predictor μ m v =
      μ.law (m + 1) (Fin.snoc v true) := by
  by_cases hzero : μ.law m v = 0
  · have hnext := law_snoc_eq_zero μ m v hzero true
    rw [predictor, ite_eq_left hzero, mul_zero, hnext]
  · rw [predictor, ite_eq_right hzero, div_eq_mul_inv]
    calc
      μ.law m v *
          (μ.law (m + 1) (Fin.snoc v true) * (μ.law m v)⁻¹) =
          μ.law (m + 1) (Fin.snoc v true) *
            (μ.law m v * (μ.law m v)⁻¹) := by
        ring
      _ = μ.law (m + 1) (Fin.snoc v true) := by
        rw [mul_inv_cancel₀ hzero, mul_one]

/-- Multiplying one minus the finite predictor by the state mass gives the false
extension mass, as in Kamae 1973, Lemma 3.1, Step 2.1. -/
theorem law_mul_one_sub_predictor (m : ℕ) (v : Fin m → Bool) :
    μ.law m v * (1 - predictor μ m v) =
      μ.law (m + 1) (Fin.snoc v false) := by
  have hsplit := μ.prefix_consistent m v
  rw [Fintype.sum_bool] at hsplit
  rw [mul_sub, mul_one, law_mul_predictor μ m v]
  linarith

/-- The binary transition factorization combines the two predictor identities,
as in Kamae 1973, Lemma 3.1, Step 3.3. -/
theorem law_mul_transition (m : ℕ) (v : Fin m → Bool) (y : Bool) :
    μ.law m v *
      (if y then predictor μ m v else 1 - predictor μ m v) =
      μ.law (m + 1) (Fin.snoc v y) := by
  cases y with
  | false => exact law_mul_one_sub_predictor μ m v
  | true => exact law_mul_predictor μ m v

private theorem shiftState_cons
    {m : ℕ} (c : Bool) (v : Fin m → Bool) (y : Bool) :
    shiftState (Fin.cons c v) y = Fin.snoc v y := by
  unfold shiftState
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.tail_cons]

private def stateSnocEquiv (n : ℕ) :
    (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
  (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool))

@[simp] private theorem stateSnocEquiv_apply (n : ℕ)
    (v : Fin n → Bool) (y : Bool) :
    stateSnocEquiv n (v, y) = Fin.snoc v y := by
  rfl

private theorem snoc_cons_init_last
    {m : ℕ} (c : Bool) (w : Fin (m + 1) → Bool) :
    (Fin.snoc (Fin.cons c (Fin.init w)) (w (Fin.last m)) : Fin (m + 2) → Bool) =
      (Fin.cons c w : Fin (m + 2) → Bool) := by
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.snoc_init_self]

/-- The `m`-block state law is stationary for the predictor transition, by left
consistency as in Kamae 1973, Lemma 3.1, Step 3.3. -/
theorem state_law_stationary (m : ℕ) (w : Fin m → Bool) :
    (∑ v : Fin m → Bool, ∑ y : Bool,
      if shiftState v y = w then
        μ.law (m + 1) (Fin.snoc v y)
      else 0) = μ.law m w := by
  classical
  cases m with
  | zero =>
      rw [Fintype.sum_unique]
      refine (Finset.sum_congr rfl
        (fun y _ => ite_eq_left (Subsingleton.elim _ _))).trans ?_
      have hw : w = (default : Fin 0 → Bool) := Subsingleton.elim _ _
      subst hw
      exact μ.prefix_consistent 0 (default : Fin 0 → Bool)
  | succ n =>
      calc
        (∑ v : Fin (n + 1) → Bool, ∑ y : Bool,
            if shiftState v y = w then
              μ.law ((n + 1) + 1) (Fin.snoc v y)
            else 0) =
            ∑ cv : Bool × (Fin n → Bool), ∑ y : Bool,
              if shiftState
                  ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) cv) y = w then
                μ.law ((n + 1) + 1)
                  (Fin.snoc
                    ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) cv) y)
              else 0 := by
          exact ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp
            (fun v => ∑ y : Bool,
              if shiftState v y = w then
                μ.law ((n + 1) + 1) (Fin.snoc v y)
              else 0)).symm
        _ = ∑ cv : Bool × (Fin n → Bool), ∑ y : Bool,
              if shiftState (Fin.cons cv.1 cv.2) y = w then
                μ.law ((n + 1) + 1) (Fin.snoc (Fin.cons cv.1 cv.2) y)
              else 0 := by
          rfl
        _ = ∑ c : Bool, ∑ v : Fin n → Bool, ∑ y : Bool,
              if shiftState (Fin.cons c v) y = w then
                μ.law ((n + 1) + 1) (Fin.snoc (Fin.cons c v) y)
              else 0 := by
          rw [Fintype.sum_prod_type]
        _ = ∑ c : Bool, μ.law ((n + 1) + 1) (Fin.cons c w) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [← Fintype.sum_prod_type']
          calc
            (∑ vy : (Fin n → Bool) × Bool,
                if shiftState (Fin.cons c vy.1) vy.2 = w then
                  μ.law ((n + 1) + 1)
                    (Fin.snoc (Fin.cons c vy.1) vy.2)
                else 0) =
                ∑ vy : (Fin n → Bool) × Bool,
                  if stateSnocEquiv n vy = w then
                    μ.law ((n + 1) + 1)
                      (Fin.snoc
                        (Fin.cons c (Fin.init (stateSnocEquiv n vy)))
                        ((stateSnocEquiv n vy) (Fin.last n)))
                  else 0 := by
              apply Finset.sum_congr rfl
              intro vy _
              rcases vy with ⟨v, y⟩
              simp only [stateSnocEquiv_apply, shiftState_cons,
                Fin.init_snoc, Fin.snoc_last]
            _ = ∑ t : Fin (n + 1) → Bool,
                  if t = w then
                    μ.law ((n + 1) + 1)
                      (Fin.snoc (Fin.cons c (Fin.init t)) (t (Fin.last n)))
                  else 0 := by
              exact (stateSnocEquiv n).sum_comp
                (fun t => if t = w then
                  μ.law ((n + 1) + 1)
                    (Fin.snoc (Fin.cons c (Fin.init t)) (t (Fin.last n)))
                else 0)
            _ = μ.law ((n + 1) + 1)
                (Fin.snoc (Fin.cons c (Fin.init w)) (w (Fin.last n))) := by
              simp
            _ = μ.law ((n + 1) + 1) (Fin.cons c w) := by
              rw [snoc_cons_init_last]
        _ = μ.law (n + 1) w := μ.shift_invariant (n + 1) w


end
end Agafonov.Kamae1973
