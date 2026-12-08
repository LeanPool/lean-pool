/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CoupledMarkovPathLaw

/-!
# Finite-state Markov approximants

This file packages the order-`m` maximal-coupling construction used in Kamae,
*Subsequences of normal sequences* (1973), Lemma 3.1, pp. 136–139.  The path
kernel is normalized and consistent, its first marginal is the Bernoulli law,
and its second marginal agrees with the prescribed stationary law through
block length `m + 1`.
-/

@[expose] public section



namespace Agafonov.Kamae1973
open scoped BigOperators
noncomputable section

private theorem law_eq_of_le {C : Type*} [Fintype C]
    {p q : (n : ℕ) → (Fin n → C) → ℝ}
    (hp : ∀ (n : ℕ) (w : Fin n → C),
      (∑ c : C, p (n + 1) (Fin.snoc w c)) = p n w)
    (hq : ∀ (n : ℕ) (w : Fin n → C),
      (∑ c : C, q (n + 1) (Fin.snoc w c)) = q n w)
    {n k : ℕ} (hn : n ≤ k) (h : p k = q k) : p n = q n := by
  induction k generalizing n with
  | zero =>
      have hnzero : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      exact h
  | succ k ih =>
      by_cases htop : n = k + 1
      · subst n
        exact h
      · have hn' : n ≤ k := by omega
        apply ih hn'
        funext w
        rw [← hp k w, ← hq k w, h]

private theorem sum_law_snoc (μ : BlockFamily Bool) (m : ℕ) (y : Bool) :
    (∑ v : Fin m → Bool, μ.law (m + 1) (Fin.snoc v y)) =
      μ.law 1 (fun _ => y) := by
  induction m with
  | zero =>
      rw [Fintype.sum_unique]
      apply congrArg (μ.law 1)
      exact Fin.snoc_zero _ y
  | succ m ih =>
      calc
        (∑ v : Fin (m + 1) → Bool,
            μ.law ((m + 1) + 1) (Fin.snoc v y)) =
            ∑ cv : Bool × (Fin m → Bool),
              μ.law ((m + 1) + 1)
                (Fin.snoc (Fin.cons cv.1 cv.2) y) := by
          exact ((Fin.consEquiv
            (fun _ : Fin (m + 1) => Bool)).sum_comp
              (fun v => μ.law ((m + 1) + 1) (Fin.snoc v y))).symm
        _ = ∑ cv : Bool × (Fin m → Bool),
              μ.law ((m + 1) + 1)
                (Fin.cons cv.1 (Fin.snoc cv.2 y)) := by
          apply Finset.sum_congr rfl
          intro cv _
          rw [Fin.cons_snoc_eq_snoc_cons]
        _ = ∑ c : Bool, ∑ v : Fin m → Bool,
              μ.law ((m + 1) + 1)
                (Fin.cons c (Fin.snoc v y)) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ v : Fin m → Bool, ∑ c : Bool,
              μ.law ((m + 1) + 1)
                (Fin.cons c (Fin.snoc v y)) := by
          rw [Finset.sum_comm]
        _ = ∑ v : Fin m → Bool,
              μ.law (m + 1) (Fin.snoc v y) := by
          apply Finset.sum_congr rfl
          intro v _
          exact μ.shift_invariant (m + 1) (Fin.snoc v y)
        _ = μ.law 1 (fun _ => y) := ih

/-- The order-`m` maximal-coupling law is a stationary block family, as in
Kamae 1973, Lemma 3.1 (pp. 136–139). -/
noncomputable def approximant {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1) (m : ℕ) :
    BlockFamily (Fin b × Bool) where
  law := approximantLaw P aStar μ m
  nonneg := by
    intro n z
    unfold approximantLaw
    exact Finset.sum_nonneg fun v _ =>
      mul_nonneg (μ.nonneg m v)
        (coupledPathWeight_nonneg P aStar μ hp0 hp1 m n v z)
  normalized := by
    intro n
    unfold approximantLaw
    calc
      (∑ z : Fin n → Fin b × Bool, ∑ v : Fin m → Bool,
          μ.law m v * coupledPathWeight P aStar μ m n v z) =
          ∑ v : Fin m → Bool, ∑ z : Fin n → Fin b × Bool,
            μ.law m v * coupledPathWeight P aStar μ m n v z := by
        rw [Finset.sum_comm]
      _ = ∑ v : Fin m → Bool,
            μ.law m v *
              (∑ z : Fin n → Fin b × Bool,
                coupledPathWeight P aStar μ m n v z) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
      _ = ∑ v : Fin m → Bool, μ.law m v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [coupledPathWeight_sum P aStar μ hp1, mul_one]
      _ = 1 := μ.normalized m
  prefix_consistent := by
    intro n z
    unfold approximantLaw
    calc
      (∑ c : Fin b × Bool, ∑ v : Fin m → Bool,
          μ.law m v *
            coupledPathWeight P aStar μ m (n + 1) v (Fin.snoc z c)) =
          ∑ v : Fin m → Bool, ∑ c : Fin b × Bool,
            μ.law m v *
              coupledPathWeight P aStar μ m (n + 1) v
                (Fin.snoc z c) := by
        rw [Finset.sum_comm]
      _ = ∑ v : Fin m → Bool,
            μ.law m v *
              (∑ c : Fin b × Bool,
                coupledPathWeight P aStar μ m (n + 1) v
                  (Fin.snoc z c)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
      _ = ∑ v : Fin m → Bool,
            μ.law m v * coupledPathWeight P aStar μ m n v z := by
        apply Finset.sum_congr rfl
        intro v _
        rw [coupledPathWeight_prefix P aStar μ hp1]
  shift_invariant := by
    intro n z
    exact approximantLaw_shift_invariant P aStar μ hp1 m n z

/-- The bundled approximant has the defining finite-block law. -/
theorem approximant_law {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m n : ℕ) (z : Fin n → Fin b × Bool) :
    (approximant P aStar μ hp0 hp1 m).law n z =
      approximantLaw P aStar μ m n z := rfl

/-- Every approximant has Bernoulli first marginal, the first marginal identity in
Kamae 1973, Lemma 3.1 (pp. 136–139). -/
theorem approximant_fst {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m n : ℕ) :
    (approximant P aStar μ hp0 hp1 m).fst n =
      fun u : Fin n → Fin b => ∏ i : Fin n, P.prob (u i) := by
  classical
  funext u
  change
    (∑ y : Fin n → Bool, ∑ v : Fin m → Bool,
      μ.law m v *
        coupledPathWeight P aStar μ m n v (pairWord u y)) =
      ∏ i : Fin n, P.prob (u i)
  rw [Finset.sum_comm]
  calc
    (∑ v : Fin m → Bool, ∑ y : Fin n → Bool,
        μ.law m v *
          coupledPathWeight P aStar μ m n v (pairWord u y)) =
        ∑ v : Fin m → Bool,
          μ.law m v *
            (∑ y : Fin n → Bool,
              coupledPathWeight P aStar μ m n v (pairWord u y)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
    _ = ∑ v : Fin m → Bool,
          μ.law m v * (∏ i : Fin n, P.prob (u i)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [coupledPathWeight_sum_bool P aStar μ hp1]
    _ = (∑ v : Fin m → Bool, μ.law m v) *
          (∏ i : Fin n, P.prob (u i)) := by
      rw [Finset.sum_mul]
    _ = ∏ i : Fin n, P.prob (u i) := by
      rw [μ.normalized, one_mul]

private theorem approximant_snd_at_memory_succ {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m : ℕ) :
    (approximant P aStar μ hp0 hp1 m).snd (m + 1) = μ.law (m + 1) := by
  classical
  funext y
  change
    (∑ u : Fin (m + 1) → Fin b, ∑ v : Fin m → Bool,
      μ.law m v *
        coupledPathWeight P aStar μ m (m + 1) v (pairWord u y)) =
      μ.law (m + 1) y
  rw [Finset.sum_comm]
  calc
    (∑ v : Fin m → Bool, ∑ u : Fin (m + 1) → Fin b,
        μ.law m v *
          coupledPathWeight P aStar μ m (m + 1) v (pairWord u y)) =
        ∑ v : Fin m → Bool,
          μ.law m v *
            (∑ u : Fin (m + 1) → Fin b,
              coupledPathWeight P aStar μ m (m + 1) v
                (pairWord u y)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
    _ = ∑ v : Fin m → Bool,
          μ.law m v * boolPathWeight μ m (m + 1) v y := by
      apply Finset.sum_congr rfl
      intro v _
      rw [coupledPathWeight_sum_letter P aStar μ hp1]
    _ = μ.law (m + 1) y := boolPathWeight_long_marginal μ m y

/-- Up through memory length plus one, the second marginal of the approximant is
exactly the prescribed stationary block law, as in Kamae 1973, Lemma 3.1
(pp. 136–139). -/
theorem approximant_snd {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    {m n : ℕ} (hn : n ≤ m + 1) :
    (approximant P aStar μ hp0 hp1 m).snd n = μ.law n := by
  exact law_eq_of_le
    (p := fun r => (approximant P aStar μ hp0 hp1 m).snd r)
    (q := μ.law)
    (snd_prefix_consistent (approximant P aStar μ hp0 hp1 m))
    μ.prefix_consistent hn
    (approximant_snd_at_memory_succ P aStar μ hp0 hp1 m)

/-- The distinguished one-letter mass is the averaged maximal-coupling overlap,
the formula in Kamae 1973, Lemma 3.1 (pp. 136–139). -/
theorem approximant_one_aStar_true {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m : ℕ) :
    (approximant P aStar μ hp0 hp1 m).law 1
        (fun _ => (aStar, true)) =
      ∑ v : Fin m → Bool,
        μ.law m v * min (P.prob aStar) (predictor μ m v) := by
  change
    (∑ v : Fin m → Bool,
      μ.law m v *
        coupledPathWeight P aStar μ m 1 v
          (fun _ => (aStar, true))) =
      ∑ v : Fin m → Bool,
        μ.law m v * min (P.prob aStar) (predictor μ m v)
  apply Finset.sum_congr rfl
  intro v _
  simp [coupledPathWeight, maxCoupling_aStar_true]

/-- The one-density of a stationary block family is the average of its
order-`m` predictor, the identity used in Kamae 1973, Lemma 3.1
(pp. 136–139). -/
theorem law_one_true_eq_sum_predictor (μ : BlockFamily Bool) (m : ℕ) :
    μ.law 1 (fun _ => true) =
      ∑ v : Fin m → Bool, μ.law m v * predictor μ m v := by
  calc
    μ.law 1 (fun _ => true) =
        ∑ v : Fin m → Bool,
          μ.law (m + 1) (Fin.snoc v true) :=
      (sum_law_snoc μ m true).symm
    _ = ∑ v : Fin m → Bool,
          μ.law m v * predictor μ m v := by
      apply Finset.sum_congr rfl
      intro v _
      exact (law_mul_predictor μ m v).symm

end

end Agafonov.Kamae1973
