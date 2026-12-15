/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveBinaryOperations
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawFactorEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Pair empirical laws and finite Boolean factors

The joint empirical law of two binary sequences has exactly their individual
empirical laws as marginals. Coordinatewise conjunction is a deterministic
factor of this joint law, so the entropy of conjunction is at most the sum of
the two empirical entropies. This is the finite-block argument in Kamae (1973),
Lemma 5.1, pp. 147–148.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- The empirical law of simultaneously observed binary blocks, with both
coordinates sampled at the same start. Kamae (1973), Lemma 5.1. -/
noncomputable def empiricalPairLaw
    (α β : ℕ → Bool) (N n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool)) → ℝ :=
  fun uv =>
    empiricalLaw (fun k => (α k, β k)) N n
      (fun i => (uv.1 i, uv.2 i))

/-- Coordinatewise conjunction of two binary words, as in Kamae (1973),
Lemma 5.1. -/
def andWord {n : ℕ}
    (uv : (Fin n → Bool) × (Fin n → Bool)) :
    Fin n → Bool :=
  fun i => uv.1 i && uv.2 i

private def observedWord {C : Type*}
    (x : ℕ → C) (i n : ℕ) : Fin n → C :=
  fun j => x (i + j.val)

private def letterMapWord {A B : Type*} {n : ℕ}
    (f : A → B) (u : Fin n → A) : Fin n → B :=
  fun j => f (u j)

private theorem letterMapWord_observedWord {A B : Type*}
    (x : ℕ → A) (f : A → B) (i n : ℕ) :
    letterMapWord f (observedWord x i n) =
      observedWord (fun k => f (x k)) i n := rfl

private def binaryPairWordEquiv (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) where
  toFun uv i := (uv.1 i, uv.2 i)
  invFun u := (fun i => (u i).1, fun i => (u i).2)
  left_inv uv := by ext i <;> rfl
  right_inv u := by funext i; exact Prod.eta (u i)

private theorem wordCount_ofFn_succ {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn w) (N + 1) =
      wordCount x (List.ofFn w) N +
        if w = observedWord x N n then 1 else 0 := by
  simp [wordCount, List.range_succ, prefixList, eq_comm]
  rfl

private theorem wordCount_sum_hits_nat {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    wordCount x (List.ofFn w) N =
      ∑ i ∈ Finset.range N,
        if w = observedWord x i n then 1 else 0 := by
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      rw [wordCount_ofFn_succ, Finset.sum_range_succ, ih]

private theorem wordCount_sum_hits_real {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    (wordCount x (List.ofFn w) N : ℝ) =
      ∑ i ∈ Finset.range N,
        if w = observedWord x i n then (1 : ℝ) else 0 := by
  have hc := congrArg (fun m : ℕ => (m : ℝ))
    (wordCount_sum_hits_nat x N n w)
  calc
    (wordCount x (List.ofFn w) N : ℝ) =
        ∑ i ∈ Finset.range N,
          ((if w = observedWord x i n then 1 else 0 : ℕ) : ℝ) := by
      simpa only [Nat.cast_sum] using hc
    _ = ∑ i ∈ Finset.range N,
          if w = observedWord x i n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w = observedWord x i n <;> simp [hi]

private theorem fiber_hit_sum {A B : Type*}
    [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : A → B) (a : A) (b : B) :
    (∑ u : A, if f u = b then
        (if u = a then (1 : ℝ) else 0) else 0) =
      if f a = b then (1 : ℝ) else 0 := by
  classical
  calc
    (∑ u : A, if f u = b then
        (if u = a then (1 : ℝ) else 0) else 0) =
      ∑ u : A, if u = a then
        (if f a = b then (1 : ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u = a
      · subst u
        simp
      · simp [hu]
    _ = if f a = b then (1 : ℝ) else 0 := by simp

private theorem wordCount_map_fiber
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (f : A → B) (N n : ℕ) (w : Fin n → B) :
    (∑ u : Fin n → A,
      if letterMapWord f u = w then
        (wordCount x (List.ofFn u) N : ℝ) else 0) =
      (wordCount (fun k => f (x k)) (List.ofFn w) N : ℝ) := by
  classical
  have hpoint (i : ℕ) :
      (∑ u : Fin n → A,
        if letterMapWord f u = w then
          (if u = observedWord x i n then (1 : ℝ) else 0)
        else 0) =
        if w = observedWord (fun k => f (x k)) i n then
          (1 : ℝ) else 0 := by
    calc
      (∑ u : Fin n → A,
        if letterMapWord f u = w then
          (if u = observedWord x i n then (1 : ℝ) else 0)
        else 0) =
        if letterMapWord f (observedWord x i n) = w then
          (1 : ℝ) else 0 :=
        fiber_hit_sum (letterMapWord f) (observedWord x i n) w
      _ = if w = observedWord (fun k => f (x k)) i n then
          (1 : ℝ) else 0 := by
        rw [letterMapWord_observedWord]
        by_cases h : w = observedWord (fun k => f (x k)) i n <;>
          simp [h, eq_comm]
  calc
    (∑ u : Fin n → A,
      if letterMapWord f u = w then
        (wordCount x (List.ofFn u) N : ℝ) else 0) =
      ∑ u : Fin n → A,
        if letterMapWord f u = w then
          (∑ i ∈ Finset.range N,
            if u = observedWord x i n then (1 : ℝ) else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [wordCount_sum_hits_real x N n u]
    _ = ∑ u : Fin n → A, ∑ i ∈ Finset.range N,
          if letterMapWord f u = w then
            (if u = observedWord x i n then (1 : ℝ) else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : letterMapWord f u = w <;> simp [hu]
    _ = ∑ i ∈ Finset.range N, ∑ u : Fin n → A,
          if letterMapWord f u = w then
            (if u = observedWord x i n then (1 : ℝ) else 0)
          else 0 := by rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range N,
          if w = observedWord (fun k => f (x k)) i n then
            (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact hpoint i
    _ = (wordCount (fun k => f (x k)) (List.ofFn w) N : ℝ) :=
      (wordCount_sum_hits_real (fun k => f (x k)) N n w).symm

private theorem finitePushforward_empiricalLaw_map
    {A B : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (f : A → B) (N n : ℕ) :
    finitePushforward (letterMapWord (n := n) f)
        (empiricalLaw x N n) =
      empiricalLaw (fun k => f (x k)) N n := by
  classical
  funext w
  unfold finitePushforward
  change
    (∑ u : Fin n → A,
      if letterMapWord f u = w then
        (wordCount x (List.ofFn u) N : ℝ) / (N : ℝ) else 0) =
      (wordCount (fun k => f (x k)) (List.ofFn w) N : ℝ) / (N : ℝ)
  calc
    (∑ u : Fin n → A,
      if letterMapWord f u = w then
        (wordCount x (List.ofFn u) N : ℝ) / (N : ℝ) else 0) =
      (∑ u : Fin n → A,
        if letterMapWord f u = w then
          (wordCount x (List.ofFn u) N : ℝ) else 0) / (N : ℝ) := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : letterMapWord f u = w <;> simp [hu]
    _ = (wordCount (fun k => f (x k)) (List.ofFn w) N : ℝ) / (N : ℝ) := by
      rw [wordCount_map_fiber x f N n w]

private theorem empiricalPairLaw_factor
    {D : Type*} [DecidableEq D]
    (f : Bool × Bool → D) (α β : ℕ → Bool) (N n : ℕ) :
    finitePushforward
        (fun uv : (Fin n → Bool) × (Fin n → Bool) =>
          fun i => f (uv.1 i, uv.2 i))
        (empiricalPairLaw α β N n) =
      empiricalLaw (fun k => f (α k, β k)) N n := by
  classical
  calc
    finitePushforward
        (fun uv : (Fin n → Bool) × (Fin n → Bool) =>
          fun i => f (uv.1 i, uv.2 i))
        (empiricalPairLaw α β N n) =
      finitePushforward (letterMapWord (n := n) f)
        (empiricalLaw (fun k => (α k, β k)) N n) := by
      funext w
      unfold finitePushforward
      exact Fintype.sum_equiv (binaryPairWordEquiv n)
        (fun uv : (Fin n → Bool) × (Fin n → Bool) =>
          if (fun i => f (uv.1 i, uv.2 i)) = w then
            empiricalPairLaw α β N n uv else 0)
        (fun u : Fin n → Bool × Bool =>
          if letterMapWord f u = w then
            empiricalLaw (fun k => (α k, β k)) N n u else 0)
        (by intro uv; rfl)
    _ = empiricalLaw (fun k => f (α k, β k)) N n :=
      finitePushforward_empiricalLaw_map
        (fun k => (α k, β k)) f N n

/-- Nonnegativity of the empirical pair law; Kamae (1973), Lemma 5.1. -/
theorem empiricalPairLaw_nonneg
    (α β : ℕ → Bool) (N n : ℕ)
    (uv : (Fin n → Bool) × (Fin n → Bool)) :
    0 ≤ empiricalPairLaw α β N n uv := by
  exact empiricalLaw_nonneg (fun k => (α k, β k)) N n
    (fun i => (uv.1 i, uv.2 i))

/-- At positive sample size the simultaneous block law has unit mass;
Kamae (1973), Lemma 5.1. -/
theorem empiricalPairLaw_sum_eq_one
    (α β : ℕ → Bool) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    ∑ uv, empiricalPairLaw α β N n uv = 1 := by
  classical
  calc
    (∑ uv, empiricalPairLaw α β N n uv) =
      ∑ u : Fin n → Bool × Bool,
        empiricalLaw (fun k => (α k, β k)) N n u := by
      exact Fintype.sum_equiv (binaryPairWordEquiv n)
        (empiricalPairLaw α β N n)
        (empiricalLaw (fun k => (α k, β k)) N n)
        (by intro uv; rfl)
    _ = 1 :=
      empiricalLaw_sum_eq_one (fun k => (α k, β k)) hN n

private theorem fstMarginal_eq_pushforward
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (p : A × B → ℝ) :
    finiteFstMarginal p =
      finitePushforward (fun z : A × B => z.1) p := by
  classical
  funext a
  unfold finiteFstMarginal finitePushforward
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

private theorem sndMarginal_eq_pushforward
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A × B → ℝ) :
    finiteSndMarginal p =
      finitePushforward (fun z : A × B => z.2) p := by
  classical
  funext b
  unfold finiteSndMarginal finitePushforward
  rw [Fintype.sum_prod_type]
  simp

/-- The first marginal of the simultaneous empirical law is exactly the
empirical law of the first sequence; Kamae (1973), Lemma 5.1. -/
theorem finiteFstMarginal_empiricalPairLaw
    (α β : ℕ → Bool) (N n : ℕ) :
    finiteFstMarginal (empiricalPairLaw α β N n) =
      empiricalLaw α N n := by
  calc
    finiteFstMarginal (empiricalPairLaw α β N n) =
      finitePushforward
        (fun uv : (Fin n → Bool) × (Fin n → Bool) => uv.1)
        (empiricalPairLaw α β N n) :=
      fstMarginal_eq_pushforward (empiricalPairLaw α β N n)
    _ = empiricalLaw α N n :=
      empiricalPairLaw_factor (fun z : Bool × Bool => z.1) α β N n

/-- The second marginal of the simultaneous empirical law is exactly the
empirical law of the second sequence; Kamae (1973), Lemma 5.1. -/
theorem finiteSndMarginal_empiricalPairLaw
    (α β : ℕ → Bool) (N n : ℕ) :
    finiteSndMarginal (empiricalPairLaw α β N n) =
      empiricalLaw β N n := by
  calc
    finiteSndMarginal (empiricalPairLaw α β N n) =
      finitePushforward
        (fun uv : (Fin n → Bool) × (Fin n → Bool) => uv.2)
        (empiricalPairLaw α β N n) :=
      sndMarginal_eq_pushforward (empiricalPairLaw α β N n)
    _ = empiricalLaw β N n :=
      empiricalPairLaw_factor (fun z : Bool × Bool => z.2) α β N n

/-- Conjunction of binary blocks pushes the simultaneous empirical law to
the empirical law of the pointwise product; Kamae (1973), Lemma 5.1. -/
theorem finitePushforward_empiricalPairLaw_andWord
    (α β : ℕ → Bool) (N n : ℕ) :
    finitePushforward (andWord (n := n))
        (empiricalPairLaw α β N n) =
      empiricalLaw (pointwiseAnd α β) N n := by
  exact empiricalPairLaw_factor
    (fun z : Bool × Bool => z.1 && z.2) α β N n

/-- The empirical entropy of a coordinatewise product is at most the sum of
the two empirical entropies. This is the finite factor-and-marginal estimate
in Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem finiteLawEntropy_empirical_pointwiseAnd_le
    (α β : ℕ → Bool) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    finiteLawEntropy
        (empiricalLaw (pointwiseAnd α β) N n) ≤
      finiteLawEntropy (empiricalLaw α N n) +
        finiteLawEntropy (empiricalLaw β N n) := by
  have hp0 : ∀ uv, 0 ≤ empiricalPairLaw α β N n uv :=
    empiricalPairLaw_nonneg α β N n
  have hp1 : ∑ uv, empiricalPairLaw α β N n uv = 1 :=
    empiricalPairLaw_sum_eq_one α β hN n
  have hfactor :=
    finiteLawEntropy_pushforward_le
      (andWord (n := n)) (empiricalPairLaw α β N n) hp0 hp1
  have hsub :=
    finiteLawEntropy_le_add_marginals
      (empiricalPairLaw α β N n) hp0 hp1
  calc
    finiteLawEntropy (empiricalLaw (pointwiseAnd α β) N n) =
      finiteLawEntropy
        (finitePushforward (andWord (n := n))
          (empiricalPairLaw α β N n)) := by
      rw [finitePushforward_empiricalPairLaw_andWord]
    _ ≤ finiteLawEntropy (empiricalPairLaw α β N n) := hfactor
    _ ≤ finiteLawEntropy
          (finiteFstMarginal (empiricalPairLaw α β N n)) +
        finiteLawEntropy
          (finiteSndMarginal (empiricalPairLaw α β N n)) := hsub
    _ = finiteLawEntropy (empiricalLaw α N n) +
          finiteLawEntropy (empiricalLaw β N n) := by
      rw [finiteFstMarginal_empiricalPairLaw,
        finiteSndMarginal_empiricalPairLaw]

end

end Agafonov.Kamae1973
