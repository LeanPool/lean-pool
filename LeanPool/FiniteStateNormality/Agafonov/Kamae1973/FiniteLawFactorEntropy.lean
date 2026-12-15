/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawPushforward
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Entropy under finite deterministic factors

For nonnegative finite masses, the Shannon summand `Real.negMulLog` is
subadditive. Summing that estimate over the fibers of a deterministic map
shows that finite Shannon entropy cannot increase under pushforward. This is
the finite factor step in Kamae (1973), Lemma 5.1.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- The Shannon summand is subadditive on nonnegative masses; this is the
scalar fiber estimate used in Kamae (1973), Lemma 5.1. -/
private theorem negMulLog_add_le_of_nonneg
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤
      Real.negMulLog x + Real.negMulLog y := by
  let s : ℝ := x + y
  by_cases hs : s = 0
  · have hsxy : x + y = 0 := by
      simpa [s] using hs
    have hxzero : x = 0 := by
      linarith
    have hyzero : y = 0 := by
      linarith
    simp [hxzero, hyzero]
  · have hsnonneg : 0 ≤ s := by
      simpa [s] using add_nonneg hx hy
    have hspos : 0 < s :=
      lt_of_le_of_ne hsnonneg (Ne.symm hs)
    let u : ℝ := x / s
    let v : ℝ := y / s
    have hu0 : 0 ≤ u := by
      dsimp [u]
      exact div_nonneg hx hsnonneg
    have hv0 : 0 ≤ v := by
      dsimp [v]
      exact div_nonneg hy hsnonneg
    have hu1 : u ≤ 1 := by
      dsimp [u]
      exact (div_le_one hspos).2 (by
        dsimp [s]
        linarith)
    have hv1 : v ≤ 1 := by
      dsimp [v]
      exact (div_le_one hspos).2 (by
        dsimp [s]
        linarith)
    have huv : u + v = 1 := by
      dsimp [u, v]
      calc
        x / s + y / s = (x + y) / s := by ring
        _ = s / s := by rfl
        _ = 1 := div_self hs
    have hxrepr : x = s * u := by
      dsimp [u]
      field_simp [hs]
    have hyrepr : y = s * v := by
      dsimp [v]
      field_simp [hs]
    have hxentropy :
        Real.negMulLog x =
          u * Real.negMulLog s + s * Real.negMulLog u := by
      rw [hxrepr, Real.negMulLog_mul]
    have hyentropy :
        Real.negMulLog y =
          v * Real.negMulLog s + s * Real.negMulLog v := by
      rw [hyrepr, Real.negMulLog_mul]
    have hunonneg : 0 ≤ Real.negMulLog u :=
      Real.negMulLog_nonneg hu0 hu1
    have hvnonneg : 0 ≤ Real.negMulLog v :=
      Real.negMulLog_nonneg hv0 hv1
    have hrest :
        0 ≤ s * (Real.negMulLog u + Real.negMulLog v) :=
      mul_nonneg hsnonneg (add_nonneg hunonneg hvnonneg)
    change Real.negMulLog s ≤
      Real.negMulLog x + Real.negMulLog y
    calc
      Real.negMulLog s ≤
          Real.negMulLog s +
            s * (Real.negMulLog u + Real.negMulLog v) :=
        le_add_of_nonneg_right hrest
      _ = (u + v) * Real.negMulLog s +
          s * (Real.negMulLog u + Real.negMulLog v) := by
        rw [huv, one_mul]
      _ = (u * Real.negMulLog s + s * Real.negMulLog u) +
          (v * Real.negMulLog s + s * Real.negMulLog v) := by
        ring
      _ = Real.negMulLog x + Real.negMulLog y := by
        rw [hxentropy, hyentropy]

/-- The Shannon summand of a finite sum of nonnegative masses is at most the
sum of the individual Shannon summands; Kamae (1973), Lemma 5.1. -/
private theorem negMulLog_sum_le_sum_negMulLog
    {I : Type*} (s : Finset I) (g : I → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    Real.negMulLog (Finset.sum s g) ≤
      Finset.sum s (fun i => Real.negMulLog (g i)) := by
  classical
  revert hg
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hg
    simp only [Finset.sum_insert, ha, not_false_eq_true]
    refine
      (negMulLog_add_le_of_nonneg
        (g a) (Finset.sum s g) ?_ ?_).trans ?_
    · exact hg a (Finset.mem_insert_self a s)
    · exact Finset.sum_nonneg fun i hi =>
        hg i (Finset.mem_insert_of_mem hi)
    · exact add_le_add_right
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)) _

/-- The entropy contribution of one pushforward atom is bounded by the
contributions of all source atoms in its fiber; Kamae (1973), Lemma 5.1. -/
private theorem negMulLog_finitePushforward_le
    {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (b : B) :
    Real.negMulLog (finitePushforward f p b) ≤
      ∑ a : A, if f a = b then Real.negMulLog (p a) else 0 := by
  classical
  unfold finitePushforward
  calc
    Real.negMulLog (∑ a : A, if f a = b then p a else 0) ≤
        ∑ a : A, Real.negMulLog (if f a = b then p a else 0) := by
      apply negMulLog_sum_le_sum_negMulLog
      intro a _
      by_cases hab : f a = b
      · simpa [hab] using hp a
      · simp [hab]
    _ = ∑ a : A,
        if f a = b then Real.negMulLog (p a) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hab : f a = b <;> simp [hab]

/-- Deterministic pushforward does not increase entropy for any nonnegative
finite mass array; this is the stronger fiberwise form behind Kamae (1973),
Lemma 5.1. -/
private theorem finiteLawEntropy_pushforward_le_of_nonneg
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) :
    finiteLawEntropy (finitePushforward f p) ≤ finiteLawEntropy p := by
  classical
  unfold finiteLawEntropy
  calc
    (∑ b : B, Real.negMulLog (finitePushforward f p b)) ≤
        ∑ b : B, ∑ a : A,
          if f a = b then Real.negMulLog (p a) else 0 := by
      apply Finset.sum_le_sum
      intro b _
      exact negMulLog_finitePushforward_le f p hp b
    _ = ∑ a : A, ∑ b : B,
        if f a = b then Real.negMulLog (p a) else 0 :=
      Finset.sum_comm
    _ = ∑ a : A, Real.negMulLog (p a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp

/-- Entropy cannot increase under a deterministic map of a finite probability
law; this is the finite factor step in Kamae (1973), Lemma 5.1. -/
theorem finiteLawEntropy_pushforward_le
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    finiteLawEntropy (finitePushforward f p) ≤ finiteLawEntropy p := by
  have hcore := finiteLawEntropy_pushforward_le_of_nonneg f p hp0
  have hzero : (∑ a, p a) - 1 = 0 := sub_eq_zero.mpr hp1
  calc
    finiteLawEntropy (finitePushforward f p) ≤
        finiteLawEntropy p + ((∑ a, p a) - 1) := by
      simpa [hzero] using hcore
    _ = finiteLawEntropy p := by
      rw [hzero, add_zero]


end

end Agafonov.Kamae1973
