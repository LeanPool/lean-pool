/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Measured
public import LeanPool.BurnsideX.Proof.Semicanonical.RankTwoMiddleShape

/-! # Selected semicanonical product preparation below successor geometry

These are proof interfaces for the actual finite seam history. They assume
no current-rank canonical representative, gluing law or group realization.
The input band kappa is explicit; the terminal band is kappa+46.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- One actual step of the selected product preparation. All displayed
frontiers are mathematical parameters. One designated target is chosen
before its literal-contraction, short-middle, or two-triangle geometry. -/
structure RankProductPreparationStepHypotheses (m n s : ℕ) (threshold : ℚ)
    (H C P Q R P' Q' R' : FreeGroup (Fin m)) : Prop where
  canonical : H ∈ canonicalWords n (s - 1)
  source : H.toWord = P.toWord ++ Q.toWord ++ R.toWord
  output : C.toWord = P'.toWord ++ Q'.toWord ++ R'.toWord
  retained_prefix : P'.toWord <+: P.toWord
  suffix : R'.toWord <:+ R.toWord
  prefix_strict : P'.toWord.length < P.toWord.length
  suffix_strict : R'.toWord.length < R.toWord.length
  /-- Retain the actual low-rank correction geometry at the exceptional
  base. Its construction is part of the local turn-shape Higher obligation. -/
  rank_two_middle : s = 2 → ∃ D z E,
    RankTwoMiddleShapeHypotheses m n Q' D z E
  witness : ∃ L₀ u R₀ x y : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
    IsMaximalRankOccurrence n s H L₀ u R₀ ∧ a ^ n ∈ relators n s ∧
    u <+: (List.replicate K a.toWord).flatten ∧
    threshold * a.toWord.length < (u.length : ℚ) ∧
    C = rankCanonicalForm n (s - 1)
      (FreeGroup.mk L₀ * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R₀) ∧
    P.toWord = L₀ ++ x ∧ R.toWord = y ++ R₀ ∧ u = x ++ Q.toWord ++ y ∧
    x ≠ [] ∧ y ≠ [] ∧
    ((u = (List.replicate n a.toWord).flatten ++
          ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
        P'.toWord = L₀ ∧ R'.toWord = R₀ ∧
        Q'.toWord = ((a ^ n)⁻¹ * FreeGroup.mk u).toWord) ∨
      (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length ∧
        ∃ D E : FreeGroup (Fin m),
          Q'.toWord = D.toWord ++ E.toWord ∧
          IsPowerFreeModulo n (s - 1) 15 D ∧ IsPowerFreeModulo n (s - 1) 15 E ∧
            ((∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
              ¬(List.replicate 15 b.toWord).flatten <:+: Q'.toWord) ∨
            (∃ d : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 d ∧
              L₀ = P'.toWord ++ d.toWord) ∨
            (∃ e : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 e ∧
              R₀ = e.toWord ++ R'.toWord))) ∨
      (∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
        IsCanonicalTriangle n (s - 1) d₁ d₂ d₃ ∧
        IsCanonicalTriangle n (s - 1) e₁ e₂ e₃ ∧ middle ≠ [] ∧
        L₀ = P'.toWord ++ d₁.toWord ∧ R₀ = e₂.toWord ++ R'.toWord ∧
        ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
        Q'.toWord = d₃.toWord ++ middle ++ e₃.toWord))

/-- Actual semicanonical preparation of a product. Every mathematical datum
is a parameter; the fields record literal cuts, a refinement trace, and the
rank-free/fractional shape of the middle. They choose no representation. -/
structure RankPreparedProductHypotheses (m n s : ℕ) (κ : ℚ)
    (A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)) : Prop where
  old_triangle : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
    TriangleRealizes n (s - 1) A B p₀ q₀ X e₁ e₂ e₃
  canonical : C ∈ canonicalWords n (s - 1)
  bounded : ¬HasLargeRankPower n s (κ + 46) C
  coset : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) C =
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) (A * B)
  word : C.toWord = L.toWord ++ Q.toWord ++ R.toWord
  left : A.toWord = L.toWord ++ U.toWord ++ X.toWord
  right : B.toWord = X⁻¹.toWord ++ V.toWord ++ R.toWord
  reduced : FreeGroup.IsReduced (L.toWord ++ U.toWord ++ V.toWord ++ R.toWord)
  retained_prefix : L.toWord <+: p₀.toWord
  suffix : R.toWord <:+ q₀.toWord
  middle : ∃ D E : FreeGroup (Fin m), ∃ z : List (Fin m × Bool),
    Q.toWord = D.toWord ++ z ++ E.toWord ∧
    (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
    (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
    (z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n s ∧ z <+: (List.replicate K b.toWord).flatten)
  trace : Relation.ReflTransGen (IsRankTurnAtLeast n s (κ + 46))
    (rankCanonicalForm n (s - 1) (A * B)) C
  aligned : L = p₀ → R = q₀ → C = rankCanonicalForm n (s - 1) (A * B)
  selected_run : ∃ N : ℕ, ∃ H P M S : ℕ → FreeGroup (Fin m),
    H 0 = rankCanonicalForm n (s - 1) (A * B) ∧ P 0 = p₀ ∧ S 0 = q₀ ∧
    H N = C ∧ P N = L ∧ M N = Q ∧ S N = R ∧
    (∀ k, k ≤ N →
      H k ∈ canonicalWords n (s - 1) ∧
      (H k).toWord = (P k).toWord ++ (M k).toWord ++ (S k).toWord ∧
      (P k).toWord <+: p₀.toWord ∧ (S k).toWord <:+ q₀.toWord ∧
      ∃ D E : FreeGroup (Fin m), ∃ z : List (Fin m × Bool),
        (M k).toWord = D.toWord ++ z ++ E.toWord ∧
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
          ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
          ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
        (z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
          b ^ n ∈ relators n s ∧ z <+: (List.replicate K b.toWord).flatten)) ∧
    (∀ k, k < N → ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: (M k).toWord) ∧
    (∀ k, k < N → RankProductPreparationStepHypotheses m n s
      (if k + 1 < N then (n : ℚ) - 46 else κ + 46)
      (H k) (H (k + 1)) (P k) (M k) (S k) (P (k + 1)) (M (k + 1)) (S (k + 1)))

end BurnsideX.Proof
