/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RankTwoMiddleShape
public import LeanPool.BurnsideX.Proof.Rank.Definitions

/-! # The actual output cuts of one designated periodic turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Proof data for one actual normalized turn, before attaching its cuts
to the two original product inputs. The candidate words are parameters;
all fields are propositions about the SAME designated occurrence and output. -/
structure RankMarkedTurnLocalShapeHypotheses (m n s : ℕ)
    (C' P' Q' S' : FreeGroup (Fin m))
    (L u R : List (Fin m × Bool)) (a : FreeGroup (Fin m)) : Prop where
  target : C' = rankCanonicalForm n (s - 1)
    (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)
  prefix_cut : P'.toWord <+: L
  /-- The absorbed alternatives may retain a short part of the old mark.
  The actual cut belongs to uR, as in the paper's Types 3 and 4. -/
  suffix_cut : S'.toWord <:+ u ++ R
  suffix_length : S'.toWord.length < R.length + 30 * a.toWord.length
  word : C'.toWord = P'.toWord ++ Q'.toWord ++ S'.toWord
  /-- At rank two keep the actual output correction shapes, including the
  short-complement and empty-middle alternatives. This is not inferred from
  current-rank freeness of arbitrary correcting words. -/
  rank_two_middle : s = 2 → ∃ D z E,
    RankTwoMiddleShapeHypotheses m n Q' D z E
  middle : ∃ D E : FreeGroup (Fin m), ∃ z : List (Fin m × Bool),
    Q'.toWord = D.toWord ++ z ++ E.toWord ∧
    (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
    (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
    (z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n s ∧ z <+: (List.replicate K b.toWord).flatten)
  geometry :
    (u = (List.replicate n a.toWord).flatten ++ ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
      P'.toWord = L ∧ S'.toWord = R ∧ Q'.toWord = ((a ^ n)⁻¹ * FreeGroup.mk u).toWord) ∨
    (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length ∧
      ∃ D E : FreeGroup (Fin m), Q'.toWord = D.toWord ++ E.toWord ∧
        IsPowerFreeModulo n (s - 1) 15 D ∧ IsPowerFreeModulo n (s - 1) 15 E ∧
          ((∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
            ¬(List.replicate 15 b.toWord).flatten <:+: Q'.toWord) ∨
          (∃ d : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 d ∧
            L = P'.toWord ++ d.toWord) ∨
          (∃ e : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 e ∧
            R = e.toWord ++ S'.toWord))) ∨
    (∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
      IsCanonicalTriangle n (s - 1) d₁ d₂ d₃ ∧
      IsCanonicalTriangle n (s - 1) e₁ e₂ e₃ ∧ middle ≠ [] ∧
      L = P'.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ S'.toWord ∧
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
      Q'.toWord = d₃.toWord ++ middle ++ e₃.toWord)

end BurnsideX.Proof
