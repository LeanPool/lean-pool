/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open EN
open scoped BigOperators

public theorem problem_erdosNesetrilLarge :
    ∃ Δ₀ : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      let Δ := G.maxDegree
      Δ₀ ≤ Δ → ∃ c : Edge G → Fin (Δ ^ 2 + (Δ / 2) ^ 2), IsStrongEdgeColouring G c :=
  _root_.EN.erdosNesetrilLarge

public theorem problem_fractionalStrongColouring :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      1 ≤ G.maxDegree →
        Paper.HasFractionalStrongColouring G ((5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2) :=
  _root_.EN.fractionalStrongColouring

public theorem problem_strongCliqueBound :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (_ : 1 ≤ G.maxDegree) (C : Finset (Edge G)),
        (∀ e ∈ C, ∀ f ∈ C, e ≠ f → Conflict G e f) →
          (C.card : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 :=
  _root_.EN.strongCliqueBound

public theorem problem_mainInequality :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (D : ℕ), 1 ≤ D → H.maxDegree ≤ D → ∀ w : Edge H → ℝ,
        (∀ e, 0 ≤ w e) → w ≠ 0 →
        (∑ e, w e * loss H D w e) ≤
          ((5 / 2 : ℝ) - (c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, tK K H w D) *
            (D : ℝ) ^ 2 * W₂ H w :=
  _root_.EN.mainInequality
