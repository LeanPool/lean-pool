/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NashWilliams.Combinatorics.Front.NashWilliams
public import LeanPool.NashWilliams.Order.TwoBQO
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nash_williams :
    ∀ {F : Set (List ℕ)} {M : ℕ → ℕ},
      Front.IsFront F M →
        ∀ (S : Set (List ℕ)),
          ∃ X ⊆ Set.range M,
            X.Infinite ∧ (Front.shrinkOn F X ⊆ S ∨ Disjoint (Front.shrinkOn F X) S) :=
  _root_.Front.IsFront.nash_williams

public theorem problem_wellQuasiOrdered.{u_1} :
    ∀ {α : Type u_1} {r : α → α → Prop}, TwoBQO r → WellQuasiOrdered r :=
  _root_.TwoBQO.wellQuasiOrdered
