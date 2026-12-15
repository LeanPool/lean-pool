/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MarshallHall.MarshallHall
public import LeanPool.MarshallHall.MarshallHall.Hall
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_marshallHall.{u} :
    ∀ {α : Type u} (H : Subgroup (FreeGroup α)) [_fg : Group.FG.{u} ↥H],
      Nonempty.{u + 2} (MarshallHall.MarshallHallWitness H) :=
  _root_.MarshallHall.marshallHall

public theorem problem_rank_freeProduct_eq_add.{u} :
    ∀ {G H : Type u} [Group G] [Group H] [Group.FG G]
      [Group.FG H],
      Group.rank.{u} (Monoid.Coprod G H) = Group.rank G + Group.rank H :=
  _root_.MarshallHall.rank_freeProduct_eq_add
