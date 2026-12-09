/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ShelahHalesJewett.Ackermann
public import LeanPool.ShelahHalesJewett.HalesJewett
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_mono_of_shelahBound_le.{u_1, u_2, u_3} :
    ∀ {α : Type u_1} {κ : Type u_2} {ι : Type u_3} [Fintype α] [Fintype κ]
      [Fintype ι] [Nonempty α],
      Combinatorics.Line.shelahBound (Fintype.card α) (Fintype.card κ) ≤ Fintype.card ι →
        ∀ (C : (ι → α) → κ), ∃ (l : Combinatorics.Line α ι), Combinatorics.Line.IsMono C l :=
  _root_.Combinatorics.Line.exists_mono_of_shelahBound_le

public theorem problem_shelahBound_lt_ack :
    ∀ (k r : ℕ), Combinatorics.Line.shelahBound k r < ack 5 (2 * k + r) :=
  _root_.Combinatorics.Line.shelahBound_lt_ack

public theorem problem_exists_mono_of_ack_le.{u_1, u_2, u_3} :
    ∀ {α : Type u_1} {κ : Type u_2} {ι : Type u_3} [Fintype α] [Fintype κ]
      [Fintype ι] [Nonempty α],
      ack 5 (2 * Fintype.card α + Fintype.card κ) ≤ Fintype.card ι →
        ∀ (C : (ι → α) → κ), ∃ (l : Combinatorics.Line α ι), Combinatorics.Line.IsMono C l :=
  _root_.Combinatorics.Line.exists_mono_of_ack_le
