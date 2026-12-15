/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DeciSigma1.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_booleanSentence_regular_iff :
    ∀ {n : ℕ} (c : Fin n → Bool) (φ : DeciSigma1.Full.Logic.BooleanSentence n),
      DeciSigma1.Full.Logic.BooleanSentence.HoldsIn DeciSigma1.Full.Models.RegularTop c φ ↔
        DeciSigma1.Full.Logic.BooleanSentence.HoldsIn (fun _x ↦ True) c φ :=
  _root_.DeciSigma1.booleanSentence_regular_iff

public theorem problem_exists_small_hole :
    ∀ {α S : Type} [Fintype α] [DecidableEq α] [Fintype S]
      [DecidableEq S] {k : ℕ} (M : DeciSigma1.Readers.StructuralReader α S k),
      (∃ W, M.IsHole W) →
        ∃ W,
          M.IsHole W ∧
            DeciSigma1.Readers.totalLength W ≤
              DeciSigma1.smallHoleBound (Fintype.card α) k (Fintype.card S) :=
  _root_.DeciSigma1.exists_small_hole

public theorem problem_smallHoleBound_le :
    ∀ (σ k N : ℕ),
      DeciSigma1.smallHoleBound σ k N ≤ (fun x ↦ 2 ^ x)^[4] ((k + N + 20) ^ (2 * k + 6)) :=
  _root_.DeciSigma1.smallHoleBound_le
