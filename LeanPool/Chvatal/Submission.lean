/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Chvatal.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_chvatal.{u_1} :
    ∀ {ι : Type u_1} [DecidableEq ι] [Finite ι] [Nonempty ι]
      {D A : Chvatal.Family ι},
      D.IsHereditary →
        A ⊆ D → A.IsIntersecting → ∃ (i : ι), Finset.card A ≤ Finset.card (D.star i) :=
  _root_.Chvatal.chvatal

public theorem problem_sharp_correlation.{u_1} :
    ∀ {ι : Type u_1} [Fintype ι] [DecidableEq ι] {f g : Finset ι → ℝ},
      Chvatal.IsBoolean f →
        Monotone f →
          Chvatal.IsBoolean g →
            Monotone g →
              Chvatal.spectralWeight f g ≤
                2 * Chvatal.covariance f g * Chvatal.covariance f (Chvatal.dual g) /
                  (Chvatal.covariance f g + Chvatal.covariance f (Chvatal.dual g)) :=
  _root_.Chvatal.sharp_correlation
