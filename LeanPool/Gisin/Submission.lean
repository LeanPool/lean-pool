/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Gisin.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_gisin.{u_1, u_2} :
    ∀ {m : Type u_1} {n : Type u_2} [Fintype m] [Fintype n]
      [DecidableEq m] [DecidableEq n] (ψ : m × n → ℂ),
      ∑ x : m × n, ‖ψ x‖ ^ 2 = 1 →
        (¬Gisin.IsProduct ψ ↔
          ∃ (A₀ : Matrix m m ℂ) (A₁ : Matrix m m ℂ) (B₀ : Matrix n n ℂ) (B₁ : Matrix n n ℂ),
            Gisin.IsObservable A₀ ∧
              Gisin.IsObservable A₁ ∧
                Gisin.IsObservable B₀ ∧ Gisin.IsObservable B₁ ∧ 2 < Gisin.chsh ψ A₀ A₁ B₀ B₁) :=
  _root_.Gisin.gisin
