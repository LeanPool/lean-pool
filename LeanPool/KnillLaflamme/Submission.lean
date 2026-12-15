/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KnillLaflamme.Basic
public import LeanPool.KnillLaflamme.QuantumInfo.KnillLaflamme
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_knill_laflamme.{u_1, u_2} :
    ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {ι : Type u_2} [Finite ι]
      {P : Matrix n n ℂ} {E : ι → Matrix n n ℂ},
      QuantumInfo.IsCodeProjector P →
        P ≠ 0 →
          ((∃ (c : Matrix ι ι ℂ), QuantumInfo.KnillLaflamme P E c) ↔
            ∃ (m : ℕ) (R : QuantumInfo.Channel n n (Fin m)) (lam : ι → ℂ),
              ∀ (i : ι) (ρ : Matrix n n ℂ),
                ρ = P * ρ * P → R.apply (E i * ρ * (E i).conjTranspose) = lam i • ρ) :=
  _root_.QuantumInfo.knill_laflamme

public theorem problem_knill_laflamme_sum.{u_1, u_2} :
    ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {ι : Type u_2}
      [Fintype ι] {P : Matrix n n ℂ} {E : ι → Matrix n n ℂ},
      QuantumInfo.IsCodeProjector P →
        P ≠ 0 →
          ((∃ (c : Matrix ι ι ℂ), QuantumInfo.KnillLaflamme P E c) ↔
            ∃ (m : ℕ) (R : QuantumInfo.Channel n n (Fin m)) (lam : ℂ),
              ∀ (ρ : Matrix n n ℂ),
                ρ = P * ρ * P → R.apply (∑ i : ι, E i * ρ * (E i).conjTranspose) = lam • ρ) :=
  _root_.QuantumInfo.knill_laflamme_sum

public theorem problem_exists_recovery_channel_of_knillLaflamme.{u_1, u_2} :
    ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {ι : Type u_2}
      [Fintype ι] {P : Matrix n n ℂ} {c : Matrix ι ι ℂ},
      QuantumInfo.IsCodeProjector P →
        P ≠ 0 →
          ∀ (𝓔 : QuantumInfo.Channel n n ι),
            QuantumInfo.KnillLaflamme P 𝓔.kraus c →
              ∃ (R : QuantumInfo.Channel.{u_1, u_1, u_2} n n (Option ι)),
                ∀ (ρ : Matrix n n ℂ), ρ = P * ρ * P → R.apply (𝓔.apply ρ) = ρ :=
  _root_.QuantumInfo.exists_recovery_channel_of_knillLaflamme
