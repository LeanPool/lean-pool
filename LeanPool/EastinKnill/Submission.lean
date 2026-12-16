/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EastinKnill
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Matrix EastinKnill

public theorem problem_isLogical_iff :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
      [∀ i, DecidableEq (X i)]
      {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (_ : IsCodeProjector P)
      (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ),
    IsLogical P g ↔ P * transversal g * P = transversal g * P :=
  _root_.EastinKnill.isLogical_iff

public theorem problem_finitely_many_logical_gates :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
      [∀ i, DecidableEq (X i)]
      (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) (_ : IsCodeProjector P)
      (_ : DetectsSingleSiteErrors P),
    ∃ S : Set ((i : ι) → Matrix.unitaryGroup (X i) ℂ), S.Finite ∧ (∀ g ∈ S, IsLogical P g) ∧
      ∀ g, IsLogical P g → ∃ g' ∈ S, ∃ z : ℂ, transversal g * P = z • (transversal g' * P) :=
  _root_.EastinKnill.finitely_many_logical_gates

public theorem problem_eastin_knill :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
      [∀ i, DecidableEq (X i)]
      (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) (_ : IsCodeProjector P)
      (_ : DetectsSingleSiteErrors P) (_ : 2 ≤ P.rank),
    ∃ V ∈ Matrix.unitaryGroup ((i : ι) → X i) ℂ, V * P = P * V ∧
      ∃ ε > 0, ∀ g, IsLogical P g → ∀ z : ℂ, ∃ x y,
        ε ≤ ‖(z • (transversal g * P) - V * P) x y‖ :=
  _root_.EastinKnill.eastin_knill

public theorem problem_eastin_knill_transversal :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
      {Y : β → ι → Type*} [∀ b i, Fintype (Y b i)] [∀ b i, DecidableEq (Y b i)]
      (P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ)
      (_ : ∀ b, IsCodeProjector (P b)) (_ : ∀ b, DetectsSingleSiteErrors (P b)),
    (∃ S : Set ((i : ι) → Matrix.unitaryGroup ((b : β) → Y b i) ℂ), S.Finite ∧
        (∀ g ∈ S, IsLogical (blockCode P) g) ∧
        ∀ g, IsLogical (blockCode P) g →
          ∃ g' ∈ S, ∃ z : ℂ, transversal g * blockCode P = z • (transversal g' * blockCode P)) ∧
      (2 ≤ (blockCode P).rank →
        ∃ V ∈ Matrix.unitaryGroup ((i : ι) → (b : β) → Y b i) ℂ,
          V * blockCode P = blockCode P * V ∧
            ∃ ε > 0, ∀ g, IsLogical (blockCode P) g → ∀ z : ℂ, ∃ x y,
              ε ≤ ‖(z • (transversal g * blockCode P) - V * blockCode P) x y‖) :=
  _root_.EastinKnill.eastin_knill_transversal
