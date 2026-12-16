/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ExtendedRiemannHypothesis.FormalConjectures
meta import LeanPoolLinters.Challenge

/-! # Challenges for the extended Riemann hypothesis -/

challenge_pair

open NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis

public theorem problem_dedekindZeta_criticalLine :
    ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine

public theorem problem_extended_riemann_hypothesis :
    ∀ (K : Type*) [Field K] [NumberField K], OAI.NumberTheory.ERH.ExtendedRiemannHypothesis K :=
  OAI.NumberTheory.ERH.extended_riemann_hypothesis

public theorem problem_exists_heckeLFunction :
    ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
      ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction

public theorem problem_exists_artinLFunction :
    ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
      [Algebra K F] [IsGalois K F] (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V),
      ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧ RegularOffCriticalLine L :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
