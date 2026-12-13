/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Rational
public import LeanPool.ExtendedRiemannHypothesis.Comparison.CriticalLine
public import LeanPool.ExtendedRiemannHypothesis.Primes.Theorem
public import LeanPool.ExtendedRiemannHypothesis.Primes.Digit.Exists
public import LeanPool.ExtendedRiemannHypothesis.Activation.Theorem
public import LeanPool.ExtendedRiemannHypothesis.Comparison.UnboundedGain
public import LeanPool.ExtendedRiemannHypothesis.LFunction.CriticalStrip

/-! # Dedekind zeta functions and Hecke and Artin L-functions -/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain

open scoped Classical in
/-- Every number field has an entire pole-removed Dedekind zeta function,
nonzero at one, with all strip zeros on the critical line. -/
theorem dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

open scoped Classical in
/-- The rational case implies the Riemann hypothesis in Mathlib's formulation. -/
theorem riemannHypothesis : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine

open scoped Classical in
/-- For every finite-order Hecke character, omitting any finite set of Euler
factors gives a continuation analytic in the strip with all strip zeros on
the critical line. -/
theorem exists_heckeLFunction :
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L :=
  heckeCriticalStrip_of_criticalLine dedekindZeta_criticalLine

open scoped Classical in
/-- For every finite-dimensional Artin representation, omitting any finite set of
Euler factors gives a continuation with all strip zeros and poles on the critical line. -/
theorem exists_artinLFunction :
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      RegularOffCriticalLine L :=
  artinCriticalStrip_of_criticalLine dedekindZeta_criticalLine

end OAI.NumberTheory.ExtendedRiemannHypothesis
