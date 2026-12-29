/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo, Lean Pool contributors
-/

-- Adapted by Lean Pool for the challenge and submission interface.

module

public import LeanPool.BeurlingHelson
meta import LeanPoolLinters.Challenge

/-! # Challenges for the quantitative Beurling–Helson theorem

The statements are the four targets of the upstream comparator. The Fourier–Stieltjes transform of
the complex measure `z` is `complexMaskedFourier z (fun _ => 1)`, `globalDefect p` is the largest
difference between two increments of `p` over the same step, and `realLineConstant` and `tolerance`
are explicit.
-/

challenge_pair

open MeasureTheory Set
open scoped ENNReal Real ComplexConjugate
open FourierBank FourierHitCover FourierGlobalDefect FourierDiagonalInduction FourierComplexPolar
open FourierNearUnitMain FourierIntegerPowers FourierCompactHaar FourierCompactActualPowers
open FourierChallenge

public theorem problem_defect_bound :
    ∀ (z : ComplexMeasure ℝ) (M : ℝ), 1 ≤ M → z.variation Set.univ ≤ ENNReal.ofReal M →
      ∀ p : ℝ → ℝ, Continuous p →
      (∀ x, phaseExp (p x) = complexMaskedFourier z (fun _ => 1) x) →
      BddAbove (Set.range (phaseDefect p)) ∧
        Real.log (2 + globalDefect p) ≤ realLineConstant * M ^ 8 * (Real.log (2 * M)) ^ 2 ∧
        extendedDefect p ≤
          ENNReal.ofReal (Real.exp (realLineConstant * M ^ 8 * (Real.log (2 * M)) ^ 2) - 2) :=
  FourierChallenge.theorem1

public theorem problem_circle_powers :
    ∀ (f : C(AddCircle (2 * Real.pi), ℂ)) (hunit : ∀ x, ‖f x‖ = 1) (p : ℝ → ℝ), Continuous p →
      (∀ x, phaseExp (p x) = f (x : AddCircle (2 * Real.pi))) →
      (¬∃ a b : ℝ, ∀ x, p x = a * x + b) →
      BddAbove (Set.range (phaseDefect p)) ∧ 0 < globalDefect p ∧
        ∀ n : ℤ, Real.exp (Real.exp 1) ≤ |(n : ℝ)| * globalDefect p →
          ENNReal.ofReal (((4 * realLineConstant)⁻¹) ^ (1 / 8 : ℝ) *
            (Real.log (|(n : ℝ)| * globalDefect p) /
              (Real.log (Real.log (3 + |(n : ℝ)| * globalDefect p))) ^ 2) ^ (1 / 8 : ℝ)) ≤
          ∑' k, ENNReal.ofReal ‖circleFourierCoeff (circlePower f hunit n) k‖ :=
  FourierChallenge.corollary2

public theorem problem_near_unit_defect_bound :
    ∀ (z : ComplexMeasure ℝ) (M : ℝ), 1 ≤ M → z.variation Set.univ ≤ ENNReal.ofReal M →
      (∀ x, |‖complexMaskedFourier z (fun _ => 1) x‖ - 1| ≤ tolerance M) →
      ∀ p : ℝ → ℝ, Continuous p →
      (∀ x, phaseExp (p x) = complexMaskedFourier z (fun _ => 1) x /
        (‖complexMaskedFourier z (fun _ => 1) x‖ : ℂ)) →
      BddAbove (Set.range (phaseDefect p)) ∧
        Real.log (2 + globalDefect p) ≤ realLineConstant * M ^ 8 * (Real.log (2 * M)) ^ 2 :=
  FourierChallenge.theorem11

public theorem problem_compact_groups :
    ∀ {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [CompactSpace G] [PreconnectedSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G],
    (∀ (f : C(G, ℂ))
      (_hs : Summable (fun γ => ‖nativeHaarCoeff f γ‖))
      (M : ℝ) (_hM : 1 ≤ M)
      (_hMass : (∑' γ, ‖nativeHaarCoeff f γ‖) ≤ M)
      (_hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M),
      ∃ (P : C(G, ℝ)) (k : FourierNativeCompact.Characters G),
        (∀ x, f x / (‖f x‖ : ℂ) = phaseExp (P x) * nativeCharValue k x) ∧
        (∀ x y, Real.log (2 + |P x - P y|) ≤
          realLineConstant * M ^ 8 * (Real.log (2 * M)) ^ 2) ∧
        ∀ (Q : C(G, ℝ)) (l : FourierNativeCompact.Characters G),
          (∀ x, f x / (‖f x‖ : ℂ) = phaseExp (Q x) * nativeCharValue l x) →
          k = l ∧ ∃ m : ℤ, ∀ x, P x - Q x = (m : ℝ) * (2 * Real.pi)) ∧
    (∀ (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
      (_hna : ¬∃ (a : ℂ) (k : FourierNativeCompact.Characters G), ‖a‖ = 1 ∧
        ∀ x, f x = a * nativeCharValue k x),
      ∃ (P : C(G, ℝ)) (k : FourierNativeCompact.Characters G) (d : ℝ),
        (∀ x, f x = phaseExp (P x) * nativeCharValue k x) ∧
        0 < d ∧ (∀ x y, |P x - P y| ≤ d) ∧ (∃ x y, |P x - P y| = d) ∧
        (∀ (Q : C(G, ℝ)) (l : FourierNativeCompact.Characters G),
          (∀ x, f x = phaseExp (Q x) * nativeCharValue l x) →
          k = l ∧ ∃ m : ℤ, ∀ x, P x - Q x = (m : ℝ) * (2 * Real.pi)) ∧
        ∀ n : ℤ, Real.exp (Real.exp 1) ≤ |(n : ℝ)| * d →
          ENNReal.ofReal (((4 * realLineConstant)⁻¹) ^ (1 / 8 : ℝ) *
            (Real.log (|(n : ℝ)| * d) /
              (Real.log (Real.log (3 + |(n : ℝ)| * d))) ^ 2) ^ (1 / 8 : ℝ)) ≤
          ∑' γ, ENNReal.ofReal ‖nativeHaarCoeff (compactIntPower f hu n) γ‖) :=
  FourierChallenge.corollary12
