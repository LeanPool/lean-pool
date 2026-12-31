/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactCor12
public import LeanPool.BeurlingHelson.FourierGivenCircleLift
public import LeanPool.BeurlingHelson.FourierNativeGlobal
public import LeanPool.BeurlingHelson.FourierNearUnitMain

/-!
# A quantitative Beurling–Helson theorem at every power

The four principal results: the translation-defect bound for the argument of a unimodular
Fourier–Stieltjes transform, its near-unimodular version, the lower bound for the Wiener norm of
every integer power of a nonaffine circle map, and the extension to compact connected abelian
groups.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Real ComplexConjugate

namespace FourierBank.FourierChallenge
open FourierHitCover FourierGlobalDefect FourierDiagonalInduction FourierComplexPolar
open FourierNearUnitMain FourierIntegerPowers FourierCompactHaar FourierCompactActualPowers
local notation "T" => (2 * Real.pi)
local instance instFactLtRealOfNatHMulPi_challenge : Fact (0<T) := ⟨by positivity⟩

/-- Literal signed power of a unit-valued continuous circle map. -/
def circlePower (f : C(AddCircle T, ℂ)) (hu : ∀ x, ‖f x‖ = 1) (n : ℤ) :
    C(AddCircle T, ℂ) := intPower f (nonzero_of_unit f hu) n

/-- Genuine normalized-circle Haar Fourier coefficient. -/
def circleFourierCoeff (f : C(AddCircle T, ℂ)) (k : ℤ) : ℂ := AddCircle.fourierCoeff f k

/-- Genuine normalized-Haar Fourier coefficient at a continuous compact-group character. -/
def nativeHaarCoeff {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : C(G, ℂ)) (γ : FourierNativeCompact.Characters G) : ℂ :=
  haarCoeff FourierNativeCompact.forget FourierNativeCompact.forget_continuous f γ

/-- Complex value of a native continuous additive character. -/
def nativeCharValue {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (k : FourierNativeCompact.Characters G) (x : G) : ℂ := (AddCircle.toCircle (k x) : ℂ)

/-- Theorem 1: a continuous argument of a unimodular Fourier–Stieltjes transform of mass at most
`M` has translation defect at most `exp (C * M ^ 8 * log (2 * M) ^ 2)`. -/
theorem theorem1 (z : ComplexMeasure ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hMass : z.variation Set.univ ≤ ENNReal.ofReal M)
    (p : ℝ → ℝ) (hp : Continuous p)
    (hphase : ∀ x, phaseExp (p x) = complexMaskedFourier z (fun _ => 1) x) :
    BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2 + globalDefect p) ≤ realLineConstant * M ^ 8 * (Real.log (2 * M)) ^ 2 ∧
      extendedDefect p ≤
        ENNReal.ofReal (Real.exp (realLineConstant * M ^ 8 * (Real.log (2 * M)) ^ 2) - 2) := by
  exact FourierBank.FourierNativeGlobal.native_global_m8 z M hM hMass p hp hphase

/-- Corollary 2: the Wiener norm of every integer power of a nonaffine unimodular circle map is at
least an eighth root of a logarithm, up to an iterated logarithm. -/
theorem corollary2
    (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1)
    (p : ℝ → ℝ) (hp : Continuous p) (hlift : ∀ x, phaseExp (p x) = f (x : AddCircle T))
    (hna : ¬∃ a b : ℝ, ∀ x, p x = a * x + b) :
    BddAbove (Set.range (phaseDefect p)) ∧ 0 < globalDefect p ∧
      ∀ n : ℤ, Real.exp (Real.exp 1) ≤ |(n : ℝ)| * globalDefect p →
        ENNReal.ofReal (((4 * realLineConstant)⁻¹) ^ (1 / 8 : ℝ) *
          (Real.log (|(n : ℝ)| * globalDefect p) /
            (Real.log (Real.log (3 + |(n : ℝ)| * globalDefect p))) ^ 2) ^ (1 / 8 : ℝ)) ≤
        ∑' k, ENNReal.ofReal ‖circleFourierCoeff (circlePower f hunit n) k‖ := by
  exact FourierBank.FourierGivenCircleLift.given_circle_lift_every_power_printed_rate f hunit p hp
      hlift hna

/-- Theorem 11: the defect bound of Theorem 1 holds when the modulus of the transform is within
`tolerance M` of one. -/
theorem theorem11 (z : ComplexMeasure ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hMass : z.variation Set.univ ≤ ENNReal.ofReal M)
    (hne : ∀ x, |‖complexMaskedFourier z (fun _ => 1) x‖ - 1| ≤ tolerance M)
    (p : ℝ → ℝ) (hp : Continuous p)
    (hphase : ∀ x, phaseExp (p x) = complexMaskedFourier z (fun _ => 1) x /
      (‖complexMaskedFourier z (fun _ => 1) x‖ : ℂ)) :
    BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2 + globalDefect p) ≤ realLineConstant * M ^ 8 * (Real.log (2 * M)) ^ 2 := by
  exact FourierBank.FourierNearUnitMain.native_nearunit_global_m8 z M hM hMass hne p hp hphase

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [PreconnectedSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Corollary 12: on a compact connected abelian group, let `M ≥ 1` bound the sum of the
absolute Haar Fourier coefficients of a function whose coefficients are absolutely summable.
Suppose the modulus differs from one everywhere by at most `tolerance M`. After normalization
the function factors as a character times the exponential of i times a bounded continuous real
phase. Among continuous phase factorizations the character is unique, and the phase is unique up
to a constant integer multiple of `2π`. For a unimodular function that is not a multiple of a
character, the Wiener norm of its signed power `n` obeys the bound of Corollary 2 when `|n|d` is
at least `exp (exp 1)`, with `d` given by the attained oscillation of the compact-group phase. -/
theorem corollary12 :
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
          ∑' γ, ENNReal.ofReal ‖nativeHaarCoeff (compactIntPower f hu n) γ‖) := by
  exact ⟨FourierBank.FourierCompactCor12.native_compact_haar_nearunit,
    FourierBank.FourierCompactCor12.native_compact_cor12_every_power⟩

end FourierBank.FourierChallenge
