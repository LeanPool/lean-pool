/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# C183 Pass B2, Theorem 2

The finite Ising model lives on the side-L periodic square. Its field is the
signed horizontal difference of independent binary marks. Thermal spin
configurations with zero magnetization contribute to neither strict partition
sum. The disorder law is the product of the physical site laws, with the
common bias allowed to vary with inverse temperature.

The two limits concern the actual finite strict Gibbs log odds. At a positive
critical activation scale the odds converge to a centered Gaussian. In the
rare-mark regime, the odds divided by the signed domino activation coefficient
converge to the difference of two independent Poisson variables of rate 2τ.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory

namespace C183Theorem2Model

namespace C183X

open scoped Classical NNReal in
/-- Map false to minus one and true to plus one. -/
def spin (x : Bool) : ℝ := if x then 1 else -1

end C183X

namespace C183Gradient

open scoped Classical NNReal in
/-- Physical sites of the side-L torus. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

end C183Gradient

namespace C183Dipole
variable {L : ℕ}

open scoped Classical NNReal in
open C183X in
/-- Binary arrays on the actual periodic square. -/
abbrev Mark (L : ℕ) := ZMod L→ZMod L→Bool

open scoped Classical NNReal in
open C183X in
/-- Signed horizontal left difference times the fixed field strength. -/
def physicalField (t : ℝ) (a : Mark L) (x y : ZMod L) :=
  t*(spin (a x y)-spin (a (x-1) y))

end C183Dipole

namespace C183Dipole
variable {L : ℕ} [NeZero L]

open scoped Classical NNReal in
open C183X in
/-- Total thermal magnetization. -/
def magnet (a : Mark L) := ∑ x, ∑ y,spin (a x y)

open scoped Classical NNReal in
open C183X in
/-- Forward horizontal and vertical bonds, each counted once. -/
def exchange (a : Mark L) :=
  ∑ x,∑ y,(spin (a x y)*spin (a (x+1) y)+spin (a x y)*spin (a x (y+1)))

open scoped Classical NNReal in
open C183X in
/-- Physical horizontal field coupled sitewise to the thermal spins. -/
def interaction (t : ℝ) (a σ : Mark L) :=
  ∑ x,∑ y,physicalField t a x y*spin (σ x y)

open scoped Classical NNReal in
open C183X in
/-- Finite Ising Boltzmann exponent. -/
def nativeExponent (β J t : ℝ) (a σ : Mark L) :=
  β*J*exchange σ+β*interaction t a σ

open scoped Classical NNReal in
open C183X in
/-- Weight of the selected strict sign, without zero-magnetization ties. -/
def strictPartition (β J t : ℝ) (a : Mark L) (side : Bool) :=
  ∑ σ : Mark L, if 0<spin side*magnet σ then Real.exp (nativeExponent β J t a σ) else 0

open scoped Classical NNReal in
open C183X in
/-- Log of the ratio of the positive and negative strict partition sums. -/
def actualOdds (β J t : ℝ) (a : Mark L) :=
  Real.log (strictPartition β J t a true/strictPartition β J t a false)

end C183Dipole

namespace C183Dipole

open scoped Classical NNReal in
/-- Exact thermal coefficient in the scaled current center. -/
def quantum (β J t : ℝ) : ℝ :=
  2*Real.exp (-12*β*J)*(Real.sinh (8*β*t)-2*Real.sinh (4*β*t))

end C183Dipole

namespace C183Screened
variable {L : ℕ} [NeZero L]

open scoped Classical NNReal in
open C183Gradient C183Dipole in
/-- Read a word as a function of the two physical torus coordinates. -/
def curryMarks (a : Site L → Bool) : Mark L := fun x y=>a (x,y)

end C183Screened

namespace C183BiasLimit

open scoped Classical NNReal in
open unitInterval in
/-- Bernoulli word measure matching the finite weighted physical word. -/
def biasedWords (p : I) (A : Type*) [Fintype A] : Measure (A → Bool) :=
  Measure.pi (fun _ : A => bernoulliMeasure true false p)

open scoped Classical NNReal in
open unitInterval in
instance biasedWordsProbability (p : I) (A : Type*) [Fintype A] :
    IsProbabilityMeasure (biasedWords p A) := by
  unfold biasedWords
  infer_instance

open scoped Classical NNReal in
open unitInterval in
/-- The per-origin variance of the genuine vertical-domino current. -/
def siteVariance (p : I) : ℝ := 4*((p:ℝ)*(1-(p:ℝ)))^3

open scoped Classical NNReal in
open unitInterval in
/-- Standard deviation per site, equal to `2*(p*(1-p))^(3/2)`. -/
def siteStandardDeviation (p : I) : ℝ := Real.sqrt (siteVariance p)

end C183BiasLimit

namespace C183BiasStrict
variable {L : ℕ} [NeZero L]

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183Gradient C183Dipole C183Screened in
/-- Actual finite strict Gibbs odds as a function of the disorder word. -/
def strictOdds (β J t : ℝ) (a : Site L → Bool) : ℝ :=
  actualOdds β J t (curryMarks a)

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183Gradient C183Dipole C183Screened in
/-- Scale of the strict log odds from the physical domino coefficient and site variance. -/
def currentScale (p : I) (β J t : ℝ) (L : ℕ) : ℝ :=
  (quantum β J t*(L:ℝ))*siteStandardDeviation p

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183Gradient C183Dipole C183Screened in
/-- Push the physical disorder law through the strict odds, with a point mass at side zero. -/
def nativeStrictOddsMeasure (p : I) (β J t : ℝ) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (strictOdds β J t)

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183Gradient C183Dipole C183Screened in
theorem nativeStrictOddsMeasure_probability (p : I) (β J t : ℝ) (L : ℕ) :
    IsProbabilityMeasure (nativeStrictOddsMeasure p β J t L) := by
  unfold nativeStrictOddsMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183Gradient C183Dipole C183Screened in
/-- The probability law of the actual finite strict Gibbs log odds. -/
def nativeStrictOddsLaw (p : I) (β J t : ℝ) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nativeStrictOddsMeasure p β J t L,nativeStrictOddsMeasure_probability p β J t L⟩

end C183BiasStrict

namespace C183RareStrict
variable {L : ℕ} [NeZero L]

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183BiasStrict C183Gradient C183Dipole in
/-- Actual strict log odds divided by the native domino coefficient. -/
def strictRareRatio (β J t : ℝ) (a : Site L → Bool) : ℝ := strictOdds β J t a/quantum β J t

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183BiasStrict C183Gradient C183Dipole in
omit [NeZero L] in
/-- The pushforward under strict log odds divided by the domino coefficient. At side zero it is a
point mass at zero. -/
def nativeStrictRareMeasure (p : I) (β J t : ℝ) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (strictRareRatio β J t)

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183BiasStrict C183Gradient C183Dipole in
omit [NeZero L] in
theorem nativeStrictRareMeasure_prob (p : I) (β J t : ℝ) (L : ℕ) :
    IsProbabilityMeasure (nativeStrictRareMeasure p β J t L) := by
  unfold nativeStrictRareMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

open scoped Classical NNReal in
open unitInterval in
open C183BiasLimit C183BiasStrict C183Gradient C183Dipole in
omit [NeZero L] in
/-- The probability law of the strict log odds divided by the native domino coefficient. -/
def nativeStrictRareLaw (p : I) (β J t : ℝ) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nativeStrictRareMeasure p β J t L,nativeStrictRareMeasure_prob p β J t L⟩

end C183RareStrict

namespace C183Rare

open scoped Classical NNReal in
open unitInterval in
/-- The Poisson measure of rate `r`, transported from the naturals to the reals. -/
def poissonReal (r : ℝ≥0) : Measure ℝ := (poissonMeasure r).map (Nat.cast : ℕ→ℝ)

open scoped Classical NNReal in
open unitInterval in
instance poissonReal_probability (r : ℝ≥0) : IsProbabilityMeasure (poissonReal r) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := (Nat.cast : ℕ→ℝ))).aemeasurable).mpr inferInstance

open scoped Classical NNReal in
open unitInterval in
/-- The convolution of two rate-`r` Poisson measures with the second reflected about zero. -/
def signedPoissonPair (r : ℝ≥0) : Measure ℝ :=
  poissonReal r ∗ (poissonReal r).map (fun x : ℝ=> (-1)*x)

open scoped Classical NNReal in
open unitInterval in
theorem signedPoissonPair_probability (r : ℝ≥0) :
    IsProbabilityMeasure (signedPoissonPair r) := by
  have : IsProbabilityMeasure ((poissonReal r).map (fun x : ℝ=> (-1)*x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  unfold signedPoissonPair
  infer_instance

open scoped Classical NNReal in
open unitInterval in
/-- This law is the difference of two independent Poisson variables,
each of rate `r`, not merely matched first and second moments. -/
def signedPoissonLaw (r : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨signedPoissonPair r,signedPoissonPair_probability r⟩

end C183Rare

end C183Theorem2Model
