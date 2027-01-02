/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Z
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LogPrime

/-! # Rotations on phase space and germs -/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Topology Set
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- Vague convergence, via continuous compactly supported real test functions.
Used for locally finite measures on locally compact spaces. -/
def VagueTendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν))

/-- Evaluation spaces at a cofinite set of primes. -/
structure EvalBase where
  /-- The cofinite set of primes at which evaluation spaces are given. -/
  good : Set Nat.Primes
  cofinite : goodᶜ.Finite
  /-- The evaluation space attached to each prime in `good`. -/
  Ω : good → Type*
  [measurableSpace : ∀ p, MeasurableSpace (Ω p)]
  /-- The measure on the evaluation space at each prime, a probability measure by `prob`. -/
  μ : ∀ p, Measure (Ω p)
  prob : ∀ p, IsProbabilityMeasure (μ p)

attribute [instance] EvalBase.measurableSpace EvalBase.prob

/-- A measurable crossing rotation at each prime of the evaluation base. -/
structure Rotation (B : EvalBase) (G : QGroup) where
  /-- The crossing rotation at each prime, a map from the evaluation space into `G`. -/
  h : ∀ p, B.Ω p → G
  measurable : ∀ p, Measurable (h p)

namespace EvalBase
variable (B : EvalBase)

/-- Pairs (prime, evaluation). -/
abbrev Site := Σ p, B.Ω p

/-- The measure $\beta = \sum \delta_p \mathbb{P}_p$. -/
def β : Measure B.Site :=
  Measure.sum fun p ↦ ENNReal.ofReal (pWeight p.val) • Measure.map (Sigma.mk p) (B.μ p)

end EvalBase

namespace Rotation
variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

/-- Crossing displacement. -/
def α (x : B.Site) : Z G := ⟨logPrime x.1, R.h x.1 x.2⟩

/-- The point of `Z G` with time `log p - n` and phase `R.h` at the site `x`. -/
def θ (n : ℝ) (x : B.Site) : Z G := ⟨logPrime x.1 - n, R.h x.1 x.2⟩

/-- The window measure $\mu_n$. -/
def window (n : ℝ) : Measure (Z G) := Measure.map (R.θ n) B.β

/-- The window measures of `R` converge vaguely to `kappa G`. -/
def Haar : Prop := VagueTendsto R.window atTop (kappa G)

/-- A limit point `z` along an ultrafilter on times tending to infinity and sites, avoiding sets of
vanishing measure. -/
structure Germ where
  /-- The ultrafilter on pairs of times and sites along which the limit is taken. -/
  u : Ultrafilter (ℝ × B.Site)
  /-- The limit point in phase space of `R.θ` along the ultrafilter `u`. -/
  z : Z G
  time : Tendsto Prod.fst u.toFilter atTop
  tendsto : Tendsto (fun i ↦ R.θ i.1 i.2) u.toFilter (𝓝 z)
  avoid (A : ℝ → Set B.Site) :
    Tendsto (fun n ↦ B.β (A n)) (u.map Prod.fst) (𝓝 0) → ∀ᶠ i in u.toFilter, i.2 ∉ A i.1

end Rotation
end OAI.NumberTheory.BSD.RADCOM
