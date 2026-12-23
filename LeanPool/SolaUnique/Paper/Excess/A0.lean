/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth

/-! # Excess: A0 -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:a0`: the standing setting of Section 7.
The solution predicate uses the energy equation with zero load and solutions in `V`.
The admissible-test predicate uses the ambient smooth functions representing the tests on
the problem's carrier. -/
structure ExcessSectionSetting {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (IsEnergySolution : SignedMeasure ↥(P.carrier Ω) → SobolevSpace Ω p → Prop)
    (IsAdmissible : ((Fin n → ℝ) → ℝ) → Prop) : Prop where
  connected : IsConnected (Ω : Set (Fin n → ℝ))
  caratheodory : IsCaratheodory Ω a
  growth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a
  vanishesAtZero : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0
  energySolution_iff (μ : SignedMeasure ↥(P.carrier Ω)) (U : SobolevSpace Ω p) :
    IsEnergySolution μ U ↔ U ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p a μ 0 U
  admissible_iff (φ : (Fin n → ℝ) → ℝ) : IsAdmissible φ ↔ P.IsSmoothTest Ω φ

end PLaplace.Paper
