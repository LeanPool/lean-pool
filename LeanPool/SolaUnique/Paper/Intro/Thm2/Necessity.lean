/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Tail
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate

/-! # Thm2: Necessity -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `thm2#necessity`: any absolute renormalized
Neumann solution forces the balance condition. -/
theorem thm2.necessity {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) :
    ∀ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u →
      IsNeumannBalanced Ω hΩb p μ ℒ := by
  intro u hu
  exact (lem_tail .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth μ ℒ u hu).2.2.2.1

end PLaplace.Paper

end
