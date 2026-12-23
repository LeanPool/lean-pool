/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth

/-! # Excess: THyp -/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:T-hyp`: Assumption (T) in the setting of Section 7.
The function is integrable, each positive-height truncation represents an element of `V`,
and one real constant bounds the tested fluxes by the supremum of the test on `Ω`.
The gradient of the truncation is the gradient of its Sobolev class. In the Neumann
case the test is given by its ambient smooth extension. -/
def HasUniformTruncationFluxBound {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (u : (Fin n → ℝ) → ℝ) : Prop :=
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  Integrable u μ ∧ ∃ M₀ : ℝ, ∀ (k : ℝ) (hk : 0 < k),
    ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[μ] (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        let pairing := fun x =>
          dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1))
        Integrable pairing μ ∧
          |∫ x, pairing x ∂μ| ≤ M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)

end PLaplace.Paper

end
