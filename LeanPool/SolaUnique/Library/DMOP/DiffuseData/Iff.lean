/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Diffuse
public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Representation
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Diffuse data are exactly the `L¹ - div Lᵖ'` data

On a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 < p`, the total variation of a finite signed measure `ν`
on `Ω` charges no Borel set with polar image if and only if `ν = f - div g` on smooth tests for
some `f ∈ L¹(Ω)` and `g ∈ Lᵖ'(Ω; ℝⁿ)` (`PLaplace.DMOP.diffuse_iff_exists_representsLoad`).

The forward direction is `PLaplace.DMOP.exists_representsLoad_of_diffuse`, the backward one is
`PLaplace.DMOP.diffuse_of_representsLoad`; both are stated at the same `Ω`, `p` and test identity.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- On a bounded open `Ω`, the total variation of a finite signed measure `ν` charges no Borel set
with polar image if and only if `ν = f - div g` on smooth tests for some `f ∈ L¹(Ω)` and
`g ∈ Lᵖ'(Ω; ℝⁿ)`, `p' = p/(p - 1)`. -/
theorem diffuse_iff_exists_representsLoad {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (ν : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) :
    (∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
        IsPolar p (Subtype.val '' E) → ν.totalVariation E = 0) ↔
      ∃ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ)),
        Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
          ν.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
          Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•ν =
            (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
              ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  exact ⟨fun h => exists_representsLoad_of_diffuse hn Ω hΩ p hp ν h,
    fun ⟨_, _, hf, hg, h⟩ => diffuse_of_representsLoad hn Ω hΩ p hp hf hg h⟩

end PLaplace.DMOP

end
