/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Representation
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.Flux

/-!
# Field and Sobolev preliminaries

The diffuse load representation, vanishing of the field at zero, and
Sobolev, capacity, and vector identities used throughout the construction.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- Step 1 of the route: the diffuse part `μd` of a capacitary decomposition is represented as
`f - div g` with `f ∈ L¹(Ω)` and `g ∈ Lᵖ'(Ω)`, tested against smooth functions compactly supported
in `Ω`. -/
theorem DE1_representsLoad {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm) :
    ∃ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ)),
      Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) :=
  exists_representsLoad_of_diffuse hn Ω hΩ p hp μd hd.2.1

/-- Under the structure conditions of the target, `a(x, 0) = 0` for a.e. `x ∈ Ω`. -/
theorem DE1_field_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha : IsCaratheodory Ω a) (hν : 0 < ν)
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y)) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0 := by
  filter_upwards [ha.2, hfield] with x hc hx
  refine eq_zero_of_continuous_coercive hc fun z => le_trans ?_ (hx.2.1 z).1
  exact mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- An element of `W^{1,r}(Ω)` is a local Sobolev jet with its value and gradient. -/
theorem DE1_memSobolevLoc {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (hr : 1 ≤ r) (w : SobolevSpace Ω r) :
    MemSobolevLoc Ω r hr (⇑w.value) (fun x i => w.grad x i) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hw : MemSobolev Ω r hr (⇑w.value) (fun x i => w.grad x i) :=
    ⟨Lp.memLp _, e.toContinuousLinearMap.comp_memLp w.grad, w.2⟩
  exact ⟨fun V _ hV => hw.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun V _ hV => hw.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    hw.2.2⟩

variable {n : ℕ}

end PLaplace.DMOP

end
