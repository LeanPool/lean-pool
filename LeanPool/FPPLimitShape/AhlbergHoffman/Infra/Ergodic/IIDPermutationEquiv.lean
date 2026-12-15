/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.IIDPermutation
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Square

/-!
# Coordinate permutations as measurable equivalences

For `σ : ι ≃ ι`, `compEquiv σ` is the measurable equivalence `ω ↦ ω ∘ σ` of `ι → β`. Its integer
powers are `ω ↦ ω ∘ σ ^ n`, so the square ergodic theorem applies directly to two coordinate
permutations of an independent identically distributed field.

* `AhlbergHoffman.compEquiv`, `AhlbergHoffman.zpow_compEquiv_apply`
* `AhlbergHoffman.ergodic_compEquiv`, `AhlbergHoffman.measurePreserving_compEquiv`
* `AhlbergHoffman.ae_tendsto_squareAverage_comp_perm`
-/

@[expose] public section

namespace AhlbergHoffman

open MeasureTheory ProbabilityTheory Filter Topology

variable {ι β : Type*} [MeasurableSpace β] {P : Measure (ι → β)} {ν : Measure β}

/-- The measurable equivalence `ω ↦ ω ∘ σ` of `ι → β`. -/
def compEquiv (β : Type*) [MeasurableSpace β] (σ : ι ≃ ι) : (ι → β) ≃ᵐ (ι → β) :=
  MeasurableEquiv.piCongrLeft (fun _ : ι ↦ β) σ.symm

@[simp] theorem coe_compEquiv (σ : ι ≃ ι) :
    ⇑(compEquiv β σ) = fun ω : ι → β ↦ ω ∘ σ := by
  funext ω i
  rw [compEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp

/-- Integer powers of `compEquiv σ` are composition with the integer powers of `σ`. -/
theorem zpow_compEquiv_apply (σ : ι ≃ ι) (n : ℤ) (ω : ι → β) :
    ((compEquiv β σ).toEquiv ^ n) ω = ω ∘ ⇑(σ ^ n) := by
  induction n using Int.induction_on generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, ih]
    funext i
    simpa using congrArg ω (Equiv.Perm.zpow_apply_comm σ 1 n (x := i))
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, ih]
    funext i
    have hs : ((compEquiv β σ).toEquiv)⁻¹ ω = ω ∘ ⇑σ.symm := by
      exact (Equiv.symm_apply_eq _).2 (by funext j; simp)
    rw [hs]
    simpa using congrArg ω (Equiv.Perm.zpow_apply_comm σ (-1) (-n) (x := i))

/-- `ω ↦ ω ∘ σ` preserves an i.i.d. law, as a measurable equivalence. -/
theorem measurePreserving_compEquiv [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) (σ : ι ≃ ι) :
    MeasurePreserving (compEquiv β σ) P P := by
  simpa using measurePreserving_comp_perm hind hlaw σ

/-- `ω ↦ ω ∘ σ` is ergodic for an i.i.d. law, as a measurable equivalence. -/
theorem ergodic_compEquiv [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) {σ : ι ≃ ι}
    (hσ : ∀ s : Finset ι, ∀ᶠ n in atTop, Disjoint (σ^[n] '' (s : Set ι)) s) :
    Ergodic (compEquiv β σ) P := by
  simpa using ergodic_comp_perm hind hlaw hσ

/-- **Square averages along two coordinate permutations.** -/
theorem ae_tendsto_squareAverage_comp_perm [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) {σ₁ : ι ≃ ι} (σ₂ : ι ≃ ι)
    (hσ₁ : ∀ s : Finset ι, ∀ᶠ n in atTop, Disjoint (σ₁^[n] '' (s : Set ι)) s)
    {f : (ι → β) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦ (∑ i ∈ Finset.Icc (-(r : ℤ)) r,
      ∑ j ∈ Finset.Icc (-(r : ℤ)) r, f (ω ∘ ⇑(σ₂ ^ j) ∘ ⇑(σ₁ ^ i))) / (2 * r + 1) ^ 2) atTop
      (𝓝 (∫ y, f y ∂P)) := by
  have : IsProbabilityMeasure P := by
    rw [eq_infinitePi_of_iIndepFun hind hlaw]; infer_instance
  filter_upwards [ae_tendsto_squareAverage (ergodic_compEquiv hind hlaw hσ₁)
    (measurePreserving_compEquiv hind hlaw σ₂) hf hC] with ω hω
  simpa only [zpow_compEquiv_apply, Function.comp_assoc] using hω

end AhlbergHoffman
