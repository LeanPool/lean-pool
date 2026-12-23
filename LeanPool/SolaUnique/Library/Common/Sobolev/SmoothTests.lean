/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Smooth tests and their Sobolev graph elements
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open Set
open scoped ContDiff Interval
variable {n : ℕ}

/-- The gradient `∇ψ` as a field with values in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def smoothGradient (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => fderiv ℝ ψ x (Pi.single i 1)

/-- The Euclidean gradient of a smooth function is continuous. -/
theorem continuous_smoothGradient {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) : Continuous
    (smoothGradient ψ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun _ => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- The gradient of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_smoothGradient {ψ : (Fin n → ℝ) → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (smoothGradient ψ) :=
  (hc.fderiv ℝ).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ =>
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => L (Pi.single i 1)) (by simp; rfl)

/-- A smooth compactly supported function has its classical gradient as weak gradient. -/
theorem hasWeakGradient_smooth_compactSupport {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (_hc : HasCompactSupport ψ) :
    HasWeakGradient Ω ψ (fun x i => fderiv ℝ ψ x (Pi.single i 1)) :=
  hasWeakGradient_of_contDiff hψ

/-- A smooth compactly supported function defines a graph element with value `ψ` and gradient
`∇ψ`. -/
theorem exists_sobolev_of_smooth_compactSupport {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)]
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ u : SobolevSpace Ω r, u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ψ ∧
      (fun x => WithLp.ofLp (u.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ ψ x (Pi.single i 1) := by
  have hv : MemLp ψ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hψ.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict _
  have hg : MemLp (smoothGradient ψ) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((continuous_smoothGradient hψ).memLp_of_hasCompactSupport (μ := volume)
      (hasCompactSupport_smoothGradient hc)).restrict _
  have hmem : HasWeakGradient Ω (⇑(hv.toLp _)) (fun x i => (hg.toLp _) x i) := by
    refine hasWeakGradient_congr_of_aeEq (hasWeakGradient_smooth_compactSupport hψ hc)
        hv.coeFn_toLp.symm ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  refine ⟨⟨WithLp.toLp _ (hv.toLp _, hg.toLp _), hmem⟩, hv.coeFn_toLp, ?_⟩
  filter_upwards [hg.coeFn_toLp] with x hx
  change WithLp.ofLp ((hg.toLp (smoothGradient ψ)) x) = _
  rw [hx]
  rfl

/-- Each coordinate of the Euclidean gradient is the corresponding directional derivative. -/
theorem ofLp_smoothGradient (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    WithLp.ofLp (smoothGradient ψ x) = fun i => fderiv ℝ ψ x (Pi.single i 1) :=
  rfl

/-- A test integral over a set containing the support of the test is the integral over the whole
space. -/
theorem setIntegral_mul_eq_integral_of_tsupport_subset {U : Set (Fin n → ℝ)} {g φ : (Fin n → ℝ)
    → ℝ} (hs : tsupport φ ⊆ U) :
    ∫ x in U, g x * φ x = ∫ x, g x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]

end

section

open MeasureTheory Filter Topology
open Set
open scoped ContDiff Interval
variable {n : ℕ}
variable {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]

/-- The gradient projection preserves addition. -/
theorem sobolev_grad_add (v w : SobolevSpace Ω r) : (v + w).grad = v.grad + w.grad := rfl

/-- The gradient projection preserves scalar multiplication. -/
theorem sobolev_grad_smul (c : ℝ) (v : SobolevSpace Ω r) : (c • v).grad = c • v.grad := rfl

/-- The zero Sobolev element has zero gradient. -/
theorem sobolev_grad_zero : (0 : SobolevSpace Ω r).grad = 0 := rfl

/-- The value projection preserves addition. -/
theorem sobolev_value_add (v w : SobolevSpace Ω r) : (v + w).value = v.value + w.value := rfl

/-- The value projection preserves scalar multiplication. -/
theorem sobolev_value_smul (c : ℝ) (v : SobolevSpace Ω r) : (c • v).value = c • v.value := rfl

/-- The zero Sobolev element has zero value. -/
theorem sobolev_value_zero : (0 : SobolevSpace Ω r).value = 0 := rfl

end

end PLaplace

end
