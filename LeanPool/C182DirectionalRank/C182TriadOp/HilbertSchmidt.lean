/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182TriadOp.Operator
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity

/-! # Hilbert Schmidt -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace C182TriadOp

/-- The squared Hilbert norm is the integral of the squared pointwise norm. -/
theorem energy_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : H2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K]
  change ((Complex.ofReal ‖v x‖) ^ 2).re = ‖v x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.featureMem (K : Kernel X Y) (y : Y) :
    MemLp (fun x => conj (K.amp x y)) 2 μ := by
  have hc : Continuous (fun x => K.amp x y) :=
    K.continuous.comp (continuous_id.prodMk continuous_const)
  exact MemLp.of_bound (Complex.continuous_conj.comp hc).aestronglyMeasurable
    K.cap (Eventually.of_forall fun x => by simpa using K.norm_le x y)

/-- Input L² vector represented by the conjugated kernel amplitude at output point `y`. -/
def Kernel.inputFeature (K : Kernel X Y) (μ : Measure X)
    [IsFiniteMeasure μ] (y : Y) : H2 μ :=
  (K.featureMem y).toLp (fun x => conj (K.amp x y))

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.inputFeature_inner (K : Kernel X Y) (y : Y) (v : H2 μ) :
    ⟪K.inputFeature μ y, v⟫_ℂ = K.form v y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (K.featureMem (μ := μ) y)] with x h
  change ⟪K.inputFeature μ y x, v x⟫_ℂ = _
  rw [show K.inputFeature μ y x = conj (K.amp x y) from h]
  simp [mul_comm]

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.inputFeature_energy (K : Kernel X Y) (y : Y) :
    ‖K.inputFeature μ y‖ ^ 2 = ∫ x, ‖K.amp x y‖ ^ 2 ∂μ := by
  rw [energy_L2]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (K.featureMem (μ := μ) y)] with x h
  rw [show K.inputFeature μ y x = conj (K.amp x y) from h, Complex.norm_conj]

omit [SecondCountableTopology X] in
private theorem Kernel.energy_integrable (K : Kernel X Y) :
    Integrable (fun y => ∫ x, ‖K.amp x y‖ ^ 2 ∂μ) ν := by
  have h : Integrable (fun z : Y × X => ‖K.amp z.2 z.1‖ ^ 2) (ν.prod μ) :=
    Integrable.of_bound ((K.continuous.comp continuous_swap).norm.pow 2).aestronglyMeasurable
      (K.cap^2) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_le z.2 z.1) 2)
  exact h.integral_prod_left

omit [SecondCountableTopology X] in
/-- The continuum synthesis map has a Hilbert–Schmidt energy bound on
every finite orthonormal subspace. The bound is the actual squared kernel
integral, not an assumed compactness or matrix approximation. -/
theorem Kernel.finite_HS_energy (K : Kernel X Y) {I : Type*}
    (v : I → H2 μ) (hv : Orthonormal ℂ v) (s : Finset I) :
    ∑ i ∈ s, ‖K.operator μ ν (v i)‖ ^ 2 ≤
      ∫ y, ∫ x, ‖K.amp x y‖ ^ 2 ∂μ ∂ν := by
  have bessel (y : Y) :
      ∑ i ∈ s, ‖K.form (v i) y‖ ^ 2 ≤ ∫ x, ‖K.amp x y‖ ^ 2 ∂μ := by
    have h := hv.sum_inner_products_le (s := s) (K.inputFeature μ y)
    simp_rw [show ∀ i, ‖⟪v i,K.inputFeature μ y⟫_ℂ‖ =
      ‖⟪K.inputFeature μ y,v i⟫_ℂ‖ from fun i => norm_inner_symm (𝕜 := ℂ) ..,
      K.inputFeature_inner, K.inputFeature_energy] at h
    exact h
  have hi (i : I) : Integrable (fun y => ‖K.form (v i) y‖ ^ 2) ν :=
    ((Lp.memLp (K.operator μ ν (v i))).integrable_norm_pow (p := 2) (by decide)).congr
      ((K.operator_rep (v i)).mono (fun y hy => congrArg (fun z : ℂ => ‖z‖ ^ 2) hy))
  calc
    _ = ∑ i ∈ s, ∫ y, ‖K.form (v i) y‖ ^ 2 ∂ν := by
      apply Finset.sum_congr rfl
      intro i _
      rw [energy_L2]
      exact integral_congr_ae ((K.operator_rep (v i)).mono
        (fun y hy => congrArg (fun z : ℂ => ‖z‖ ^ 2) hy))
    _ = ∫ y, ∑ i ∈ s, ‖K.form (v i) y‖ ^ 2 ∂ν := (integral_finsetSum _ (fun i _ => hi i)).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ (fun i _ => hi i)) K.energy_integrable bessel

omit [SecondCountableTopology X] in
theorem Kernel.summable_HS_energy (K : Kernel X Y) {I : Type*}
    (v : I → H2 μ) (hv : Orthonormal ℂ v) :
    Summable (fun i => ‖K.operator μ ν (v i)‖ ^ 2) :=
  summable_of_sum_le (fun i => sq_nonneg ‖K.operator μ ν (v i)‖)
    (K.finite_HS_energy v hv)

end C182TriadOp
