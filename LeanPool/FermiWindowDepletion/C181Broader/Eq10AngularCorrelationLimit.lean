/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
public import LeanPool.C182DirectionalRank.Fredholm.FeatureMajorant
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Instances.Matrix

/-! The true angular Fermi correlation determinant of every order is the
pointwise limit of actual finite band-basis truncations; the bound does not
grow with the rank of the truncation. No probability or determinant model
is supplied as an assumption. -/
public section
noncomputable section
open MeasureTheory Set Filter Function C182TriadOp C182Fredholm
open scoped InnerProductSpace ComplexConjugate ComplexOrder ENNReal Topology
namespace C181Broader

private theorem row_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (K : Kernel X Y) (x y : Y) :
    ⟪K.inputFeature μ x, K.inputFeature μ y⟫_ℂ = K.observationKernel μ x y := by
  rw [K.inputFeature_inner]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (K.featureMem (μ := μ) y)] with p hp
  exact congrArg (K.amp p x * ·) hp

theorem eq10Angular_true_row_sum {d : ℕ} (F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] {I : Type*}
    (b : HilbertBasis I ℂ (H2 (volume.restrict (eq10CycleBand F)))) (x y : PhysicalSpace d) :
    let K := eq10PhysicalSynthesis d
    HasSum (fun i => K.form (b i) x * conj (K.form (b i) y)) (eq10AngularCountKernel F x y) := by
  let K := eq10PhysicalSynthesis d
  let μ := volume.restrict (eq10CycleBand F)
  have h := b.hasSum_inner_mul_inner (K.inputFeature μ x) (K.inputFeature μ y)
  have swap (i : I) : ⟪b i, K.inputFeature μ y⟫_ℂ = conj (K.form (b i) y) := by
    rw [← K.inputFeature_inner, inner_conj_symm]
  have pair : ⟪K.inputFeature μ x, K.inputFeature μ y⟫_ℂ = eq10AngularCountKernel F x y :=
    (row_pair K x y).trans (eq10True_observation_angular F x y)
  rw [pair] at h
  simpa only [swap, K.inputFeature_inner] using h

/-- Simultaneous all-order fixed-site convergence and rank-independent
majorization of the actual original Fermi kernel's correlation determinants. -/
theorem eq10Angular_true_correlation_limit {d : ℕ} (F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] {I : Type*}
    (b : HilbertBasis I ℂ (H2 (volume.restrict (eq10CycleBand F))))
    (n : ℕ) (p : Fin n → PhysicalSpace d) :
    let K := eq10PhysicalSynthesis d
    let φ := fun (s : Finset I) (i : s) (x : PhysicalSpace d) => conj (K.form (b i) x)
    Tendsto (fun s => corr (kernel (φ s)) p) atTop (𝓝 (corr (eq10AngularCountKernel F) p)) ∧
    (∀ s : Finset I, 0 ≤ corr (kernel (φ s)) p ∧
      ‖corr (kernel (φ s)) p‖ ≤ (volume.real (eq10CycleBand F))^n) := by
  classical
  let K := eq10PhysicalSynthesis d
  let μ := volume.restrict (eq10CycleBand F)
  let φ := fun (s : Finset I) (i : s) (x : PhysicalSpace d) => conj (K.form (b i) x)
  have hker (x y : PhysicalSpace d) : Tendsto (fun s => kernel (φ s) x y) atTop
      (𝓝 (eq10AngularCountKernel F x y)) := by
    have h := eq10Angular_true_row_sum F b x y
    change Tendsto (fun s : Finset I => ∑ i ∈ s, K.form (b i) x * conj (K.form (b i) y)) atTop _
      at h
    have hk (s : Finset I) : kernel (φ s) x y = ∑ i ∈ s, K.form (b i) x * conj (K.form (b i) y)
      := by
      simp only [kernel, φ, Complex.conj_conj]
      exact s.sum_coe_sort (fun i => K.form (b i) x * conj (K.form (b i) y))
    simpa only [hk] using h
  constructor
  · have hm : Tendsto (fun s : Finset I => Matrix.of fun i j => kernel (φ s) (p i) (p j))
        atTop (𝓝 (Matrix.of fun i j => eq10AngularCountKernel F (p i) (p j))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hker (p i) (p j)
    exact continuous_id.matrix_det.continuousAt.tendsto.comp hm
  · intro s
    apply corr_finite_bounds
    intro x
    have bh := b.orthonormal.sum_inner_products_le (s := s) (K.inputFeature μ x)
    have normeq (i : I) : ‖⟪b i, K.inputFeature μ x⟫_ℂ‖ = ‖K.form (b i) x‖ := by
      rw [norm_inner_symm, K.inputFeature_inner]
    have amp (t : PhysicalSpace d) : ‖K.amp t x‖^2 = 1 := by
      change ‖Complex.exp (↑(2 * Real.pi * inner ℝ t x) * Complex.I)‖^2 = 1
      rw [Complex.norm_exp_ofReal_mul_I, one_pow]
    change (∑ i : s, ‖φ s i x‖^2) ≤ _
    simp only [φ, Complex.norm_conj]
    rw [s.sum_coe_sort (fun i => ‖K.form (b i) x‖^2)]
    simpa only [normeq, K.inputFeature_energy, amp, integral_const, smul_eq_mul, μ,
      measureReal_def,
      Measure.restrict_apply_univ, mul_one] using bh

end C181Broader
