/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularFredholmSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! For the actual angular Fermi covariance, the *sum of integrated physical
factorial determinants* equals the eigenvalue product at every real field,
not just at zero or by postulating a probability-generating determinant. -/
public section
noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap C182TriadOp C182Fredholm
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
namespace C181Broader

private theorem gram_entries {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel X Y) (b : HilbertBasis I ℂ (H2 μ)) (l : I → ℝ)
    (hv : ∀ i, (K.operator μ ν).adjoint (K.operator μ ν (b i)) = (l i : ℂ) • b i)
    (i j : I) [DecidableEq I] :
    (∫ y, conj (K.form (b i) y) * K.form (b j) y ∂ν) = if i=j then (l i : ℂ) else 0 := by
  let G := K.operator μ ν
  calc
    _ = inner ℂ (G (b i)) (G (b j)) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [K.operator_rep (ν := ν) (b i), K.operator_rep (ν := ν) (b j)] with y hi hj
      simp only [G, RCLike.inner_apply', hi, hj]
    _ = inner ℂ (b i) (G.adjoint (G (b j))) := (G.adjoint_inner_right ..).symm
    _ = _ := by
      rw [show G.adjoint (G (b j)) = _ from hv j, inner_smul_right, orthonormal_iff_ite.mp
        b.orthonormal]
      by_cases h : i=j
      · subst j; simp
      · simp [h]

/-- The complete spectral product for the same continuum kernel is generated
by its entire all-orders *integrated* angular correlation series. -/
theorem eq10Angular_factorial_series_spectral_product {d : ℕ} (F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] {I : Type*}
    (b : HilbertBasis I ℂ (H2 (volume.restrict (eq10CycleBand F))))
    (ν : Measure (PhysicalSpace d)) [IsFiniteMeasure ν] (l : I → ℝ)
    (hv : ∀ i, let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) ν
      G.adjoint (G (b i)) = (l i : ℂ) • b i) (a : ℝ) :
    let c := fun n => a^n * coefficient ν (eq10AngularCountKernel F) n
    Summable (fun n => ‖c n‖) ∧ HasProd (fun i => 1 + a * l i) (∑' n, c n) := by
  classical
  let K := eq10PhysicalSynthesis d
  let μ := volume.restrict (eq10CycleBand F)
  obtain ⟨S, _, off, series⟩ := eq10Angular_true_fredholm_series F b
  let φ := fun (s : Finset S) (i : s) (y : PhysicalSpace d) => conj (K.form (b i.val.val) y)
  have en (i j) := gram_entries (ν := ν) K b l hv i j
  have hzero (i : I) (hi : i ∉ S) : l i = 0 := by
    have g := en i i
    simp only [K, off i hi, map_zero, zero_mul, integral_zero, ite_true] at g
    exact_mod_cast g.symm
  have hsupp : Function.mulSupport (fun i => 1 + a * l i) ⊆ S := by
    intro i hn
    by_contra h
    exact hn (by simp [hzero i h])
  obtain ⟨sumAbs, lim⟩ := series ν a
  refine ⟨sumAbs, (hasProd_subtype_iff_of_mulSupport_subset hsupp).mp ?_⟩
  have det (s : Finset S) : (1 + (a : ℂ) • gramMatrix ν (φ s)).det.re = ∏ i ∈ s, (1 + a * l
    i.val) := by
    have mat : (1 + (a : ℂ) • gramMatrix ν (φ s)) =
        Matrix.diagonal (fun i : s => (↑(1 + a * l i.val.val : ℝ) : ℂ)) := by
      ext i j
      simp only
        [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gramMatrix, Matrix.of_apply, φ,
          Complex.conj_conj]
      rw [en i.val.val j.val.val]
      by_cases e : i=j
      · subst j; simp
      · have ne : i.val.val ≠ j.val.val := fun h => e (Subtype.ext (Subtype.ext h))
        simp [e, ne]
    rw [mat, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
    exact s.prod_coe_sort (fun i : S => 1 + a * l i.val)
  change Tendsto (fun s : Finset S => ∏ i ∈ s, (1 + a * l i.val)) atTop _
  change Tendsto (fun s : Finset S => (1 + (a : ℂ) • gramMatrix ν (φ s)).det.re) atTop _ at lim
  simpa only [det] using lim

end C181Broader
