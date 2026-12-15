/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularIntegratedCorrelation
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FredholmEntireCoefficients
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-! The actual all-orders continuum factorial-integral expansion is an
absolutely convergent Fredholm series for every real field, including the
undiscounted hole field −1, without assuming a Fredholm identity. -/
public section
noncomputable section
open Set Function Filter MeasureTheory C182TriadOp C182Fredholm
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
namespace C181Broader

open scoped Classical in
theorem eq10Angular_true_fredholm_series {d : ℕ} (F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] {I : Type*}
    (b : HilbertBasis I ℂ (H2 (volume.restrict (eq10CycleBand F)))) :
    ∃ S : Set I, S.Countable ∧
      (∀ i ∉ S, ∀ x, (eq10PhysicalSynthesis d).form (b i) x = 0) ∧
      ∀ (ν : Measure (PhysicalSpace d)) [IsFiniteMeasure ν] (a : ℝ),
        let K := eq10PhysicalSynthesis d
        let φ := fun (s : Finset S) (i : s) (x : PhysicalSpace d) => conj (K.form (b i.val.val) x)
        let c := fun n => a^n * coefficient ν (eq10AngularCountKernel F) n
        Summable (fun n => ‖c n‖) ∧
        Tendsto (fun s => (1 + (a : ℂ) • gramMatrix ν (φ s)).det.re) atTop (𝓝 (∑' n, c n)) := by
  classical
  obtain ⟨S, hS, off, integ⟩ := eq10Angular_true_integrated_coefficients F b
  refine ⟨S, hS, off, ?_⟩
  intro ν _ a
  let K := eq10PhysicalSynthesis d
  let μ := volume.restrict (eq10CycleBand F)
  let B := volume.real (eq10CycleBand F)
  let φ := fun (s : Finset S) (i : s) (x : PhysicalSpace d) => conj (K.form (b i.val.val) x)
  let f := fun (s : Finset S) (n : ℕ) => a^n * coefficient ν (kernel (φ s)) n
  let c := fun n => a^n * coefficient ν (eq10AngularCountKernel F) n
  let M := fun n : ℕ => (‖a‖*(B * ν.real univ))^n / n.factorial
  have ub (s : Finset S) (x : PhysicalSpace d) : (∑ j : s, ‖φ s j x‖^2) ≤ B := by
    have o := b.orthonormal.comp (fun i : S => i.val) Subtype.val_injective
    have h := o.sum_inner_products_le (s := s) (K.inputFeature μ x)
    have ne (i : S) : ‖⟪b i.val, K.inputFeature μ x⟫_ℂ‖ = ‖K.form (b i.val) x‖ := by
      rw [norm_inner_symm, K.inputFeature_inner]
    have amp (t : PhysicalSpace d) : ‖K.amp t x‖^2 = 1 := by
      change ‖Complex.exp (↑(2 * Real.pi * inner ℝ t x) * Complex.I)‖^2 = 1
      rw [Complex.norm_exp_ofReal_mul_I, one_pow]
    simp only [φ, Complex.norm_conj]
    rw [s.sum_coe_sort (fun i : S => ‖K.form (b i.val) x‖^2)]
    simpa only [Function.comp_apply, ne, K.inputFeature_energy, amp, integral_const, smul_eq_mul,
      μ, B,
      measureReal_def, Measure.restrict_apply_univ, mul_one] using h
  have fb (s : Finset S) (n : ℕ) : ‖f s n‖ ≤ M n := eq10Finite_coeff_majorant ν (φ s) B (ub s) a n
  have cv (n : ℕ) : Tendsto (fun s => f s n) atTop (𝓝 (c n)) := (integ ν n).const_mul (a^n)
  have hM : Summable M := Real.summable_pow_div_factorial _
  have limB (n) : ‖c n‖ ≤ M n :=
    le_of_tendsto (cv n).norm (Eventually.of_forall (fun s => fb s n))
  refine ⟨hM.of_norm_bounded (fun n => by rw [norm_norm]; exact limB n), ?_⟩
  have hi (s : Finset S) (i j : s) : Integrable (fun x => φ s i x * conj (φ s j x)) ν := by
    have im (k : s) : MemLp (φ s k) 2 ν := (K.form_memLp (ν := ν) (b k.val.val)).star
    exact (im i).integrable_mul (im j).star
  have ident (s : Finset S) : (1 + (a : ℂ) • gramMatrix ν (φ s)).det.re = ∑' n, f s n :=
    (eq10Finite_det_field ν (φ s) (hi s) a).tsum_eq.symm
  change Tendsto (fun s => (1 + (a : ℂ) • gramMatrix ν (φ s)).det.re) atTop (𝓝 (∑' n, c n))
  simp only [ident]
  exact tendsto_tsum_of_dominated_convergence hM cv (Eventually.of_forall fb)

end C181Broader
