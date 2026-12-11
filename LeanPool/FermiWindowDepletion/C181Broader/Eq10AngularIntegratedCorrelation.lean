/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCorrelationLimit
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Integrated true angular Fermi factorial coefficients for the canonical
continuum kernel. A single countable active subset of an arbitrary complete
basis works at once for all sites, all orders and all finite apertures. -/
public section
noncomputable section
open Set Filter Function C182TriadOp C182Fredholm MeasureTheory
open scoped ENNReal Pointwise InnerProductSpace Topology ComplexConjugate
namespace C181Broader

private theorem countable_active {d : ℕ} (F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] {I : Type*}
    (b : HilbertBasis I ℂ (H2 (volume.restrict (eq10CycleBand F)))) :
    ∃ S : Set I, S.Countable ∧
      ∀ i ∉ S, ∀ x, (eq10PhysicalSynthesis d).form (b i) x = 0 := by
  classical
  let v (x : PhysicalSpace d) (i : I) := (eq10PhysicalSynthesis d).form (b i) x
  let w x i := v x i * conj (v x i)
  obtain ⟨T, tC, tD⟩ := TopologicalSpace.exists_countable_dense (PhysicalSpace d)
  let S := ⋃ x ∈ T, Function.support (w x)
  have h (x) : (Function.support (w x)).Countable :=
    (eq10Angular_true_row_sum F b x x).summable.countable_support
  refine ⟨S, tC.biUnion (fun x _ => h x), ?_⟩
  intro i off x
  have e : EqOn (fun x => v x i) (fun _ => 0) T := by
    intro t ht
    by_contra hn
    apply off
    apply mem_iUnion₂.mpr
    refine ⟨t, ht, ?_⟩
    exact mul_ne_zero hn ((map_ne_zero (starRingEnd ℂ)).mpr hn)
  exact e.closure ((eq10PhysicalSynthesis d).form_continuous (b i)) continuous_const (tD x)

/-- The factorial coefficients, with the actual normalization n!, are limits
of the coefficients of the true mode sections, for every order and aperture
on the very same active set. There is no assumed count law or spectral budget. -/
theorem eq10Angular_true_integrated_coefficients {d : ℕ} (F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] {I : Type*}
    (b : HilbertBasis I ℂ (H2 (volume.restrict (eq10CycleBand F)))) :
    ∃ S : Set I, S.Countable ∧
      (∀ i ∉ S, ∀ x, (eq10PhysicalSynthesis d).form (b i) x = 0) ∧
      ∀ (ν : Measure (PhysicalSpace d)) [IsFiniteMeasure ν] (n : ℕ),
        let K := eq10PhysicalSynthesis d
        let φ := fun (s : Finset S) (i : s) (x : PhysicalSpace d) => conj (K.form (b i.val.val) x)
        Tendsto (fun s => coefficient ν (kernel (φ s)) n) atTop
          (𝓝 (coefficient ν (eq10AngularCountKernel F) n)) := by
  classical
  obtain ⟨S, hS, off⟩ := countable_active F b
  let : Countable S := hS.to_subtype
  refine ⟨S, hS, off, ?_⟩
  intro ν _ n
  let μ := volume.restrict (eq10CycleBand F)
  let K := eq10PhysicalSynthesis d
  let φ := fun (s : Finset S) (i : s) (x : PhysicalSpace d) => conj (K.form (b i.val.val) x)
  have cov (x y : PhysicalSpace d) : Tendsto (fun s => kernel (φ s) x y) atTop
      (𝓝 (eq10AngularCountKernel F x y)) := by
    let v (i : I) := K.form (b i) x * conj (K.form (b i) y)
    have sub : Function.support v ⊆ S := by
      intro i hn
      by_contra hi
      apply hn
      simp only [v, K, off i hi x, zero_mul]
    have law : HasSum (fun i : S => v i.val) (eq10AngularCountKernel F x y) :=
      (hasSum_subtype_iff_of_support_subset sub).mpr (eq10Angular_true_row_sum F b x y)
    change Tendsto (fun s : Finset S => ∑ i ∈ s, v i.val) atTop _ at law
    have hk (s : Finset S) : kernel (φ s) x y = ∑ i ∈ s, v i.val := by
      simp only [φ, kernel, Complex.conj_conj]
      exact s.sum_coe_sort (fun i : S => v i.val)
    simpa only [hk] using law
  have dlim (p : Fin n → PhysicalSpace d) : Tendsto (fun s => (corr (kernel (φ s)) p).re) atTop
      (𝓝 (corr (eq10AngularCountKernel F) p).re) := by
    have hm : Tendsto (fun s : Finset S => Matrix.of fun i j => kernel (φ s) (p i) (p j)) atTop
        (𝓝 (Matrix.of fun i j => eq10AngularCountKernel F (p i) (p j))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => cov (p i) (p j)
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (continuous_id.matrix_det.continuousAt.tendsto.comp hm)
  have hb (s : Finset S) (x : PhysicalSpace d) :
      (∑ j : s, ‖φ s j x‖^2) ≤ volume.real (eq10CycleBand F) := by
    have o := b.orthonormal.comp (fun i : S => i.val) Subtype.val_injective
    have h := o.sum_inner_products_le (s := s) (K.inputFeature μ x)
    have normeq (i : S) : ‖⟪b i.val, K.inputFeature μ x⟫_ℂ‖ = ‖K.form (b i.val) x‖ := by
      rw [norm_inner_symm, K.inputFeature_inner]
    have amp (t : PhysicalSpace d) : ‖K.amp t x‖^2 = 1 := by
      change ‖Complex.exp (↑(2 * Real.pi * inner ℝ t x) * Complex.I)‖^2 = 1
      rw [Complex.norm_exp_ofReal_mul_I, one_pow]
    simp only [φ, Complex.norm_conj]
    rw [s.sum_coe_sort (fun i : S => ‖K.form (b i.val) x‖^2)]
    simpa only [Function.comp_apply, normeq, K.inputFeature_energy, amp, integral_const,
      smul_eq_mul, μ,
      measureReal_def, Measure.restrict_apply_univ, mul_one] using h
  have dc (s : Finset S) : Continuous (fun p : Fin n → PhysicalSpace d => (corr (kernel (φ s))
    p).re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous fun p : Fin n → PhysicalSpace d => ∑ k : s, conj (φ s k (p i)) * φ s k (p j)
    apply continuous_finsetSum _; intro k _
    have c := Complex.continuous_conj.comp (K.form_continuous (b k.val.val))
    exact ((Complex.continuous_conj.comp c).comp (continuous_apply i)).mul (c.comp
      (continuous_apply j))
  have intlim : Tendsto (fun s => ∫ p : Fin n → PhysicalSpace d, (corr (kernel (φ s)) p).re
      ∂Measure.pi (fun _ => ν)) atTop (𝓝 (∫ p : Fin n → PhysicalSpace d, (corr
        (eq10AngularCountKernel F) p).re
      ∂Measure.pi (fun _ => ν))) := by
    apply tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun s => (dc
      s).aestronglyMeasurable)
    · refine ⟨(volume.real (eq10CycleBand F))^n, Eventually.of_forall fun s =>
      Eventually.of_forall fun p => ?_⟩
      exact (Complex.abs_re_le_norm _).trans (corr_finite_bounds (φ s) _ (hb s) p).2
    · exact Eventually.of_forall dlim
  exact intlim.div_const _

end C181Broader
