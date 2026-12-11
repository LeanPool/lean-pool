/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14PhysicalKernelExactHSEnergy
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalWindowReadback
import LeanPool.C182DirectionalRank.C182TriadOp.Products
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Eq14 Original Physical Spatial Trace -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap C182TriadOp
open scoped ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace C181Broader

private theorem eq14_trace_orthonormal_basis_countable {J Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [TopologicalSpace.SeparableSpace Y]
    (c : HilbertBasis J ℂ Y) : Countable J := by
  classical
  let B (j : J) := Metric.ball (c j) (1 / 2 : ℝ)
  refine Pairwise.countable_of_isOpen_disjoint (s := B) ?_
    (fun _ => Metric.isOpen_ball) (fun j => ⟨c j, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  change Disjoint (B i) (B j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi : dist x (c i) < (1 / 2 : ℝ) := hxi
  have hj : dist x (c j) < (1 / 2 : ℝ) := hxj
  have hc := (orthonormal_iff_ite.mp c.orthonormal) i j
  rw [ite_eq_right hij] at hc
  have hSq : dist (c i) (c j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hc, c.orthonormal.norm_eq_one i,
      c.orthonormal.norm_eq_one j]
    norm_num
  have hDist : dist (c i) (c j) < 1 := calc
    _ ≤ dist (c i) x + dist x (c j) := dist_triangle _ _ _
    _ < (1 / 2 : ℝ) + (1 / 2 : ℝ) := add_lt_add (by simpa only [dist_comm] using hi) hj
    _ = 1 := by norm_num
  have hLe := pow_le_pow_left₀ dist_nonneg hDist.le 2
  nlinarith only [hSq, hLe]

/-- The index set of any complete physical-aperture L² basis is countable.
No eigenvalue multiplicity is discarded. -/
theorem eq14_physical_spatial_basis_countable {d : ℕ} {I : Type*}
    (H : Set (PhysicalSpace d))
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict H))) : Countable I := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact eq14_trace_orthonormal_basis_countable u

/-- The true spatial Gram eigenvalues have exact trace on the original plane
aperture: the product of its Lebesgue volume and the true cycle-band volume. -/
theorem eq14_actual_physical_spatial_trace {d : ℕ} {I : Type*}
    (F H : Set (PhysicalSpace d)) [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict H)]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict H))) (ell : I → ℝ)
    (he :
      let G := (eq10PhysicalSynthesis d).operator
        (volume.restrict (eq10CycleBand F)) (volume.restrict H)
      ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    Summable ell ∧ (∑' i, ell i) = volume.real H * volume.real (eq10CycleBand F) := by
  let Q := volume.restrict (eq10CycleBand F)
  let W := volume.restrict H
  let K := eq10PhysicalSynthesis d
  let G := K.operator Q W
  let : Countable I := eq14_physical_spatial_basis_countable H u
  change ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i at he
  have hEnergy (i : I) : ‖G.adjoint (u i)‖ ^ 2 = ell i := by
    have h := G.adjoint.apply_norm_sq_eq_inner_adjoint_right (u i)
    rw [adjoint_adjoint] at h
    change _ = (inner ℂ (u i) (G (G.adjoint (u i)))).re at h
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.norm_eq_one] at h
    simpa using h
  have hAdj : G.adjoint = K.flip.operator W Q := K.operator_adjoint
  have hNorm (x p : PhysicalSpace d) : ‖K.flip.amp x p‖ ^ 2 = 1 := by
    change ‖conj (Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I))‖ ^ 2 = 1
    rw [Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hBand : (∫ p, ∫ x, ‖K.flip.amp x p‖ ^ 2 ∂W ∂Q) =
      volume.real H * volume.real (eq10CycleBand F) := by
    simp only [hNorm, integral_const, smul_eq_mul, mul_one, W, Q, measureReal_restrict_apply_univ]
    exact mul_comm _ _
  refine ⟨?_, ?_⟩
  · exact (K.flip.summable_HS_energy (μ := W) (ν := Q) u u.orthonormal).congr
      (fun i => by rw [← hAdj, hEnergy])
  · calc
      _ = ∑' i, ‖K.flip.operator W Q (u i)‖ ^ 2 :=
        tsum_congr (fun i => by rw [← hAdj, hEnergy])
      _ = ∫ p, ∫ x, ‖K.flip.amp x p‖ ^ 2 ∂W ∂Q :=
        eq14_kernel_basis_energy_exact W Q K.flip u
      _ = _ := hBand

/-- Exact native real-radius trace with the printed angular normalization. -/
theorem eq14_actual_real_radius_spatial_trace {d : ℕ} {I : Type*}
    (F A : Set (PhysicalSpace d)) {R : ℝ} (hR : 0 ≤ R)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ)
    (he :
      let G := (eq10PhysicalSynthesis d).operator
        (volume.restrict (eq10CycleBand F)) (volume.restrict (R • A))
      ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    Summable ell ∧ (∑' i, ell i) =
      (volume.real A * volume.real F / (2 * Real.pi)^d) * R^d := by
  obtain ⟨hSum, hExact⟩ := eq14_actual_physical_spatial_trace F (R • A) u ell he
  exact ⟨hSum, hExact.trans (eq10CycleBand_dilatedHaarProduct A F hR)⟩

end C181Broader
