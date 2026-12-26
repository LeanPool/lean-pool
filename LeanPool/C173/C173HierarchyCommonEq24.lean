/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyShiftedLegMoments
public import LeanPool.C173.C173HierarchyPolynomialReadback
import Mathlib.Tactic.Ring

/-! Eq. (24) on both actual regular-graph conditional kernels with one
explicit common interpolation polynomial and the exact global correction. -/

@[expose] public section
noncomputable section
open Matrix Filter MeasureTheory ProbabilityTheory Set Polynomial
open scoped NNReal BigOperators

namespace C173.Hierarchy
open Pathwise
open RootDensity (harmonicGraphMatrix)

variable {U V Ω Ω' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The actual regular pair's shared covariance polynomial at specified
dates and transformed flags. No matching spectra are assumed. -/
def eq24CommonPolynomial (G : SimpleGraph U) [DecidableRel G.Adj]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] (α κ T : ℝ) (d a b : ℕ) (s t : ℝ) : ℝ[X] :=
  Call39.spectralPolynomial (adjacency_hermitian G) (adjacency_hermitian G')
    (hierarchySpectralKernel α κ T d a b s t)

/-- Physical bright component removed from each conditional covariance.
The signed all-ones entry depends on the physical size, not eigenvalue
multiplicity and not which graph in a common-size pair was chosen. -/
def eq24BrightCorrection (α T : ℝ) (N a b : ℕ) (s t : ℝ) : ℝ :=
  -((α ^ a * (α ^ b * ((T/α) * Real.exp (-α*|t-s|))))/(N : ℝ))

private theorem polynomial_at_node {A : Matrix U U ℝ} {B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Call39.spectralNodes hA hB) :
    (Call39.spectralPolynomial hA hB f).eval x = f x := by
  classical
  unfold Call39.spectralPolynomial
  change evalRingHom x (∑ z ∈ Call39.spectralNodes hA hB, C (f z) *
    ∏ t ∈ (Call39.spectralNodes hA hB).erase z, (X-C t) * C ((z-t)⁻¹)) = f x
  simp only [map_sum, map_mul, map_prod, map_sub]
  simp only [coe_evalRingHom, eval_C, eval_X]
  rw [Finset.sum_eq_single_of_mem x hx]
  · have hprod : (∏ t ∈ (Call39.spectralNodes hA hB).erase x, (x-t) * (x-t)⁻¹) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm)
    rw [hprod, mul_one]
  · intro z _ hzx
    have hmem : x ∈ (Call39.spectralNodes hA hB).erase z := Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩
    rw [Finset.prod_eq_zero hmem (by simp), mul_zero]

variable [Nonempty U]

private theorem common_poly_eval_degree (G : SimpleGraph U) [DecidableRel G.Adj]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    (α κ T : ℝ) (a b : ℕ) (s t : ℝ) :
    (eq24CommonPolynomial G G' α κ T d a b s t).eval (d : ℝ) =
      hierarchySpectralKernel α κ T d a b s t (d : ℝ) := by
  classical
  have he : (d : ℝ) ∈ Set.range (adjacency_hermitian G).eigenvalues := by
    rw [← (adjacency_hermitian G).spectrum_real_eq_range_eigenvalues]
    exact regular_degree_mem_spectrum G hd
  obtain ⟨i, hi⟩ := he
  apply polynomial_at_node
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)

private theorem dark_entry_eq_polynomial {d : ℕ} (G : SimpleGraph U) [DecidableRel G.Adj]
    (hd : G.IsRegularOfDegree d) {α κ T : ℝ} {a b : ℕ} {s t : ℝ}
    (p : ℝ[X])
    (hA : Polynomial.aeval (G.adjMatrix ℝ) p =
      (adjacency_hermitian G).cfc (hierarchySpectralKernel α κ T d a b s t))
    (hD : p.eval (d : ℝ) = hierarchySpectralKernel α κ T d a b s t (d : ℝ))
    (i j : U) :
    (hierarchyDark U * (adjacency_hermitian G).cfc (hierarchySpectralKernel α κ T d a b s t) *
      (hierarchyDark U).transpose) i j =
      (Polynomial.aeval (G.adjMatrix ℝ) p) i j + eq24BrightCorrection α T (Fintype.card U) a
        b s t := by
  rw [← hA, dark_mul_polynomial_mul_dark G hd, Matrix.sub_apply, Matrix.smul_apply, hD]
  simp only [hierarchyBright, smul_eq_mul, hierarchySpectralKernel, hierarchyRate, sub_self,
    mul_zero, add_zero, eq24BrightCorrection, div_eq_mul_inv, sub_eq_add_neg, neg_mul]

variable [Nonempty V]

/-- Exact actual moments of both conditional leg collections at the
original dates, with one coefficient polynomial and one bright correction.
No supplied moment, interpolation identity, or coefficient readback. -/
theorem native_eq24_common_polynomial_moments
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) {L : Type}
    (a : L → ℕ) (i : L → U) (i' : L → V) (t : L → Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    let μ' := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
    let F := eq24Legs (harmonicGraphMatrix G α κ) a i t
    let F' := eq24Legs (harmonicGraphMatrix G' α κ) a i' t
    let m := fun l ↦ α ^ (a l) * (y (t l)/(Fintype.card U : ℝ))
    let p := fun l r ↦ eq24CommonPolynomial G G' α κ T d (a l) (a r) (t l).val (t r).val
    let j := fun l r ↦ eq24BrightCorrection α T (Fintype.card U) (a l) (a r) (t l).val (t r).val
    ((∀ l, (∫ x, F x l ∂μ) = m l) ∧
      (∀ l r, cov[fun x ↦ F x l, fun x ↦ F x r; μ] =
        (Polynomial.aeval (G.adjMatrix ℝ) (p l r)) (i l) (i r) + j l r)) ∧
    ((∀ l, (∫ x, F' x l ∂μ') = m l) ∧
      (∀ l r, cov[fun x ↦ F' x l, fun x ↦ F' x r; μ'] =
        (Polynomial.aeval (G'.adjMatrix ℝ) (p l r)) (i' l) (i' r) + j l r)) := by
  obtain ⟨hMR, hCR⟩ := native_eq24_shifted_leg_moments G hd hα hκ hT R hiR hH y a i t
  obtain ⟨hMS, hCS⟩ := native_eq24_shifted_leg_moments G' hd' hα hκ hT S hiS hH y a i' t
  refine ⟨⟨hMR, ?_⟩, ⟨?_, ?_⟩⟩
  · intro l r
    let f := hierarchySpectralKernel α κ T d (a l) (a r) (t l).val (t r).val
    let p := eq24CommonPolynomial G G' α κ T d (a l) (a r) (t l).val (t r).val
    have hP : Polynomial.aeval (G.adjMatrix ℝ) p = (adjacency_hermitian G).cfc f :=
      (Call39.common_spectralPolynomial (adjacency_hermitian G) (adjacency_hermitian G') f).1
    have hD := common_poly_eval_degree G G' hd α κ T (a l) (a r) (t l).val (t r).val
    exact (hCR l r).trans (dark_entry_eq_polynomial G hd p hP hD (i l) (i r))
  · intro l
    rw [hSize]
    exact hMS l
  · intro l r
    rw [hSize]
    let f := hierarchySpectralKernel α κ T d (a l) (a r) (t l).val (t r).val
    let p := eq24CommonPolynomial G G' α κ T d (a l) (a r) (t l).val (t r).val
    have hP : Polynomial.aeval (G'.adjMatrix ℝ) p = (adjacency_hermitian G').cfc f :=
      (Call39.common_spectralPolynomial (adjacency_hermitian G) (adjacency_hermitian G') f).2
    have hD := common_poly_eval_degree G G' hd α κ T (a l) (a r) (t l).val (t r).val
    exact (hCS l r).trans (dark_entry_eq_polynomial G' hd' p hP hD (i' l) (i' r))

end C173.Hierarchy
