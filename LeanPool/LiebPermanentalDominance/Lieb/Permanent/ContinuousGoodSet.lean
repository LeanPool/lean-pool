/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ComplexWick
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.CauchyInterlacing
public import LeanPool.LiebPermanentalDominance.Lieb.Assembly.HeavyLightSplit
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Continuous-threshold Good-Set bounds and prefix tail lemmas

This file supplies the sharp permanent lower bounds and tail lemmas used by the explicit
finite-order dominance theorems in `paper/paper.tex`.

## Main statements

* `sum_upperTail_le_of_weight`: the weighted Loewner upper-tail spectral bound
  `∑_{α_j > M₀} (α_j - M₀) ≤ (1 + θ⁻¹) |Gᶜ| + (1 + θ)² ‖A[G,G] - I‖_F² / (4 (M₀ - 1 - θ))`.
* `log_permanent_ge_continuousGoodSet` and its rational specialization
  `log_permanent_ge_continuousGoodSet_0423` with `continuousGoodSet_0423_constants`.
* `log_permanent_ge_smoothGoodSet`.
* `goodSet_engine_disj`, `log_permanent_ge_lower_tail_0431`, `log_permanent_ge_frob_0431`,
  `log_permanent_ge_mid_range_0431`.
* `unified_prefix_sqrt_sum_le_0423` and
  `unified_prefix_sqrt_sum_le_0431`, with Gram-factor
  forms `*_of_gram`.
* `exists_gram_of_rank_le`, `layerCake_light_tail_le_0431`.

## Implementation notes

The continuous thresholds are integrated against `L(t) = log per((1 - t) I + t A)` with a
mean-value comparison that allows finitely many kinks. For the smooth Good-Set bound the cut `ε`
depends on `t` through an explicit quintic, so the integrand is a single polynomial whose
admissibility is certified by Bernstein expansions. The tail piece for `v ∈ [1/4, 3]` uses
a degree-7 polynomial majorant certified the same way.
-/

public section

namespace Lieb

section CgsPartUpperTail

open Finset Matrix Set
open scoped ComplexOrder

section CgsSpectral

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem cgsStar_mulVec_dotProduct_mulVec (M : Matrix ι κ ℂ) (A : Matrix ι ι ℂ)
    (y : κ → ℂ) :
    star (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) = star y ⬝ᵥ ((Mᴴ * A * M) *ᵥ y) := by
  simp only [← mulVec_mulVec, star_mulVec, dotProduct_mulVec]

omit [DecidableEq ι] in
private theorem cgsRe_star_dotProduct_self (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem cgsReQuadForm_diagonal (d : ι → ℝ) (w : ι → ℂ) :
    reQuadForm (diagonal fun i => (d i : ℂ)) w = ∑ i, d i * ‖w i‖ ^ 2 := by
  simp only [reQuadForm, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (w i) * ((d i : ℂ) * w i) = ((d i * ‖w i‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.star_def, mul_left_comm, Complex.conj_mul']; push_cast; ring, Complex.ofReal_re]

omit [DecidableEq ι] in
private theorem cgsSum_norm_sq_mulVec_of_isometry (M : Matrix ι κ ℂ) (hM : Mᴴ * M = 1)
    (y : κ → ℂ) : ∑ i, ‖(M *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  classical
  have h := cgsStar_mulVec_dotProduct_mulVec M 1 y
  rw [one_mulVec, Matrix.mul_one, hM, one_mulVec] at h
  rw [← cgsRe_star_dotProduct_self, ← cgsRe_star_dotProduct_self, h]

/-- The unitary matrix of eigenvectors, as a plain matrix. -/
private noncomputable abbrev cgsU {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ)

private theorem cgsU_mul_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    cgsU hA * (cgsU hA)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

private theorem cgsConjTranspose_mul_U {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (cgsU hA)ᴴ * cgsU hA = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

private theorem cgsEq_U_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = cgsU hA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (cgsU hA)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]

private theorem cgsReQuadForm_eq_sum {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    reQuadForm A x = ∑ i, hA.eigenvalues i * ‖((cgsU hA)ᴴ *ᵥ x) i‖ ^ 2 := by
  rw [← cgsReQuadForm_diagonal, reQuadForm, reQuadForm, cgsStar_mulVec_dotProduct_mulVec,
    conjTranspose_conjTranspose, ← cgsEq_U_mul]

private theorem cgsSum_norm_sq_coord {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    ∑ i, ‖((cgsU hA)ᴴ *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  cgsSum_norm_sq_mulVec_of_isometry _
    (by rw [conjTranspose_conjTranspose, cgsU_mul_conjTranspose]) x

/-- Zero extension from the coordinates in `G` to all of `ι`, as a matrix. -/
private noncomputable def cgsExtMat (G : Finset ι) : Matrix ι G ℂ :=
  (1 : Matrix ι ι ℂ).submatrix id Subtype.val

private theorem cgsExtMat_conjTranspose_mul_mul (G : Finset ι) (A : Matrix ι ι ℂ) :
    (cgsExtMat G)ᴴ * A * cgsExtMat G = A.submatrix Subtype.val Subtype.val := by
  rw [cgsExtMat, conjTranspose_submatrix, conjTranspose_one, Matrix.mul_assoc]
  ext g h
  simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply]
  simp

private theorem cgsExtMat_conjTranspose_mul_self (G : Finset ι) :
    (cgsExtMat G)ᴴ * cgsExtMat G = 1 := by
  have h := cgsExtMat_conjTranspose_mul_mul G 1
  rw [Matrix.mul_one] at h
  rw [h, submatrix_one _ Subtype.val_injective]

private theorem cgsReQuadForm_extMat (G : Finset ι) (A : Matrix ι ι ℂ) (y : G → ℂ) :
    reQuadForm A (cgsExtMat G *ᵥ y) = reQuadForm (A.submatrix Subtype.val Subtype.val) y := by
  rw [reQuadForm, reQuadForm, cgsStar_mulVec_dotProduct_mulVec, cgsExtMat_conjTranspose_mul_mul]

private theorem cgsSum_norm_sq_extMat (G : Finset ι) (y : G → ℂ) :
    ∑ i, ‖(cgsExtMat G *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 :=
  cgsSum_norm_sq_mulVec_of_isometry _ (cgsExtMat_conjTranspose_mul_self G) y

omit [Fintype ι] in
private theorem cgsExtMat_mulVec_apply (G : Finset ι) (y : G → ℂ) (i : ι) :
    (cgsExtMat G *ᵥ y) i = if h : i ∈ G then y ⟨i, h⟩ else 0 := by
  simp only [cgsExtMat, mulVec, dotProduct, submatrix_apply, id, Matrix.one_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩]
    · simp
    · intro g hg
      have : i ≠ g := fun e => hg (Subtype.ext e.symm)
      simp [this]
  · refine Finset.sum_eq_zero fun g _ => ?_
    have : i ≠ g := fun e => h (e ▸ g.property)
    simp [this]

private theorem cgsExtMat_conjTranspose_mulVec_apply (G : Finset ι) (x : ι → ℂ) (g : G) :
    ((cgsExtMat G)ᴴ *ᵥ x) g = x g := by
  rw [cgsExtMat, conjTranspose_submatrix, conjTranspose_one]
  simp [mulVec, dotProduct, Matrix.one_apply]

private theorem cgsExtMat_add_extMat_compl (G : Finset ι) (x : ι → ℂ) :
    cgsExtMat G *ᵥ ((cgsExtMat G)ᴴ *ᵥ x) + cgsExtMat Gᶜ *ᵥ ((cgsExtMat Gᶜ)ᴴ *ᵥ x) = x := by
  funext i
  simp only [Pi.add_apply, cgsExtMat_mulVec_apply, cgsExtMat_conjTranspose_mulVec_apply]
  by_cases h : i ∈ G
  · simp [h]
  · simp [h]

private theorem cgsSum_norm_sq_split (G : Finset ι) (x : ι → ℂ) :
    ∑ i, ‖x i‖ ^ 2 =
      ∑ g, ‖((cgsExtMat G)ᴴ *ᵥ x) g‖ ^ 2 + ∑ s, ‖((cgsExtMat Gᶜ)ᴴ *ᵥ x) s‖ ^ 2 := by
  simp only [cgsExtMat_conjTranspose_mulVec_apply]
  rw [Finset.sum_coe_sort G (fun i => ‖x i‖ ^ 2), Finset.sum_coe_sort Gᶜ (fun i => ‖x i‖ ^ 2),
    Finset.sum_add_sum_compl]

omit [DecidableEq ι] in
/-- The weighted Loewner block bound `A ≼ (1 + θ) A[G,G] ⊕ (1 + θ⁻¹) A[Gᶜ,Gᶜ]`, in
quadratic-form form. -/
private theorem cgsReQuadForm_add_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {θ : ℝ} (hθ : 0 < θ)
    (a b : ι → ℂ) :
    reQuadForm A (a + b) ≤ (1 + θ) * reQuadForm A a + (1 + θ⁻¹) * reQuadForm A b := by
  have h0 : 0 ≤ reQuadForm A ((θ : ℂ) • a - b) := hA.re_dotProduct_nonneg _
  have hid : θ * reQuadForm A (a + b) + reQuadForm A ((θ : ℂ) • a - b) =
      θ * (1 + θ) * reQuadForm A a + (1 + θ) * reQuadForm A b := by
    simp only [reQuadForm, star_add, star_sub, star_smul, mulVec_add, mulVec_sub, mulVec_smul,
      add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring
  have hq : θ * reQuadForm A (a + b) ≤
      θ * ((1 + θ) * reQuadForm A a + (1 + θ⁻¹) * reQuadForm A b) := by
    have : θ * ((1 + θ) * reQuadForm A a + (1 + θ⁻¹) * reQuadForm A b) =
        θ * (1 + θ) * reQuadForm A a + (1 + θ) * reQuadForm A b := by
      field_simp
      ring
    linarith
  exact le_of_mul_le_mul_left hq hθ

private theorem cgsSum_norm_sq_single (j : ι) :
    ∑ i, ‖(Pi.single j (1 : ℂ) : ι → ℂ) i‖ ^ 2 = 1 := by
  rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
  simp

private theorem cgsConjTranspose_U_mulVec_U_mulVec_single {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (j : ι) :
    (cgsU hA)ᴴ *ᵥ (cgsU hA *ᵥ Pi.single j 1) = Pi.single j 1 := by
  rw [mulVec_mulVec, cgsConjTranspose_mul_U, one_mulVec]

private theorem cgsReQuadForm_U_mulVec_single {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    reQuadForm A (cgsU hA *ᵥ Pi.single j 1) = hA.eigenvalues j := by
  rw [cgsReQuadForm_eq_sum hA, cgsConjTranspose_U_mulVec_U_mulVec_single,
    Fintype.sum_eq_single j (fun i hi => by simp [hi])]
  simp

private theorem cgsSum_norm_sq_U_mulVec_single {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    ∑ i, ‖(cgsU hA *ᵥ Pi.single j 1) i‖ ^ 2 = 1 := by
  rw [← cgsSum_norm_sq_coord hA, cgsConjTranspose_U_mulVec_U_mulVec_single,
    cgsSum_norm_sq_single]

private theorem cgsSum_norm_sq_dotProduct_U_mulVec_single {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (x : ι → ℂ) :
    ∑ j, ‖star x ⬝ᵥ (cgsU hA *ᵥ Pi.single j 1)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [← cgsSum_norm_sq_coord hA x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_mulVec, dotProduct_single, mul_one, ← conjTranspose_conjTranspose (cgsU hA),
    ← star_mulVec, conjTranspose_conjTranspose, Pi.star_apply, norm_star]

private theorem cgsCoord_eq_star_dotProduct {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (y : ι → ℂ) (i : ι) :
    ((cgsU hA)ᴴ *ᵥ y) i = star (cgsU hA *ᵥ Pi.single i 1) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp [single_dotProduct]

private theorem cgsSum_reQuadForm_sub_le_sum_max {B : Matrix κ κ ℂ} (hB : B.IsHermitian)
    (c M₀ : ℝ) {J : Type*} (s : Finset J) (y : J → κ → ℂ)
    (hbessel : ∀ z : κ → ℂ, ∑ j ∈ s, ‖star z ⬝ᵥ y j‖ ^ 2 ≤ ∑ a, ‖z a‖ ^ 2) :
    ∑ j ∈ s, (c * reQuadForm B (y j) - M₀ * ∑ a, ‖y j a‖ ^ 2) ≤
      ∑ i, max (c * hB.eigenvalues i - M₀) 0 := by
  have key : ∀ j, c * reQuadForm B (y j) - M₀ * ∑ a, ‖y j a‖ ^ 2 ≤
      ∑ i, max (c * hB.eigenvalues i - M₀) 0 * ‖((cgsU hB)ᴴ *ᵥ y j) i‖ ^ 2 := by
    intro j
    rw [cgsReQuadForm_eq_sum hB, ← cgsSum_norm_sq_coord hB (y j), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hcol : ∀ i, ∑ j ∈ s, ‖((cgsU hB)ᴴ *ᵥ y j) i‖ ^ 2 ≤ 1 := by
    intro i
    simp_rw [cgsCoord_eq_star_dotProduct hB]
    exact (hbessel _).trans (cgsSum_norm_sq_U_mulVec_single hB i).le
  calc ∑ j ∈ s, (c * reQuadForm B (y j) - M₀ * ∑ a, ‖y j a‖ ^ 2)
      ≤ ∑ j ∈ s, ∑ i, max (c * hB.eigenvalues i - M₀) 0 * ‖((cgsU hB)ᴴ *ᵥ y j) i‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => key j
    _ = ∑ i, max (c * hB.eigenvalues i - M₀) 0 * ∑ j ∈ s, ‖((cgsU hB)ᴴ *ᵥ y j) i‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i, max (c * hB.eigenvalues i - M₀) 0 * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcol i) (le_max_right _ _)
    _ = _ := by simp

private theorem cgsBessel_restrict {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (G : Finset ι)
    (s : Finset ι) (z : G → ℂ) :
    ∑ j ∈ s, ‖star z ⬝ᵥ ((cgsExtMat G)ᴴ *ᵥ (cgsU hA *ᵥ Pi.single j 1))‖ ^ 2 ≤
      ∑ a, ‖z a‖ ^ 2 := by
  have hrw : ∀ w : ι → ℂ, star z ⬝ᵥ ((cgsExtMat G)ᴴ *ᵥ w) = star (cgsExtMat G *ᵥ z) ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec, star_mulVec]
  simp_rw [hrw]
  calc _ ≤ ∑ j, ‖star (cgsExtMat G *ᵥ z) ⬝ᵥ (cgsU hA *ᵥ Pi.single j 1)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = _ := by rw [cgsSum_norm_sq_dotProduct_U_mulVec_single, cgsSum_norm_sq_extMat]

private theorem cgsMax_mul_sub_le (β θ M₀ : ℝ) (hD : 1 + θ < M₀) :
    max ((1 + θ) * β - M₀) 0 ≤ (1 + θ) ^ 2 * (β - 1) ^ 2 / (4 * (M₀ - 1 - θ)) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total ((1 + θ) * β - M₀) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    positivity
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ((1 + θ) * (β - 1) - 2 * (M₀ - 1 - θ))]

/-- **Upper-tail spectral bound with weight `θ`**. For a positive semidefinite
correlation matrix `A`, any `G`, any `θ > 0` and any `M₀ > 1 + θ`,
`∑_{α_j > M₀} (α_j - M₀) ≤ (1 + θ⁻¹) |Gᶜ| + (1 + θ)² ‖A[G, G] - I‖_F² / (4 (M₀ - 1 - θ))`. -/
theorem sum_upperTail_le_of_weight {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (G : Finset ι) {θ M₀ : ℝ} (hθ : 0 < θ) (hM₀ : 1 + θ < M₀) :
    ∑ i, (if M₀ < hA.1.eigenvalues i then hA.1.eigenvalues i - M₀ else 0) ≤
      (1 + θ⁻¹) * (Gᶜ.card : ℝ) + (1 + θ) ^ 2 * frobOffDiagSq A G / (4 * (M₀ - 1 - θ)) := by
  set hH := hA.1
  set u : ι → ι → ℂ := fun j => cgsU hH *ᵥ Pi.single j 1
  set J := Finset.univ.filter fun i => M₀ < hH.eigenvalues i
  set yG : ι → G → ℂ := fun j => (cgsExtMat G)ᴴ *ᵥ u j
  set yS : ι → (Gᶜ : Finset ι) → ℂ := fun j => (cgsExtMat Gᶜ)ᴴ *ᵥ u j
  set AG := A.submatrix (Subtype.val : G → ι) Subtype.val
  set AS := A.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι) Subtype.val
  have hj : ∀ j, hH.eigenvalues j - M₀ ≤
      ((1 + θ) * reQuadForm AG (yG j) - M₀ * ∑ g, ‖yG j g‖ ^ 2) +
        ((1 + θ⁻¹) * reQuadForm AS (yS j) - M₀ * ∑ s, ‖yS j s‖ ^ 2) := by
    intro j
    have h1 := cgsReQuadForm_add_le hA hθ (cgsExtMat G *ᵥ yG j) (cgsExtMat Gᶜ *ᵥ yS j)
    rw [cgsExtMat_add_extMat_compl, cgsReQuadForm_extMat, cgsReQuadForm_extMat,
      cgsReQuadForm_U_mulVec_single] at h1
    have h2 := cgsSum_norm_sq_split G (u j)
    rw [cgsSum_norm_sq_U_mulVec_single] at h2
    have h3 : M₀ * 1 = M₀ * ∑ g, ‖yG j g‖ ^ 2 + M₀ * ∑ s, ‖yS j s‖ ^ 2 := by
      rw [h2]; ring
    linarith
  have hG := cgsSum_reQuadForm_sub_le_sum_max (hH.submatrix (Subtype.val : G → ι)) (1 + θ) M₀
    J yG (cgsBessel_restrict hH G J)
  have hS := cgsSum_reQuadForm_sub_le_sum_max
    (hH.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι)) (1 + θ⁻¹) M₀ J yS
    (cgsBessel_restrict hH Gᶜ J)
  have hG' : ∑ g, max ((1 + θ) * (hH.submatrix (Subtype.val : G → ι)).eigenvalues g - M₀) 0 ≤
      (1 + θ) ^ 2 * frobOffDiagSq A G / (4 * (M₀ - 1 - θ)) := by
    rw [← sum_sq_eigenvalues_submatrix_sub_one hH hdiag G, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun g _ => cgsMax_mul_sub_le _ _ _ hM₀
  have hS' : ∑ s, max ((1 + θ⁻¹) *
      (hH.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι)).eigenvalues s - M₀) 0 ≤
      (1 + θ⁻¹) * (Gᶜ.card : ℝ) := by
    set hHS := hH.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι)
    have hnn : ∀ s, 0 ≤ hHS.eigenvalues s := fun s => (hA.submatrix _).eigenvalues_nonneg s
    have htr : ∑ s, hHS.eigenvalues s = (Gᶜ.card : ℝ) := by
      have h := hHS.trace_eq_sum_eigenvalues
      have h' : AS.trace = ((Gᶜ.card : ℕ) : ℂ) := by
        simp only [AS, trace, diag_apply, submatrix_apply, hdiag, Finset.sum_const,
          Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
      rw [h'] at h
      have := congrArg Complex.re h
      simpa [Complex.re_sum] using this.symm
    have hc : 0 ≤ 1 + θ⁻¹ := by positivity
    have hM0 : 0 ≤ M₀ := by linarith
    calc _ ≤ ∑ s, (1 + θ⁻¹) * hHS.eigenvalues s :=
          Finset.sum_le_sum fun s _ => max_le (by nlinarith [hnn s])
            (mul_nonneg hc (hnn s))
      _ = _ := by rw [← Finset.mul_sum, htr]
  rw [← Finset.sum_filter]
  calc ∑ j ∈ J, (hH.eigenvalues j - M₀)
      ≤ ∑ j ∈ J, (((1 + θ) * reQuadForm AG (yG j) - M₀ * ∑ g, ‖yG j g‖ ^ 2) +
        ((1 + θ⁻¹) * reQuadForm AS (yS j) - M₀ * ∑ s, ‖yS j s‖ ^ 2)) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (hG.trans hG') (hS.trans hS')
    _ = _ := add_comm _ _

end CgsSpectral


/-! ### Calculus helpers -/

section CgsCalculus

/-- Mean-value comparison: if `g' ≤ f'` on `(a, b)`, then `g b - g a ≤ f b - f a`. -/
private theorem cgsSub_le_sub_of_hasDerivAt {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Ioo a b, g' t ≤ f' t) : g b - g a ≤ f b - f a := by
  have hmono : MonotoneOn (fun t => f t - g t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hf.sub hg)
    · rw [interior_Icc]
      intro t ht
      exact ((hf' t ht).sub (hg' t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hf' t ht).sub (hg' t ht)).deriv]
      linarith [hle t ht]
  have := hmono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only at this
  linarith

/-- Mean-value comparison allowing finitely many exceptional points for `g`. -/
private theorem cgsSub_le_sub_of_hasDerivAt_off {f g f' g' : ℝ → ℝ} (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) →
      (∀ t ∈ Ioo a b, t ∉ S → HasDerivAt g (g' t) t) →
      (∀ t ∈ Ioo a b, t ∉ S → g' t ≤ f' t) → g b - g a ≤ f b - f a := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab hf hg hf' hg' hle
    exact cgsSub_le_sub_of_hasDerivAt hab hf hg hf' (fun t ht => hg' t ht (by simp))
      (fun t ht => hle t ht (by simp))
  | insert s S _ ih =>
    intro a b hab hf hg hf' hg' hle
    by_cases hs : s ∈ Ioo a b
    · have h1 := ih (a := a) (b := s) hs.1.le (hf.mono (Icc_subset_Icc le_rfl hs.2.le))
        (hg.mono (Icc_subset_Icc le_rfl hs.2.le))
        (fun t ht => hf' t ⟨ht.1, ht.2.trans hs.2⟩)
        (fun t ht htS => hg' t ⟨ht.1, ht.2.trans hs.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨ht.2.ne, htS⟩))
        (fun t ht htS => hle t ⟨ht.1, ht.2.trans hs.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨ht.2.ne, htS⟩))
      have h2 := ih (a := s) (b := b) hs.2.le (hf.mono (Icc_subset_Icc hs.1.le le_rfl))
        (hg.mono (Icc_subset_Icc hs.1.le le_rfl))
        (fun t ht => hf' t ⟨hs.1.trans ht.1, ht.2⟩)
        (fun t ht htS => hg' t ⟨hs.1.trans ht.1, ht.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨ht.1.ne', htS⟩))
        (fun t ht htS => hle t ⟨hs.1.trans ht.1, ht.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨ht.1.ne', htS⟩))
      linarith
    · have hns : ∀ t ∈ Ioo a b, t ∉ S → t ∉ insert s S := fun t ht htS => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hs (h ▸ ht), htS⟩
      exact ih hab hf hg hf' (fun t ht htS => hg' t ht (hns t ht htS))
        (fun t ht htS => hle t ht (hns t ht htS))

private theorem cgsLe_of_deriv_nonneg {L L' : ℝ → ℝ} (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : L a ≤ L b := by
  have := cgsSub_le_sub_of_hasDerivAt (g := fun _ => (0 : ℝ)) (g' := fun _ => 0) hab
    (hcont.mono (Icc_subset_Icc ha hb)) continuousOn_const
    (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t _ => hasDerivAt_const t 0)
    (fun t ht => hnonneg t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  linarith

/-- Integration of a finite family of functions with finitely many kinks against `L`. -/
private theorem cgsIntegrate {ι : Type*} (s : Finset ι) (τ : ι → ℝ) (F f : ι → ℝ → ℝ)
    {L L' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1) (hL0 : L 0 = 0)
    (hcont : ContinuousOn L (Icc 0 1)) (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t) (hF0 : ∀ j ∈ s, F j 0 = 0)
    (hFcont : ∀ j ∈ s, ContinuousOn (F j) (Icc 0 t₀))
    (hFderiv : ∀ j ∈ s, ∀ t ∈ Ioo 0 t₀, t ≠ τ j → HasDerivAt (F j) (f j t) t)
    (hbound : ∀ t ∈ Ioo 0 t₀, (∀ j ∈ s, t ≠ τ j) → ∑ j ∈ s, f j t ≤ L' t) :
    ∑ j ∈ s, F j t₀ ≤ L 1 := by
  have hnot : ∀ t, t ∉ s.image τ → ∀ j ∈ s, t ≠ τ j := fun t ht j hj h =>
    ht (Finset.mem_image.2 ⟨j, hj, h.symm⟩)
  have hcmp := cgsSub_le_sub_of_hasDerivAt_off (f := L) (g := fun t => ∑ j ∈ s, F j t)
    (f' := L') (g' := fun t => ∑ j ∈ s, f j t) (s.image τ) ht₀
    (hcont.mono (Icc_subset_Icc le_rfl ht₀1)) (continuousOn_finsetSum _ hFcont)
    (fun t ht => hderiv t ⟨ht.1, lt_of_lt_of_le ht.2 ht₀1⟩)
    (fun t ht htS => HasDerivAt.fun_sum fun j hj => hFderiv j hj t ht (hnot t htS j hj))
    (fun t ht htS => hbound t ht (hnot t htS))
  have h0 : ∑ j ∈ s, F j 0 = 0 := Finset.sum_eq_zero hF0
  have hmono := cgsLe_of_deriv_nonneg hcont hderiv hnonneg ht₀ ht₀1 le_rfl
  simp only [h0] at hcmp
  linarith

/-- Clamping an antiderivative at a threshold `τ`. -/
private theorem cgsClamp {B B' : ℝ → ℝ} {τ t₀ : ℝ} (hτ : 0 < τ) (hτt : τ ≤ t₀) (ht₀ : t₀ < 1)
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt B (B' t) t) :
    (fun t => B (max t τ) - B τ) 0 = 0 ∧
      ContinuousOn (fun t => B (max t τ) - B τ) (Icc 0 t₀) ∧
      ∀ t ∈ Ioo 0 t₀, t ≠ τ →
        HasDerivAt (fun t => B (max t τ) - B τ) (if τ < t then B' t else 0) t := by
  refine ⟨by simp [max_eq_right hτ.le], ?_, ?_⟩
  · refine ContinuousOn.sub ?_ continuousOn_const
    intro t ht
    have hm : max t τ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hτ (le_max_right _ _), max_lt (by linarith [ht.2]) (by linarith)⟩
    have hc : ContinuousAt (fun x => B (max x τ)) t :=
      ContinuousAt.comp (g := B) (f := fun x => max x τ) (hB _ hm).continuousAt
        (continuous_id.max continuous_const).continuousAt
    exact hc.continuousWithinAt
  · intro t ht htτ
    rcases lt_or_gt_of_ne htτ with h | h
    · simp only [not_lt.2 h.le, ↓reduceIte]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds h] with x hx
      simp [max_eq_right hx.le]
    · simp only [h, ↓reduceIte]
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      refine ((hB t ht1).sub_const (B τ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h] with x hx
      simp [max_eq_left hx.le]

end CgsCalculus

/-! ### The interpolation path as an input to the Good-Set engine -/

section CgsPath

variable {n : ℕ}

private theorem cgsPathLogPer_zero {A : Matrix (Fin n) (Fin n) ℂ} : pathLogPer A 0 = 0 := by
  simp [pathLogPer, pathMat]

private theorem cgsPathLogPer_one {A : Matrix (Fin n) (Fin n) ℂ} :
    pathLogPer A 1 = Real.log A.permanent.re := by
  simp [pathLogPer, pathMat]

private theorem cgsContinuousOn_pathLogPer {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) : ContinuousOn (pathLogPer A) (Icc 0 1) := by
  have hcont : Continuous fun s : ℝ => (pathMat A s).permanent.re := by
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.permanent, pathMat]
    fun_prop
  refine hcont.continuousOn.log fun s hs => ?_
  exact (lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag hs.1 hs.2)).ne'

private theorem cgsPathLogPer_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    pathLogPer A = fun _ => 0 := by
  funext t
  simp [pathLogPer, Matrix.permanent_isEmpty]

private theorem cgsHasDerivAt_pathLogPer_deriv {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (pathLogPer A) (deriv (pathLogPer A) t) t := by
  intro t ht
  rcases n with _ | n
  · rw [cgsPathLogPer_fin_zero A]
    exact (hasDerivAt_const t (0 : ℝ)).differentiableAt.hasDerivAt
  · exact (hasDerivAt_pathLogPer hA hdiag ht.1 ht.2.le).differentiableAt.hasDerivAt

private theorem cgsDeriv_pathLogPer_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv (pathLogPer A) t := by
  intro t ht
  rcases n with _ | n
  · rw [cgsPathLogPer_fin_zero A]
    simp
  · exact deriv_pathLogPer_nonneg hA hdiag ht.1 ht.2.le

private theorem cgsGoodSet_pathLogPer {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) :
    ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset (Fin n), (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤
          deriv (pathLogPer A) t := by
  intro t ht ε _ hγ
  have ht1 : t < 1 := by linarith [ht.2]
  rcases n with _ | _ | m
  · refine ⟨univ, ?_⟩
    rw [cgsPathLogPer_fin_zero A]
    simp [frobOffDiagSq]
  · refine ⟨univ, ?_⟩
    have h0 := deriv_pathLogPer_nonneg hA hdiag ht.1 ht1.le
    have hF : frobOffDiagSq A univ = 0 := by
      simp [frobOffDiagSq, Fin.eq_zero]
    rw [Finset.compl_univ, Finset.card_empty, hF]
    simpa using h0
  · exact ⟨_, goodSet_deriv_pathLogPer_ge hA hdiag ht.1 ht1 hγ.le⟩

end CgsPath

/-! ### Continuous-threshold upper-tail rate -/

section CgsRate

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- The Good-Set derivative bound at a `t`-dependent threshold `M₀(t) = 1 + θ + K / t²`. -/
private theorem cgsUpperRate (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {L' : ℝ → ℝ}
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset (Fin n), (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤ L' t)
    {t ε θ K b : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε)
    (hγ : 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) (hθ : 0 < θ) (hK : 0 < K)
    (hb : b ≤ (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2)
    (hKb : ε * θ / (1 + θ) * (1 + θ) ^ 2 ≤ 4 * K * b) :
    ε * θ / (1 + θ) / t * ∑ j, (if 1 + θ + K / t ^ 2 < hA.isHermitian.eigenvalues j then
      hA.isHermitian.eigenvalues j - (1 + θ + K / t ^ 2) else 0) ≤ L' t := by
  obtain ⟨G, hG⟩ := hgood t ht ε hε hγ
  set γ := (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)
  have ht0 := ht.1
  have hKt : 0 < K / t ^ 2 := by positivity
  have hT := sum_upperTail_le_of_weight hA hdiag G hθ (M₀ := 1 + θ + K / t ^ 2) (by linarith)
  have hsub : 1 + θ + K / t ^ 2 - 1 - θ = K / t ^ 2 := by ring
  rw [hsub] at hT
  set T := ∑ j, (if 1 + θ + K / t ^ 2 < hA.isHermitian.eigenvalues j then
      hA.isHermitian.eigenvalues j - (1 + θ + K / t ^ 2) else 0)
  set X : ℝ := (Gᶜ.card : ℝ)
  set Y := frobOffDiagSq A G
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := frobOffDiagSq_nonneg A G
  set a := ε * θ / (1 + θ)
  have ha : 0 ≤ a := by positivity
  have e1 : a / t * ((1 + θ⁻¹) * X) = ε / t * X := by
    simp only [a]
    field_simp
    ring
  have e2 : a / t * ((1 + θ) ^ 2 * Y / (4 * (K / t ^ 2))) =
      t * (a * (1 + θ) ^ 2 / (4 * K)) * Y := by
    field_simp
  have e3 : a * (1 + θ) ^ 2 / (4 * K) ≤ (1 - t) * γ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e4 : t * (a * (1 + θ) ^ 2 / (4 * K)) * Y ≤ t * (1 - t) * γ ^ 2 * Y := by
    have := mul_le_mul_of_nonneg_left e3 ht0.le
    nlinarith
  calc a / t * T ≤ a / t * ((1 + θ⁻¹) * X + (1 + θ) ^ 2 * Y / (4 * (K / t ^ 2))) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = ε / t * X + t * (a * (1 + θ) ^ 2 / (4 * K)) * Y := by rw [mul_add, e1, e2]
    _ ≤ ε / t * X + t * (1 - t) * γ ^ 2 * Y := by linarith
    _ ≤ L' t := hG

/-- Generic integration of the threshold family. -/
private theorem cgsThreshold (hA : A.PosSemidef)
    {L L' : ℝ → ℝ} (hL0 : L 0 = 0) (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t) {t₀ K θ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1)
    (hK : 0 < K) (W : ℝ → ℝ) (hW : ∀ t ∈ Ioo 0 t₀, 0 ≤ W t)
    (hrate : ∀ t ∈ Ioo 0 t₀, W t * ∑ j, (if 1 + θ + K / t ^ 2 < hA.isHermitian.eigenvalues j
      then hA.isHermitian.eigenvalues j - (1 + θ + K / t ^ 2) else 0) ≤ L' t)
    (s : Finset (Fin n)) (hs : ∀ j ∈ s, K / t₀ ^ 2 < hA.isHermitian.eigenvalues j - 1 - θ)
    (B B' : Fin n → ℝ → ℝ) (hB : ∀ j ∈ s, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (B j) (B' j t) t)
    (hB'le : ∀ j ∈ s, ∀ t ∈ Ioo 0 t₀, K / t ^ 2 < hA.isHermitian.eigenvalues j - 1 - θ →
      B' j t ≤ W t * (hA.isHermitian.eigenvalues j - 1 - θ - K / t ^ 2)) :
    ∑ j ∈ s, (B j t₀ - B j (Real.sqrt (K / (hA.isHermitian.eigenvalues j - 1 - θ)))) ≤ L 1 := by
  set α := hA.isHermitian.eigenvalues
  set τ : Fin n → ℝ := fun j => Real.sqrt (K / (α j - 1 - θ))
  have hApos : ∀ j ∈ s, 0 < α j - 1 - θ := fun j hj =>
    lt_trans (by positivity) (hs j hj)
  have hτpos : ∀ j ∈ s, 0 < τ j := fun j hj => Real.sqrt_pos.2 (div_pos hK (hApos j hj))
  have hτlt : ∀ j ∈ s, ∀ t, 0 < t → (τ j < t ↔ K / t ^ 2 < α j - 1 - θ) := by
    intro j hj t ht
    rw [Real.sqrt_lt' ht, div_lt_iff₀ (hApos j hj), div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have hτt₀ : ∀ j ∈ s, τ j ≤ t₀ := fun j hj => ((hτlt j hj t₀ ht₀).2 (hs j hj)).le
  have hcl := fun j (hj : j ∈ s) => cgsClamp (B := B j) (B' := B' j) (hτpos j hj) (hτt₀ j hj)
    ht₀1 (hB j hj)
  have h := cgsIntegrate s τ (fun j t => B j (max t (τ j)) - B j (τ j))
    (fun j t => if τ j < t then B' j t else 0) ht₀.le ht₀1.le hL0 hcont hderiv hnonneg
    (fun j hj => (hcl j hj).1) (fun j hj => (hcl j hj).2.1) (fun j hj => (hcl j hj).2.2)
    (fun t ht _ => by
      refine le_trans ?_ (hrate t ht)
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun j _ _ => ?_)
      · change (if τ j < t then B' j t else 0) ≤
          W t * (if 1 + θ + K / t ^ 2 < α j then α j - (1 + θ + K / t ^ 2) else 0)
        by_cases h : τ j < t
        · have h' := (hτlt j hj t ht.1).1 h
          have h'' : 1 + θ + K / t ^ 2 < α j := by linarith
          simp only [h, h'', ↓reduceIte]
          have := hB'le j hj t ht h'
          calc B' j t ≤ W t * (α j - 1 - θ - K / t ^ 2) := this
            _ = _ := by ring
        · simp only [h, ↓reduceIte]
          refine mul_nonneg (hW t ht) ?_
          split_ifs with h2 <;> linarith
      · refine mul_nonneg (hW t ht) ?_
        split_ifs with h2 <;> linarith)
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [τ, max_eq_left (hτt₀ j hj)]

end CgsRate


/-! ### Continuous-threshold and smooth-`ε(t)` Good-Set upper-tail bounds -/

section CgsMain

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

private theorem cgsSum_ite_max_eq (P : Fin n → Prop) [DecidablePred P] (g h : Fin n → ℝ)
    (c : ℝ) :
    c * ∑ j, (if P j then g j * max 0 (h j) else 0) =
      ∑ j ∈ univ.filter (fun j => P j ∧ 0 < h j), c * (g j * h j) := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hP : P j <;> by_cases hh : 0 < h j
  · simp [hP, hh, max_eq_right hh.le]
  · simp [hP, hh, max_eq_left (not_lt.1 hh)]
  · simp [hP, hh]
  · simp [hP, hh]

/-- **Continuous-threshold Good-Set upper-tail bound**. For a PSD correlation
matrix `A` with eigenvalues `α_j`, any `θ > 0`, `t₀ ∈ (0, 1/2)` and
`ε ∈ (0, (1 - 2 t₀) / (2 (1 - t₀)))`, with `γ₀ = (1 - t₀)⁻¹ (2 - 2ε - (1 - t₀)⁻¹)`,
`a_θ = ε θ / (1 + θ)` and `K_GS = a_θ (1 + θ)² / (4 (1 - t₀) γ₀²)`,
`(a_θ / 2) ∑_{α_j > 1 + θ + K_GS / t₀²} (α_j - 1 - θ) [log ((α_j - 1 - θ) t₀² / (e K_GS))]₊
≤ log per A`. -/
theorem log_permanent_ge_continuousGoodSet (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {θ t₀ ε γ₀ a K : ℝ} (hθ : 0 < θ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hε : ε ∈ Ioo (0 : ℝ) ((1 - 2 * t₀) / (2 * (1 - t₀))))
    (hγ₀ : γ₀ = (1 - t₀)⁻¹ * (2 - 2 * ε - (1 - t₀)⁻¹)) (ha : a = ε * θ / (1 + θ))
    (hK : K = a * (1 + θ) ^ 2 / (4 * (1 - t₀) * γ₀ ^ 2)) :
    (a / 2) * ∑ j : Fin n,
        (if 1 + θ + K / t₀ ^ 2 < hA.isHermitian.eigenvalues j then
          (hA.isHermitian.eigenvalues j - 1 - θ) *
            max 0 (Real.log ((hA.isHermitian.eigenvalues j - 1 - θ) * t₀ ^ 2 /
              (Real.exp 1 * K)))
        else 0) ≤ Real.log A.permanent.re := by
  obtain ⟨ht0, ht1⟩ := ht₀
  obtain ⟨hε0, hε1⟩ := hε
  have h1t : 0 < 1 - t₀ := by linarith
  have hε1' : 2 * ε * (1 - t₀) < 1 - 2 * t₀ := by
    rw [lt_div_iff₀ (by positivity)] at hε1
    linarith
  have hγ₀pos : 0 < γ₀ := by
    have e : 2 - 2 * ε - (1 - t₀)⁻¹ = (1 - 2 * t₀ - 2 * ε * (1 - t₀)) / (1 - t₀) := by
      field_simp
      ring
    rw [hγ₀, e]
    exact mul_pos (inv_pos.2 h1t) (div_pos (by linarith) h1t)
  have hapos : 0 < a := by rw [ha]; positivity
  have hKpos : 0 < K := by rw [hK]; positivity
  set α := hA.isHermitian.eigenvalues with hα
  have hrate : ∀ t ∈ Ioo 0 t₀, a / t * ∑ j, (if 1 + θ + K / t ^ 2 < α j then
      α j - (1 + θ + K / t ^ 2) else 0) ≤ deriv (pathLogPer A) t := by
    intro t ht
    have htt : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans ht1⟩
    have hγt : γ₀ ≤ (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) := by
      rw [hγ₀]
      exact goodSetGamma_anti ht.1.le ht.2.le (by linarith) hε0.le
    have hb : (1 - t₀) * γ₀ ^ 2 ≤ (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 :=
      mul_le_mul (by linarith [ht.2]) (pow_le_pow_left₀ hγ₀pos.le hγt 2) (sq_nonneg _)
        (by linarith [ht.2])
    have hKb : ε * θ / (1 + θ) * (1 + θ) ^ 2 ≤ 4 * K * ((1 - t₀) * γ₀ ^ 2) := by
      refine le_of_eq ?_
      rw [hK, ← ha]
      field_simp
    have := cgsUpperRate hA hdiag (cgsGoodSet_pathLogPer hA hdiag) htt hε0
      (hγ₀pos.trans_le hγt) hθ hKpos hb hKb
    rwa [← ha] at this
  set s := univ.filter (fun j => 1 + θ + K / t₀ ^ 2 < α j ∧
    0 < Real.log ((α j - 1 - θ) * t₀ ^ 2 / (Real.exp 1 * K)))
  have hs : ∀ j ∈ s, K / t₀ ^ 2 < α j - 1 - θ := fun j hj => by
    have := (Finset.mem_filter.1 hj).2.1
    linarith
  set B : Fin n → ℝ → ℝ := fun j t =>
    a * (α j - 1 - θ) * Real.log t + a * K / 2 * (t ^ 2)⁻¹
  set B' : Fin n → ℝ → ℝ := fun j t => a / t * (α j - 1 - θ - K / t ^ 2)
  have hB : ∀ j ∈ s, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (B j) (B' j t) t := by
    intro j _ t ht
    have ht0' : t ≠ 0 := ht.1.ne'
    have h1 := ((Real.hasDerivAt_log ht.1.ne').const_mul (a * (α j - 1 - θ))).add
      (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.1.ne')).const_mul (a * K / 2))
    convert h1 using 1
    simp only [B']
    field_simp
    ring
  have h := cgsThreshold hA cgsPathLogPer_zero (cgsContinuousOn_pathLogPer hA hdiag)
    (cgsHasDerivAt_pathLogPer_deriv hA hdiag) (cgsDeriv_pathLogPer_nonneg hA hdiag) ht0
    (by linarith) hKpos (fun t => a / t) (fun t ht => div_nonneg hapos.le ht.1.le) hrate s hs
    B B' hB (fun j _ t _ _ => le_refl _)
  rw [cgsPathLogPer_one] at h
  rw [cgsSum_ite_max_eq]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) h
  have hAj : 0 < α j - 1 - θ := lt_trans (by positivity) (hs j hj)
  set Aj := α j - 1 - θ
  set τ := Real.sqrt (K / Aj)
  have hτsq : (τ ^ 2)⁻¹ = Aj / K := by
    rw [Real.sq_sqrt (by positivity), inv_div]
  have hlogτ : Real.log τ = (Real.log K - Real.log Aj) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_div hKpos.ne' hAj.ne']
  have hlogX : Real.log (Aj * t₀ ^ 2 / (Real.exp 1 * K)) =
      Real.log Aj + 2 * Real.log t₀ - 1 - Real.log K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hAj.ne' (by positivity),
      Real.log_mul (by positivity) hKpos.ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hdiff : (B j t₀ - B j τ) - a / 2 * (Aj * Real.log (Aj * t₀ ^ 2 / (Real.exp 1 * K))) =
      a * K / 2 * (t₀ ^ 2)⁻¹ := by
    simp only [B]
    rw [hτsq, hlogτ, hlogX]
    field_simp
    ring
  have : 0 ≤ a * K / 2 * (t₀ ^ 2)⁻¹ := by positivity
  linarith

/-- **Smooth-`ε(t)` Good-Set upper-tail bound**. For a PSD correlation matrix
`A` with eigenvalues `α_j`, any `θ > 0` and `δ ∈ (0, 1/2)`, with
`t_max = (1 - 2δ) / (2 (1 - δ))`, `K_const = θ (1 + θ) (1/2 - δ) / (16 δ²)` and
`κ = (θ / (1 + θ)) ((1/2 - δ) / 2)`,
`κ ∑_{α_j > 1 + θ + K_const / t_max²} (α_j - 1 - θ)
[log ((α_j - 1 - θ) t_max² / (e K_const)) + log (1 - t_max) / (1/2 - δ)]₊ ≤ log per A`. -/
theorem log_permanent_ge_smoothGoodSet (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {θ δ t_max K κ : ℝ} (hθ : 0 < θ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (ht_max : t_max = (1 - 2 * δ) / (2 * (1 - δ)))
    (hK : K = θ * (1 + θ) * (1 / 2 - δ) / (16 * δ ^ 2))
    (hκ : κ = θ / (1 + θ) * ((1 / 2 - δ) / 2)) :
    κ * ∑ j : Fin n,
        (if 1 + θ + K / t_max ^ 2 < hA.isHermitian.eigenvalues j then
          (hA.isHermitian.eigenvalues j - 1 - θ) *
            max 0 (Real.log ((hA.isHermitian.eigenvalues j - 1 - θ) * t_max ^ 2 /
              (Real.exp 1 * K)) + Real.log (1 - t_max) / (1 / 2 - δ))
        else 0) ≤ Real.log A.permanent.re := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hd : 0 < 1 / 2 - δ := by linarith
  have htm0 : 0 < t_max := by rw [ht_max]; exact div_pos (by linarith) (by linarith)
  have htm1 : t_max < 1 / 2 := by
    rw [ht_max, div_lt_iff₀ (by linarith)]
    linarith
  have hKpos : 0 < K := by rw [hK]; positivity
  set c := θ / (1 + θ) with hc
  have hc0 : 0 < c := by positivity
  set α := hA.isHermitian.eigenvalues with hα
  set εf : ℝ → ℝ := fun t => (1 / 2 - δ) - t / (2 * (1 - t))
  set W : ℝ → ℝ := fun t => εf t * θ / (1 + θ) / t
  have hεpos : ∀ t ∈ Ioo 0 t_max, 0 < εf t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have : t * (2 * (1 - δ)) < 1 - 2 * δ := by
      have := ht.2
      rw [ht_max, lt_div_iff₀ (by linarith)] at this
      linarith
    simp only [εf]
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  have hrate : ∀ t ∈ Ioo 0 t_max, W t * ∑ j, (if 1 + θ + K / t ^ 2 < α j then
      α j - (1 + θ + K / t ^ 2) else 0) ≤ deriv (pathLogPer A) t := by
    intro t ht
    have htt : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans htm1⟩
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hγid : (1 - t)⁻¹ * (2 - 2 * εf t - (1 - t)⁻¹) = 2 * δ / (1 - t) := by
      simp only [εf]
      field_simp
      ring
    have hγpos : 0 < (1 - t)⁻¹ * (2 - 2 * εf t - (1 - t)⁻¹) := by
      rw [hγid]; positivity
    have hb : 4 * δ ^ 2 / (1 - t) ≤
        (1 - t) * ((1 - t)⁻¹ * (2 - 2 * εf t - (1 - t)⁻¹)) ^ 2 := by
      refine le_of_eq ?_
      rw [hγid]
      field_simp
      ring
    have hKb : εf t * θ / (1 + θ) * (1 + θ) ^ 2 ≤ 4 * K * (4 * δ ^ 2 / (1 - t)) := by
      have hε1 : εf t * (1 - t) ≤ 1 / 2 - δ := by
        simp only [εf]
        field_simp
        nlinarith [ht.1]
      have e1 : εf t * θ / (1 + θ) * (1 + θ) ^ 2 = θ * (1 + θ) * εf t := by
        field_simp
      have e2 : 4 * K * (4 * δ ^ 2 / (1 - t)) = θ * (1 + θ) * ((1 / 2 - δ) / (1 - t)) := by
        rw [hK]
        field_simp
        ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ h1t]
      exact hε1
    exact cgsUpperRate hA hdiag (cgsGoodSet_pathLogPer hA hdiag) htt (hεpos t ht) hγpos hθ
      hKpos hb hKb
  set s := univ.filter (fun j => 1 + θ + K / t_max ^ 2 < α j ∧
    0 < Real.log ((α j - 1 - θ) * t_max ^ 2 / (Real.exp 1 * K)) +
      Real.log (1 - t_max) / (1 / 2 - δ))
  have hs : ∀ j ∈ s, K / t_max ^ 2 < α j - 1 - θ := fun j hj => by
    have := (Finset.mem_filter.1 hj).2.1
    linarith
  set B : Fin n → ℝ → ℝ := fun j t =>
    c * ((1 / 2 - δ) * ((α j - 1 - θ) * Real.log t + K / 2 * (t ^ 2)⁻¹) +
      (α j - 1 - θ) / 2 * Real.log (1 - t))
  set B' : Fin n → ℝ → ℝ := fun j t =>
    c * ((1 / 2 - δ) * ((α j - 1 - θ) / t - K / t ^ 3) - (α j - 1 - θ) / (2 * (1 - t)))
  have hB : ∀ j ∈ s, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (B j) (B' j t) t := by
    intro j _ t ht
    have ht0' : t ≠ 0 := ht.1.ne'
    have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
    have hl1 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_sub 1)
    have h1 := ((((Real.hasDerivAt_log ht.1.ne').const_mul (α j - 1 - θ)).add
      (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.1.ne')).const_mul (K / 2))).const_mul
        (1 / 2 - δ)).add (hl1.const_mul ((α j - 1 - θ) / 2))
    have h2 := h1.const_mul c
    convert h2 using 1
    simp only [B']
    field_simp
    ring
  have hB'le : ∀ j ∈ s, ∀ t ∈ Ioo 0 t_max, K / t ^ 2 < α j - 1 - θ →
      B' j t ≤ W t * (α j - 1 - θ - K / t ^ 2) := by
    intro j _ t ht _
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have ht0 := ht.1
    have e : W t * (α j - 1 - θ - K / t ^ 2) - B' j t = c * K / (2 * t ^ 2 * (1 - t)) := by
      simp only [W, B', εf, hc]
      field_simp
      ring
    have : 0 ≤ c * K / (2 * t ^ 2 * (1 - t)) := by positivity
    linarith
  have h := cgsThreshold hA cgsPathLogPer_zero (cgsContinuousOn_pathLogPer hA hdiag)
    (cgsHasDerivAt_pathLogPer_deriv hA hdiag) (cgsDeriv_pathLogPer_nonneg hA hdiag) htm0
    (by linarith) hKpos W (fun t ht => div_nonneg (by have := hεpos t ht; positivity) ht.1.le)
    hrate s hs B B' hB hB'le
  rw [cgsPathLogPer_one] at h
  rw [cgsSum_ite_max_eq]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) h
  have hAj : 0 < α j - 1 - θ := lt_trans (by positivity) (hs j hj)
  set Aj := α j - 1 - θ
  set τ := Real.sqrt (K / Aj)
  have hτ0 : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hτ1 : τ < 1 := by
    have : τ < t_max := by
      rw [Real.sqrt_lt' htm0, div_lt_iff₀ hAj]
      have := hs j hj
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    linarith
  have hτsq : (τ ^ 2)⁻¹ = Aj / K := by
    rw [Real.sq_sqrt (by positivity), inv_div]
  have hlogτ : Real.log τ = (Real.log K - Real.log Aj) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_div hKpos.ne' hAj.ne']
  have hlogX : Real.log (Aj * t_max ^ 2 / (Real.exp 1 * K)) =
      Real.log Aj + 2 * Real.log t_max - 1 - Real.log K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hAj.ne' (by positivity),
      Real.log_mul (by positivity) hKpos.ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hlog1τ : Real.log (1 - τ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hdiff : (B j t_max - B j τ) - κ * (Aj * (Real.log (Aj * t_max ^ 2 / (Real.exp 1 * K)) +
      Real.log (1 - t_max) / (1 / 2 - δ))) =
      c * (1 / 2 - δ) * K / 2 * (t_max ^ 2)⁻¹ - c * Aj / 2 * Real.log (1 - τ) := by
    have hAjdef : α j - 1 - θ = Aj := rfl
    simp only [B, hAjdef]
    have hd1 : (1 / 2 - δ) ≠ 0 := hd.ne'
    have hd2 : (1 - δ * 2) ≠ 0 := by linarith
    have hd3 : (1 - 2 * δ) ≠ 0 := by linarith
    rw [hτsq, hlogτ, hlogX, hκ]
    field_simp
    ring
  have h1 : 0 ≤ c * (1 / 2 - δ) * K / 2 * (t_max ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ c * Aj / 2 * (-Real.log (1 - τ)) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

end CgsMain


/-! ### Rational specialization (`θ = 30`, `t₀ = 1/50`, `ε = 47/100`) -/

section Cgs0423

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

private theorem cgsK0423_lt : (2571218895 / 37636 : ℝ) / (1 / 50) ^ 2 < Real.exp 19 := by
  have he := Real.exp_one_gt_d9
  have h19 : Real.exp 19 = Real.exp 1 ^ 19 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h19]
  calc (2571218895 / 37636 : ℝ) / (1 / 50) ^ 2 < 2.7182818283 ^ 19 := by norm_num
    _ ≤ Real.exp 1 ^ 19 := pow_le_pow_left₀ (by norm_num) he.le 19

/-- Rational Good-Set constants at `θ = 30`, `t₀ = 1/50`, `ε = 47/100`: `γ₀ = 97/2401`,
`a_θ = 141/310`, `K_GS = 2571218895/37636`, and `1 + log (K_GS / t₀²) < 20`. -/
theorem continuousGoodSet_0423_constants :
    (1 - 1 / 50 : ℝ)⁻¹ * (2 - 2 * (47 / 100) - (1 - 1 / 50)⁻¹) = 97 / 2401 ∧
      (47 / 100 : ℝ) * 30 / (1 + 30) = 141 / 310 ∧
      (141 / 310 : ℝ) * (1 + 30) ^ 2 / (4 * (1 - 1 / 50) * (97 / 2401) ^ 2) =
        2571218895 / 37636 ∧
      1 + Real.log ((2571218895 / 37636 : ℝ) / (1 / 50) ^ 2) < 20 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h := Real.log_lt_log (by norm_num) cgsK0423_lt
  rw [Real.log_exp] at h
  linarith

/-- **Continuous-threshold Good-Set bound** (`θ = 30`, `t₀ = 1/50`,
`ε = 47/100`, so `a_θ = 141/310`): since `1 + log (K_GS / t₀²) < 20`,
`(141/620) ∑_{α_j > 31} (α_j - 31) [log (α_j - 31) - 20]₊ ≤ log per A`. -/
theorem log_permanent_ge_continuousGoodSet_0423 (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    (141 / 620 : ℝ) * ∑ j : Fin n,
        (if 31 < hA.isHermitian.eigenvalues j then
          (hA.isHermitian.eigenvalues j - 31) *
            max 0 (Real.log (hA.isHermitian.eigenvalues j - 31) - 20)
        else 0) ≤ Real.log A.permanent.re := by
  set K : ℝ := 2571218895 / 37636 with hKdef
  have h := log_permanent_ge_continuousGoodSet hA hdiag (θ := 30) (t₀ := 1 / 50)
    (ε := 47 / 100) (γ₀ := 97 / 2401) (a := 141 / 310) (K := K) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by rw [hKdef]; norm_num)
  refine le_trans ?_ h
  rw [show (141 / 620 : ℝ) = 141 / 310 / 2 by norm_num]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
  set x := hA.isHermitian.eigenvalues j
  have hK0 : 0 < K := by rw [hKdef]; norm_num
  have hKlt := cgsK0423_lt
  rw [← hKdef] at hKlt
  have hlogK : Real.log (K / (1 / 50) ^ 2) < 19 := by
    have := Real.log_lt_log (by positivity) hKlt
    rwa [Real.log_exp] at this
  by_cases h31 : 31 < x
  · have hx0 : 0 < x - 31 := by linarith
    by_cases hthr : 1 + 30 + K / (1 / 50) ^ 2 < x
    · have e1 : x - 1 - 30 = x - 31 := by ring
      simp only [h31, hthr, ↓reduceIte, e1]
      refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hx0.le
      have : Real.log ((x - 31) * (1 / 50) ^ 2 / (Real.exp 1 * K)) =
          Real.log (x - 31) - 1 - Real.log (K / (1 / 50) ^ 2) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx0.ne' (by norm_num),
          Real.log_mul (by positivity) hK0.ne', Real.log_exp,
          Real.log_div hK0.ne' (by norm_num)]
        ring
      rw [this]
      linarith
    · simp only [h31, hthr, ↓reduceIte]
      have hle : x - 31 ≤ K / (1 / 50) ^ 2 := by linarith
      have : Real.log (x - 31) ≤ Real.log (K / (1 / 50) ^ 2) := Real.log_le_log hx0 hle
      rw [max_eq_left (by linarith), mul_zero]
  · simp only [h31, ↓reduceIte]
    split_ifs with h2
    · exfalso
      have : 0 ≤ K / (1 / 50) ^ 2 := by positivity
      linarith
    · exact le_rfl

end Cgs0423

end CgsPartUpperTail

section CgsPartDisjoint

open Finset Matrix Set
open scoped ComplexOrder

/-- The polynomial weight `z(t)` of the disjoint-cut integration. -/
private noncomputable def disjZ (t : ℝ) : ℝ :=
  247 / 250 + 2391 / 1000 * t - 929 / 200 * t ^ 2 + 9137 / 250 * t ^ 3 - 49967 / 500 * t ^ 4 +
    17329 / 125 * t ^ 5

private theorem disjZ_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 1 / 2 ≤ disjZ t := by
  unfold disjZ
  rcases le_total t (1 / 4) with h | h
  · have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤
      (62464/125 : ℝ) * u ^ 0 * v ^ 5 + (388832/125 : ℝ) * u ^ 1 * v ^ 4 +
        (893528/125 : ℝ) * u ^ 2 * v ^ 3 + (1045328/125 : ℝ) * u ^ 3 * v ^ 2 +
        (603113/125 : ℝ) * u ^ 4 * v ^ 1 + (142274/125 : ℝ) * u ^ 5 * v ^ 0 :=
      fun u v hu hv => by positivity
    have := key t (1 / 4 - t) h0 (by linarith)
    linear_combination this
  · have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤
      (142274/125 : ℝ) * u ^ 0 * v ^ 5 + (819627/125 : ℝ) * u ^ 1 * v ^ 4 +
        (1911384/125 : ℝ) * u ^ 2 * v ^ 3 + (2285648/125 : ℝ) * u ^ 3 * v ^ 2 +
        (288192/25 : ℝ) * u ^ 4 * v ^ 1 + (406672/125 : ℝ) * u ^ 5 * v ^ 0 :=
      fun u v hu hv => by positivity
    have := key (t - 1 / 4) (1 / 2 - t) (by linarith) (by linarith)
    linear_combination this

private theorem disjR_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    0 ≤ 1 - (1 - t) ^ 2 * disjZ t - 2 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) * disjZ t ^ 2 := by
  unfold disjZ
  rcases le_total t (1 / 4) with h | h
  · have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤
      (1610612736/125 : ℝ) * u ^ 0 * v ^ 15 + (2046820352/25 : ℝ) * u ^ 1 * v ^ 14 +
        (3572196442112/15625 : ℝ) * u ^ 2 * v ^ 13 + (8556365479936/15625 : ℝ) * u ^ 3 * v ^ 12 +
        (28821061763072/15625 : ℝ) * u ^ 4 * v ^ 11 + (17810856542208/3125 : ℝ) * u ^ 5 * v ^ 10 +
        (190520746983424/15625 : ℝ) * u ^ 6 * v ^ 9 + (279081427877888/15625 : ℝ) * u ^ 7 * v ^ 8 +
        (288555842938368/15625 : ℝ) * u ^ 8 * v ^ 7 + (43210386820352/3125 : ℝ) * u ^ 9 * v ^ 6 +
        (119411476590848/15625 : ℝ) * u ^ 10 * v ^ 5 + (49442466880576/15625 : ℝ) * u ^ 11 * v ^ 4 +
        (15399808014552/15625 : ℝ) * u ^ 12 * v ^ 3 + (3501078254844/15625 : ℝ) * u ^ 13 * v ^ 2 +
        (520441381968/15625 : ℝ) * u ^ 14 * v ^ 1 + (37283857264/15625 : ℝ) * u ^ 15 * v ^ 0 :=
      fun u v hu hv => by positivity
    have := key t (1 / 4 - t) h0 (by linarith)
    linear_combination this
  · have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤
      (37283857264/15625 : ℝ) * u ^ 0 * v ^ 15 + (598074335952/15625 : ℝ) * u ^ 1 * v ^ 14 +
        (917587922124/3125 : ℝ) * u ^ 2 * v ^ 13 + (175206432128/125 : ℝ) * u ^ 3 * v ^ 12 +
        (2837505135904/625 : ℝ) * u ^ 4 * v ^ 11 + (160680900065024/15625 : ℝ) * u ^ 5 * v ^ 10 +
        (255046710221888/15625 : ℝ) * u ^ 6 * v ^ 9 + (277594307162112/15625 : ℝ) * u ^ 7 * v ^ 8 +
        (39335152466944/3125 : ℝ) * u ^ 8 * v ^ 7 + (85364276867072/15625 : ℝ) * u ^ 9 * v ^ 6 +
        (35996180579328/15625 : ℝ) * u ^ 10 * v ^ 5 + (45604091559936/15625 : ℝ) * u ^ 11 * v ^ 4 +
        (51195534516224/15625 : ℝ) * u ^ 12 * v ^ 3 + (31505816027136/15625 : ℝ) * u ^ 13 * v ^ 2 +
        (10124265242624/15625 : ℝ) * u ^ 14 * v ^ 1 + (10833887232/125 : ℝ) * u ^ 15 * v ^ 0 :=
      fun u v hu hv => by positivity
    have := key (t - 1 / 4) (1 / 2 - t) (by linarith) (by linarith)
    linear_combination this

/-- Coefficients of `φ(t) = t (1 - t) (1 - 2t)² z(t)²`. -/
private noncomputable def disjPhiCoeff : Fin 15 → ℝ :=
  ![0, 61009/62500, (-19513/125000), (-19275567/1000000), 20241401/200000,
    (-297744889/1000000), (-123975141/1000000), 679434969/125000, (-17232136/625),
    22168537189/250000, (-10437950341/50000), 5517062411/15625, (-4977999473/12500),
    4134110214/15625, (-1201176964/15625)]

private theorem disjPhi_eq (t : ℝ) :
    ∑ i : Fin 15, disjPhiCoeff i * t ^ (i : ℕ) = t * (1 - t) * (1 - 2 * t) ^ 2 * disjZ t ^ 2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, disjPhiCoeff, disjZ]
  simp
  ring

private theorem disjHasDerivAt_poly {N : ℕ} (a : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun x => ∑ i : Fin N, a i * x ^ ((i : ℕ) + 1) / ((i : ℕ) + 1))
      (∑ i : Fin N, a i * t ^ (i : ℕ)) t := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have := ((hasDerivAt_pow ((i : ℕ) + 1) t).const_mul (a i)).div_const (((i : ℕ) : ℝ) + 1)
  convert this using 1
  field_simp
  push_cast
  ring

private theorem disjPhiInt_val :
    (19 / 500 : ℝ) ≤ ∑ i : Fin 15, disjPhiCoeff i * (1 / 2 : ℝ) ^ ((i : ℕ) + 1) / ((i : ℕ) + 1) -
      ∑ i : Fin 15, disjPhiCoeff i * (0 : ℝ) ^ ((i : ℕ) + 1) / ((i : ℕ) + 1) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, disjPhiCoeff]
  norm_num
/-- Mean-value comparison: if `g' ≤ f'` on `(a, b)`, then `g b - g a ≤ f b - f a`. -/
private theorem disjSub_le_sub_of_hasDerivAt {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Ioo a b, g' t ≤ f' t) : g b - g a ≤ f b - f a := by
  have hmono : MonotoneOn (fun t => f t - g t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hf.sub hg)
    · rw [interior_Icc]
      intro t ht
      exact ((hf' t ht).sub (hg' t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hf' t ht).sub (hg' t ht)).deriv]
      linarith [hle t ht]
  have := hmono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only at this
  linarith

private theorem disjLe_of_deriv_nonneg {L L' : ℝ → ℝ} (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    L a ≤ L b := by
  have := disjSub_le_sub_of_hasDerivAt (g := fun _ => (0 : ℝ)) (g' := fun _ => 0) hab
    (hcont.mono (Icc_subset_Icc ha hb)) continuousOn_const
    (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t _ => hasDerivAt_const t 0)
    (fun t ht => hnonneg t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  linarith

/-- The pointwise Good-Set bound with the `t`-dependent cut
`ε(t) = (1 - 2t)(1 - (1 - t)² z(t)) / (2(1 - t))`, for which `γ(t, ε(t)) = (1 - 2t) z(t)`:
`L' t ≥ t (1 - t) (1 - 2t)² z(t)² T`. -/
private theorem disjPointwise {β : Type*} {X Y : β → ℝ} {L' : ℝ → ℝ} {T : ℝ}
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < goodSetGamma t ε →
      ∃ G, ε / t * X G + t * (1 - t) * goodSetGamma t ε ^ 2 * Y G ≤ L' t)
    (hX : ∀ G, 0 ≤ X G) (hT : ∀ G, T ≤ X G + Y G)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    T * (t * (1 - t) * (1 - 2 * t) ^ 2 * disjZ t ^ 2) ≤ L' t := by
  obtain ⟨h0, h1⟩ := ht
  have hz : 1 / 2 ≤ disjZ t := disjZ_ge h0.le h1.le
  have hR := disjR_nonneg h0.le h1.le
  set z := disjZ t
  have h1t : 0 < 1 - t := by linarith
  have h12 : 0 < 1 - 2 * t := by linarith
  have hz0 : 0 < z := by linarith
  set ε := (1 - 2 * t) * (1 - (1 - t) ^ 2 * z) / (2 * (1 - t)) with hεdef
  have hγ : goodSetGamma t ε = (1 - 2 * t) * z := by
    unfold goodSetGamma
    rw [hεdef]
    field_simp
    ring
  have hpos : 0 < 1 - (1 - t) ^ 2 * z := by
    have : 0 < 2 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) * z ^ 2 := by positivity
    linarith
  have hε : 0 < ε := by positivity
  have hεt : t * (1 - t) * (1 - 2 * t) ^ 2 * z ^ 2 ≤ ε / t := by
    have e : ε / t - t * (1 - t) * (1 - 2 * t) ^ 2 * z ^ 2 = (1 - 2 * t) / (2 * t * (1 - t)) *
        (1 - (1 - t) ^ 2 * z - 2 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) * z ^ 2) := by
      rw [hεdef]
      field_simp
    have : 0 ≤ (1 - 2 * t) / (2 * t * (1 - t)) *
        (1 - (1 - t) ^ 2 * z - 2 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) * z ^ 2) :=
      mul_nonneg (by positivity) hR
    linarith
  obtain ⟨G, hG⟩ := hgood t ⟨h0, h1⟩ ε hε (by rw [hγ]; positivity)
  rw [hγ] at hG
  have hφ : 0 ≤ t * (1 - t) * (1 - 2 * t) ^ 2 * z ^ 2 := by positivity
  calc T * (t * (1 - t) * (1 - 2 * t) ^ 2 * z ^ 2)
      ≤ (X G + Y G) * (t * (1 - t) * (1 - 2 * t) ^ 2 * z ^ 2) :=
        mul_le_mul_of_nonneg_right (hT G) hφ
    _ = t * (1 - t) * (1 - 2 * t) ^ 2 * z ^ 2 * X G +
        t * (1 - t) * ((1 - 2 * t) * z) ^ 2 * Y G := by ring
    _ ≤ ε / t * X G + t * (1 - t) * ((1 - 2 * t) * z) ^ 2 * Y G :=
        add_le_add (mul_le_mul_of_nonneg_right hεt (hX G)) le_rfl
    _ ≤ L' t := hG

/-- **Good-Set integration engine with the constant `19/500`**. If
`T ≤ X G + Y G` for every `G`, then `(19/500) T ≤ L 1`. The cut `ε` is chosen depending on `t`
so that `γ(t, ε) = (1 - 2t) z(t)` for an explicit quintic `z`; the resulting integrand
`t (1 - t) (1 - 2t)² z(t)²` has integral over `[0, 1/2]` larger than `19/500`. -/
theorem goodSet_engine_disj {β : Type*} {X Y : β → ℝ} {L L' : ℝ → ℝ} {T : ℝ} (hL0 : L 0 = 0)
    (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < goodSetGamma t ε →
      ∃ G, ε / t * X G + t * (1 - t) * goodSetGamma t ε ^ 2 * Y G ≤ L' t)
    (hX : ∀ G, 0 ≤ X G) (_hY : ∀ G, 0 ≤ Y G) (hT : ∀ G, T ≤ X G + Y G) :
    (19 / 500 : ℝ) * T ≤ L 1 := by
  have hL1 : L (1 / 2) ≤ L 1 := disjLe_of_deriv_nonneg hcont hderiv hnonneg (by norm_num)
    (by norm_num) le_rfl
  have hL01 : L 0 ≤ L (1 / 2) := disjLe_of_deriv_nonneg hcont hderiv hnonneg le_rfl
    (by norm_num) (by norm_num)
  rcases lt_or_ge T 0 with hT0 | hT0
  · nlinarith
  set Φ : ℝ → ℝ := fun x => ∑ i : Fin 15, disjPhiCoeff i * x ^ ((i : ℕ) + 1) / ((i : ℕ) + 1)
  have hint := disjSub_le_sub_of_hasDerivAt (g := fun t => T * Φ t)
    (g' := fun t => T * (t * (1 - t) * (1 - 2 * t) ^ 2 * disjZ t ^ 2)) (a := 0) (b := 1 / 2)
    (by norm_num) (hcont.mono (Icc_subset_Icc le_rfl (by norm_num))) (by fun_prop)
    (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
    (fun t _ => by
      have := (disjHasDerivAt_poly disjPhiCoeff t).const_mul T
      rwa [disjPhi_eq] at this)
    (fun t ht => disjPointwise hgood hX hT ht)
  have hval : (19 / 500 : ℝ) ≤ Φ (1 / 2) - Φ 0 := disjPhiInt_val
  have : (19 / 500 : ℝ) * T ≤ T * Φ (1 / 2) - T * Φ 0 := by nlinarith
  linarith
/-! ### The combined bulk interlacing bound -/

private theorem disjSum_fin_pair {d c m : ℕ} (hd : m + c = d) (u w : Fin d → ℝ)
    (v : Fin c → ℝ) (B₁ B₂ : ℝ)
    (huv : ∀ (k : Fin c) (h₁ : (k : ℕ) < d) (h₂ : m + k < d), u ⟨k, h₁⟩ + w ⟨m + k, h₂⟩ ≤ v k)
    (hB₁ : ∀ k, u k ≤ B₁) (hB₂ : ∀ k, w k ≤ B₂) :
    ∑ k, u k + ∑ k, w k ≤ (m : ℝ) * B₁ + (m : ℝ) * B₂ + ∑ k, v k := by
  subst hd
  rw [← Fin.sum_congr' u (Nat.add_comm c m), Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∑ i : Fin c, (u (Fin.cast (Nat.add_comm c m) (Fin.castAdd m i)) +
      w (Fin.natAdd m i)) ≤ ∑ k, v k :=
    Finset.sum_le_sum fun i _ => huv i _ _
  have h2 : ∑ i : Fin m, u (Fin.cast (Nat.add_comm c m) (Fin.natAdd c i)) ≤ m * B₁ := by
    calc _ ≤ ∑ _i : Fin m, B₁ := Finset.sum_le_sum fun i _ => hB₁ _
      _ = m * B₁ := by simp
  have h3 : ∑ i : Fin m, w (Fin.castAdd c i) ≤ m * B₂ := by
    calc _ ≤ ∑ _i : Fin m, B₂ := Finset.sum_le_sum fun i _ => hB₂ _
      _ = m * B₂ := by simp
  rw [Finset.sum_add_distrib] at h1
  linarith

private theorem disjLow_add_high_le {a a' b M : ℝ} (h₁ : a' ≤ b) (h₂ : b ≤ a) :
    (if a < 1 then (1 - a) ^ 2 else 0) + (if 1 < a' ∧ a' ≤ M then (a' - 1) ^ 2 else 0) ≤
      (b - 1) ^ 2 := by
  by_cases ha : a < 1
  · have : ¬ (1 < a' ∧ a' ≤ M) := fun h => by linarith [h.1]
    simp only [ha, this, ↓reduceIte, add_zero]
    nlinarith
  · simp only [ha, ↓reduceIte, zero_add]
    split_ifs with h
    · nlinarith [h.1]
    · positivity

private theorem disjIte_sq_le_add (a M : ℝ) :
    (if a ≤ M then (a - 1) ^ 2 else 0) ≤
      (if a < 1 then (1 - a) ^ 2 else 0) + (if 1 < a ∧ a ≤ M then (a - 1) ^ 2 else 0) := by
  by_cases h1 : a ≤ M
  · rcases lt_trichotomy a 1 with h | h | h
    · have h' : ¬ 1 < a := not_lt.2 h.le
      simp only [h1, h, h', false_and, ↓reduceIte, add_zero]
      exact le_of_eq (by ring)
    · subst h
      simp
    · have h' : ¬ a < 1 := not_lt.2 h.le
      simp only [h1, h, h', and_self, ↓reduceIte, zero_add, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

/-- Combined interlacing: `∑_{α_j ≤ M} (α_j - 1)² ≤ (1 + (M - 1)²) |Gᶜ| + ∑ (β - 1)²`. -/
private theorem disjSum_bulk_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (G : Finset ι) (M : ℝ) :
    ∑ i, (if hA.1.eigenvalues i ≤ M then (hA.1.eigenvalues i - 1) ^ 2 else 0) ≤
      (1 + (M - 1) ^ 2) * Gᶜ.card +
        ∑ g, ((hA.1.submatrix (Subtype.val : G → ι)).eigenvalues g - 1) ^ 2 := by
  have hsplit : ∑ i, (if hA.1.eigenvalues i ≤ M then (hA.1.eigenvalues i - 1) ^ 2 else 0) ≤
      ∑ i, (if hA.1.eigenvalues i < 1 then (1 - hA.1.eigenvalues i) ^ 2 else 0) +
        ∑ i, (if 1 < hA.1.eigenvalues i ∧ hA.1.eigenvalues i ≤ M then
          (hA.1.eigenvalues i - 1) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => disjIte_sq_le_add _ _
  refine hsplit.trans ?_
  rw [sum_eigenvalues_comp hA.1 (fun x => if x < 1 then (1 - x) ^ 2 else 0),
    sum_eigenvalues_comp hA.1 (fun x => if 1 < x ∧ x ≤ M then (x - 1) ^ 2 else 0),
    sum_eigenvalues_comp (hA.1.submatrix _) (fun x => (x - 1) ^ 2)]
  have hd : Gᶜ.card + Fintype.card G = Fintype.card ι := by
    rw [Finset.card_compl, Fintype.card_coe]
    have := G.card_le_univ
    omega
  have h := disjSum_fin_pair hd
    (fun k => if hA.1.eigenvalues₀ k < 1 then (1 - hA.1.eigenvalues₀ k) ^ 2 else 0)
    (fun k => if 1 < hA.1.eigenvalues₀ k ∧ hA.1.eigenvalues₀ k ≤ M then
      (hA.1.eigenvalues₀ k - 1) ^ 2 else 0)
    (fun k => ((hA.1.submatrix (Subtype.val : G → ι)).eigenvalues₀ k - 1) ^ 2) 1 ((M - 1) ^ 2)
    (fun k h₁ h₂ => ?_) (fun k => ?_) (fun k => ?_)
  · linarith
  · have hup := eigenvalues₀_submatrix_le hA.1 G k
    have hlo := eigenvalues₀_le_eigenvalues₀_submatrix hA.1 G k
    have he₁ : (Fin.castLE (card_coe_le G) k) = ⟨k, h₁⟩ := rfl
    have he₂ : (⟨k + Gᶜ.card, add_card_compl_lt k⟩ : Fin (Fintype.card ι)) =
        ⟨Gᶜ.card + k, h₂⟩ := Fin.ext (Nat.add_comm _ _)
    rw [he₁] at hup
    rw [he₂] at hlo
    exact disjLow_add_high_le hlo hup
  · have h0 := eigenvalues₀_nonneg hA k
    split_ifs with h1
    · nlinarith
    · norm_num
  · split_ifs with h1
    · nlinarith [h1.1, h1.2]
    · positivity

/-! ### The interpolation path as an input to the engine -/

section PathInterface

variable {n : ℕ}

private theorem disjPathLogPer_zero {A : Matrix (Fin n) (Fin n) ℂ} : pathLogPer A 0 = 0 := by
  simp [pathLogPer, pathMat]

private theorem disjPathLogPer_one {A : Matrix (Fin n) (Fin n) ℂ} :
    pathLogPer A 1 = Real.log A.permanent.re := by
  simp [pathLogPer, pathMat]

private theorem disjContinuousOn_pathLogPer {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) : ContinuousOn (pathLogPer A) (Icc 0 1) := by
  have hcont : Continuous fun s : ℝ => (pathMat A s).permanent.re := by
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.permanent, pathMat]
    fun_prop
  refine hcont.continuousOn.log fun s hs => ?_
  exact (lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag hs.1 hs.2)).ne'

private theorem disjPathLogPer_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    pathLogPer A = fun _ => 0 := by
  funext t
  simp [pathLogPer, Matrix.permanent_isEmpty]

private theorem disjHasDerivAt_pathLogPer_deriv {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (pathLogPer A) (deriv (pathLogPer A) t) t := by
  intro t ht
  rcases n with _ | n
  · rw [disjPathLogPer_fin_zero A]
    exact (hasDerivAt_const t (0 : ℝ)).differentiableAt.hasDerivAt
  · exact (hasDerivAt_pathLogPer hA hdiag ht.1 ht.2.le).differentiableAt.hasDerivAt

private theorem disjDeriv_pathLogPer_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv (pathLogPer A) t := by
  intro t ht
  rcases n with _ | n
  · rw [disjPathLogPer_fin_zero A]
    simp
  · exact deriv_pathLogPer_nonneg hA hdiag ht.1 ht.2.le

private theorem disjGoodSet_pathLogPer {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) :
    ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < goodSetGamma t ε →
      ∃ G : Finset (Fin n), (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * goodSetGamma t ε ^ 2 * frobOffDiagSq A G ≤
          deriv (pathLogPer A) t := by
  intro t ht ε _ hγ
  have ht1 : t < 1 := by linarith [ht.2]
  rcases n with _ | _ | m
  · refine ⟨univ, ?_⟩
    rw [disjPathLogPer_fin_zero A]
    simp [frobOffDiagSq]
  · refine ⟨univ, ?_⟩
    have h0 := deriv_pathLogPer_nonneg hA hdiag ht.1 ht1.le
    have hF : frobOffDiagSq A univ = 0 := by
      simp [frobOffDiagSq, Fin.eq_zero]
    rw [Finset.compl_univ, Finset.card_empty, hF]
    simpa using h0
  · exact ⟨_, goodSet_deriv_pathLogPer_ge hA hdiag ht.1 ht1 hγ.le⟩

/-- The engine applied to `L t = log per((1 - t) I + t A)`. -/
private theorem disjEngine_pathLogPer {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {T : ℝ}
    (hT : ∀ G : Finset (Fin n), T ≤ (Gᶜ.card : ℝ) + frobOffDiagSq A G) :
    (19 / 500 : ℝ) * T ≤ Real.log A.permanent.re := by
  have h := goodSet_engine_disj (X := fun G : Finset (Fin n) => (Gᶜ.card : ℝ))
    (Y := frobOffDiagSq A) disjPathLogPer_zero (disjContinuousOn_pathLogPer hA hdiag)
    (disjHasDerivAt_pathLogPer_deriv hA hdiag) (disjDeriv_pathLogPer_nonneg hA hdiag)
    (disjGoodSet_pathLogPer hA hdiag) (fun _ => by positivity) (frobOffDiagSq_nonneg A) hT
  rwa [disjPathLogPer_one] at h

end PathInterface

/-! ### The three permanent bounds with the constant `19/500` -/

section LowerBounds

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- **Lower-tail permanent bound**:
`(19/500) ∑_{α_j < 1} (1 - α_j)² ≤ log per A`. -/
theorem log_permanent_ge_lower_tail_0431 (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    (19 / 500 : ℝ) * ∑ j, (if hA.isHermitian.eigenvalues j < 1 then
        (1 - hA.isHermitian.eigenvalues j) ^ 2 else 0) ≤ Real.log A.permanent.re :=
  disjEngine_pathLogPer hA hdiag fun G => by
    have h := sum_lowerTail_le_card_compl_add hA G
    rwa [sum_sq_eigenvalues_submatrix_sub_one hA.1 hdiag G] at h

/-- **Row-norm/Frobenius permanent bound**:
`(19/500) / max(1, 2 R_max) · ‖A - I‖_F² ≤ log per A`. -/
theorem log_permanent_ge_frob_0431 (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    ((19 / 500 : ℝ) / max 1 (2 * rowOffDiagSqMax A)) * frobOffDiagSq A Finset.univ ≤
      Real.log A.permanent.re := by
  set R := rowOffDiagSqMax A
  have hK : 0 < max 1 (2 * R) := lt_max_of_lt_left one_pos
  have h := disjEngine_pathLogPer hA hdiag (T := frobOffDiagSq A Finset.univ / max 1 (2 * R))
    fun G => by
      rw [div_le_iff₀ hK]
      have h1 := frobOffDiagSq_univ_le hA.1 G
      have h2 : ∑ i ∈ Gᶜ, rowOffDiagSq A i ≤ R * Gᶜ.card := by
        calc _ ≤ ∑ _i ∈ Gᶜ, R := Finset.sum_le_sum fun i _ => rowOffDiagSq_le_rowOffDiagSqMax A i
          _ = R * Gᶜ.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h3 : (2 * R) * (Gᶜ.card : ℝ) ≤ max 1 (2 * R) * Gᶜ.card :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have h4 : frobOffDiagSq A G ≤ max 1 (2 * R) * frobOffDiagSq A G :=
        le_mul_of_one_le_left (frobOffDiagSq_nonneg A G) (le_max_left _ _)
      nlinarith
  calc (19 / 500 : ℝ) / max 1 (2 * R) * frobOffDiagSq A Finset.univ
      = 19 / 500 * (frobOffDiagSq A Finset.univ / max 1 (2 * R)) := by ring
    _ ≤ Real.log A.permanent.re := h

/-- **Mid-range permanent bound**: for every `M > 1`,
`∑_{α_j ≤ M} (α_j - 1)² ≤ ((1 + (M - 1)²) / (19/500)) log per A`. -/
theorem log_permanent_ge_mid_range_0431 (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {M : ℝ}
    (_hM : 1 < M) :
    ∑ j, (if hA.isHermitian.eigenvalues j ≤ M then
        (hA.isHermitian.eigenvalues j - 1) ^ 2 else 0) ≤
      ((1 + (M - 1) ^ 2) / (19 / 500 : ℝ)) * Real.log A.permanent.re := by
  set S := ∑ j, (if hA.isHermitian.eigenvalues j ≤ M then
    (hA.isHermitian.eigenvalues j - 1) ^ 2 else 0)
  set K := 1 + (M - 1) ^ 2
  have hK : 0 < K := by positivity
  have h := disjEngine_pathLogPer hA hdiag (T := S / K) fun G => by
    rw [div_le_iff₀ hK]
    have h1 := disjSum_bulk_le hA G M
    rw [sum_sq_eigenvalues_submatrix_sub_one hA.1 hdiag G] at h1
    have hY := frobOffDiagSq_nonneg A G
    have hM1 : 0 ≤ (M - 1) ^ 2 := sq_nonneg _
    nlinarith
  calc S = K / (19 / 500) * (19 / 500 * (S / K)) := by field_simp
    _ ≤ K / (19 / 500) * Real.log A.permanent.re := mul_le_mul_of_nonneg_left h (by positivity)

end LowerBounds

end CgsPartDisjoint

section CgsPartPrefix

open scoped Matrix ComplexOrder

private noncomputable def pfxIntegrand (P x : ℝ) : ℝ :=
  Real.exp (P / (2 * x)) / Real.sqrt x

private noncomputable def pfxPhi (P : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Real.sqrt x * Real.exp (P / (2 * x)) * q (P / (2 * x)))

private lemma pfx_integrand_nonneg (P x : ℝ) : 0 ≤ pfxIntegrand P x := by
  unfold pfxIntegrand
  positivity

private lemma pfx_hasDerivAt_phi {P x q' : ℝ} {q : ℝ → ℝ} (hx : 0 < x)
    (hq : HasDerivAt q q' (P / (2 * x))) :
    HasDerivAt (pfxPhi P q)
      ((P / (2 * x) * q' + (P / (2 * x) - 1 / 2) * q (P / (2 * x))) * pfxIntegrand P x) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hxne
  have hinv : HasDerivAt (fun t : ℝ => (2 * t)⁻¹) (-2 / (2 * x) ^ 2) x := by
    have hmul : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact HasDerivAt.inv hmul (by positivity)
  have harg : HasDerivAt (fun t : ℝ => P / (2 * t)) (P * (-2 / (2 * x) ^ 2)) x := by
    simpa [div_eq_mul_inv] using hinv.const_mul P
  have hexp := HasDerivAt.exp harg
  have hqc : HasDerivAt (fun t : ℝ => q (P / (2 * t))) (q' * (P * (-2 / (2 * x) ^ 2))) x :=
    hq.comp x harg
  have hprod := ((h2.mul hexp).mul hqc).neg
  convert hprod using 1
  · funext t
    simp only [pfxPhi, Pi.neg_apply, Pi.mul_apply]
  simp only [pfxIntegrand, Pi.mul_apply]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  field_simp
  rw [show Real.sqrt x ^ 2 = x by rw [sq, hsq]]
  ring

private lemma pfx_slope {φ φ' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x) (hc : ∀ x ∈ Set.Ioo a b, c ≤ φ' x) :
    c * (b - a) ≤ φ b - φ a := by
  let g : ℝ → ℝ := fun x => φ x - c * x
  have hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (φ' x - c) x := fun x hx =>
    (hd x hx).sub (by simpa using (hasDerivAt_id x).const_mul c)
  have hmono : MonotoneOn g (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg x ⟨hx.1.le, hx.2.le⟩).deriv]
      linarith [hc x hx]
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hle
  linarith

private lemma pfx_phi_slope {P a b c : ℝ} {q q' : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : ∀ x ∈ Set.Icc a b, HasDerivAt q (q' (P / (2 * x))) (P / (2 * x)))
    (hL : ∀ x ∈ Set.Ioo a b,
      1 ≤ P / (2 * x) * q' (P / (2 * x)) + (P / (2 * x) - 1 / 2) * q (P / (2 * x)))
    (hc : ∀ x ∈ Set.Ioo a b, c ≤ pfxIntegrand P x) :
    c * (b - a) ≤ pfxPhi P q b - pfxPhi P q a := by
  refine pfx_slope hab (fun x hx => pfx_hasDerivAt_phi (lt_of_lt_of_le ha hx.1) (hq x hx))
    fun x hx => ?_
  have h1 := hL x hx
  have h2 := hc x hx
  have h3 := pfx_integrand_nonneg P x
  nlinarith

private noncomputable def pfxPoly (v : ℝ) : ℝ :=
  -999839 / 500000 + 1999483 / 500000 * v - 2655609 / 1000000 * v ^ 2 +
    1045949 / 1000000 * v ^ 3 - 70599 / 250000 * v ^ 4 + 6629 / 125000 * v ^ 5 -
    197 / 31250 * v ^ 6 + 177 / 500000 * v ^ 7

private noncomputable def pfxPolyDeriv (v : ℝ) : ℝ :=
  1999483 / 500000 - 2 * (2655609 / 1000000) * v + 3 * (1045949 / 1000000) * v ^ 2 -
    4 * (70599 / 250000) * v ^ 3 + 5 * (6629 / 125000) * v ^ 4 -
    6 * (197 / 31250) * v ^ 5 + 7 * (177 / 500000) * v ^ 6

private lemma pfx_hasDerivAt_poly (v : ℝ) : HasDerivAt pfxPoly (pfxPolyDeriv v) v := by
  have h1 := hasDerivAt_id v
  have hp : ∀ k : ℕ, HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * v ^ (k - 1)) v :=
    fun k => hasDerivAt_pow k v
  have h := ((((((((hasDerivAt_const v (-999839 / 500000 : ℝ)).add
    (h1.const_mul (1999483 / 500000 : ℝ))).sub ((hp 2).const_mul (2655609 / 1000000 : ℝ))).add
    ((hp 3).const_mul (1045949 / 1000000 : ℝ))).sub ((hp 4).const_mul (70599 / 250000 : ℝ))).add
    ((hp 5).const_mul (6629 / 125000 : ℝ))).sub ((hp 6).const_mul (197 / 31250 : ℝ))).add
    ((hp 7).const_mul (177 / 500000 : ℝ)))
  convert h using 1
  · funext t
    simp only [pfxPoly, Pi.add_apply, Pi.sub_apply, id]
  · simp only [pfxPolyDeriv]
    norm_num
    ring

private lemma pfx_poly_L_ge {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 3) :
    1 ≤ v * pfxPolyDeriv v + (v - 1 / 2) * pfxPoly v := by
  have ht : 0 ≤ v - 1 / 4 := by linarith
  have hu : 0 ≤ 3 - v := by linarith
  have key : v * pfxPolyDeriv v + (v - 1 / 2) * pfxPoly v - 1 =
      2045679 / 21435888100000 * (3 - v) ^ 8 +
      166494673 / 53589720250000 * (v - 1 / 4) * (3 - v) ^ 7 +
      278677749 / 13397430062500 * (v - 1 / 4) ^ 2 * (3 - v) ^ 6 +
      104333173 / 3349357515625 * (v - 1 / 4) ^ 3 * (3 - v) ^ 5 +
      872207992 / 3349357515625 * (v - 1 / 4) ^ 4 * (3 - v) ^ 4 +
      85356424 / 3349357515625 * (v - 1 / 4) ^ 5 * (3 - v) ^ 3 +
      106792896 / 669871503125 * (v - 1 / 4) ^ 6 * (3 - v) ^ 2 +
      113618816 / 3349357515625 * (v - 1 / 4) ^ 7 * (3 - v) +
      23225344 / 3349357515625 * (v - 1 / 4) ^ 8 := by
    simp only [pfxPoly, pfxPolyDeriv]
    ring
  have hnn : 0 ≤ 2045679 / 21435888100000 * (3 - v) ^ 8 +
      166494673 / 53589720250000 * (v - 1 / 4) * (3 - v) ^ 7 +
      278677749 / 13397430062500 * (v - 1 / 4) ^ 2 * (3 - v) ^ 6 +
      104333173 / 3349357515625 * (v - 1 / 4) ^ 3 * (3 - v) ^ 5 +
      872207992 / 3349357515625 * (v - 1 / 4) ^ 4 * (3 - v) ^ 4 +
      85356424 / 3349357515625 * (v - 1 / 4) ^ 5 * (3 - v) ^ 3 +
      106792896 / 669871503125 * (v - 1 / 4) ^ 6 * (3 - v) ^ 2 +
      113618816 / 3349357515625 * (v - 1 / 4) ^ 7 * (3 - v) +
      23225344 / 3349357515625 * (v - 1 / 4) ^ 8 := by positivity
  linarith

private lemma pfx_poly_quarter : pfxPoly (1 / 4) = -9425894991 / 8192000000 := by
  norm_num [pfxPoly]

private lemma pfx_poly_three : pfxPoly 3 = 132161 / 250000 := by
  norm_num [pfxPoly]

private lemma pfx_exp_quarter_lt : Real.exp (1 / 4) < 12841 / 10000 := by
  by_contra h
  push Not at h
  have h4 : (12841 / 10000 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h 4
  rw [← Real.exp_natCast_mul] at h4
  norm_num at h4
  linarith [Real.exp_one_lt_d9]

private lemma pfx_exp_three_lt : Real.exp 3 < 200856 / 10000 := by
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
    _ < 200856 / 10000 := by norm_num


private noncomputable def pfxQ1 (v : ℝ) : ℝ := 2 / v

private noncomputable def pfxQ3 (v : ℝ) : ℝ := -2 * Real.exp (1 / 4 - v)

private noncomputable def pfxMaj (P x : ℝ) : ℝ :=
  if x ≤ P / 6 then pfxPhi P pfxQ1 x - pfxPhi P pfxQ1 (P / 6)
  else if x ≤ 2 * P then pfxPhi P pfxPoly x - pfxPhi P pfxPoly (P / 6)
  else (pfxPhi P pfxPoly (2 * P) - pfxPhi P pfxPoly (P / 6)) +
    (pfxPhi P pfxQ3 x - pfxPhi P pfxQ3 (2 * P))

private lemma pfx_maj_one {P x : ℝ} (hx : x ≤ P / 6) :
    pfxMaj P x = pfxPhi P pfxQ1 x - pfxPhi P pfxQ1 (P / 6) := by
  simp only [pfxMaj, hx, ↓reduceIte]

private lemma pfx_maj_two {P x : ℝ} (hx1 : P / 6 ≤ x) (hx2 : x ≤ 2 * P) :
    pfxMaj P x = pfxPhi P pfxPoly x - pfxPhi P pfxPoly (P / 6) := by
  by_cases h : x ≤ P / 6
  · have hx : x = P / 6 := le_antisymm h hx1
    subst hx
    simp only [pfxMaj, le_refl, ↓reduceIte, sub_self]
  · simp only [pfxMaj, h, hx2, ↓reduceIte]

private lemma pfx_maj_three {P x : ℝ} (hP : 0 < P) (hx : 2 * P ≤ x) :
    pfxMaj P x = (pfxPhi P pfxPoly (2 * P) - pfxPhi P pfxPoly (P / 6)) +
      (pfxPhi P pfxQ3 x - pfxPhi P pfxQ3 (2 * P)) := by
  have h1 : ¬ x ≤ P / 6 := by intro h; linarith
  by_cases h2 : x ≤ 2 * P
  · have hx' : x = 2 * P := le_antisymm h2 hx
    subst hx'
    simp only [pfxMaj, h1, h2, ↓reduceIte, sub_self, add_zero]
  · simp only [pfxMaj, h1, h2, ↓reduceIte]

private lemma pfx_maj_slope_one {P a b c : ℝ} (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ P / 6) (hc : ∀ x ∈ Set.Ioo a b, c ≤ pfxIntegrand P x) :
    c * (b - a) ≤ pfxMaj P b - pfxMaj P a := by
  rw [pfx_maj_one hb, pfx_maj_one (hab.trans hb)]
  have h := pfx_phi_slope (P := P) (q := pfxQ1) (q' := fun v => 2 * -(v ^ 2)⁻¹) ha hab
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hv : P / (2 * x) ≠ 0 := by positivity
      exact ((hasDerivAt_inv hv).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v => by simp [pfxQ1, div_eq_mul_inv]))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1.le
      have hv3 : 3 ≤ P / (2 * x) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hx.2]
      have hv0 : 0 < P / (2 * x) := by positivity
      set v := P / (2 * x)
      have hL : v * (2 * -(v ^ 2)⁻¹) + (v - 1 / 2) * pfxQ1 v = 2 - 3 / v := by
        unfold pfxQ1
        field_simp
        ring
      rw [hL]
      have : 3 / v ≤ 1 := (div_le_one hv0).mpr hv3
      linarith) hc
  linarith

private lemma pfx_maj_slope_two {P a b c : ℝ} (hP : 0 < P) (ha : P / 6 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * P) (hc : ∀ x ∈ Set.Ioo a b, c ≤ pfxIntegrand P x) :
    c * (b - a) ≤ pfxMaj P b - pfxMaj P a := by
  rw [pfx_maj_two (ha.trans hab) hb, pfx_maj_two ha (hab.trans hb)]
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h := pfx_phi_slope (P := P) (q := pfxPoly) (q' := pfxPolyDeriv) ha0 hab
    (fun x _ => pfx_hasDerivAt_poly _)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1.le
      apply pfx_poly_L_ge
      · rw [le_div_iff₀ (by positivity)]
        linarith [hx.2]
      · rw [div_le_iff₀ (by positivity)]
        linarith [hx.1]) hc
  linarith

private lemma pfx_maj_slope_three {P a b c : ℝ} (hP : 0 < P) (ha : 2 * P ≤ a) (hab : a ≤ b)
    (hc : ∀ x ∈ Set.Ioo a b, c ≤ pfxIntegrand P x) :
    c * (b - a) ≤ pfxMaj P b - pfxMaj P a := by
  rw [pfx_maj_three hP (ha.trans hab), pfx_maj_three hP ha]
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h := pfx_phi_slope (P := P) (q := pfxQ3) (q' := fun v => 2 * Real.exp (1 / 4 - v)) ha0 hab
    (fun x _ => by
      have h := (((hasDerivAt_id (P / (2 * x))).const_sub (1 / 4 : ℝ)).exp).const_mul (-2 : ℝ)
      convert h using 1
      · funext y
        simp only [pfxQ3, id]
      · simp only [id]
        ring)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1.le
      have hv : P / (2 * x) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hx.1]
      have hL : P / (2 * x) * (2 * Real.exp (1 / 4 - P / (2 * x))) +
          (P / (2 * x) - 1 / 2) * pfxQ3 (P / (2 * x)) = Real.exp (1 / 4 - P / (2 * x)) := by
        unfold pfxQ3
        ring
      rw [hL]
      exact Real.one_le_exp (by linarith)) hc
  linarith

private lemma pfx_maj_slope_upper {P a b c : ℝ} (hP : 0 < P) (ha : P / 6 ≤ a) (hab : a ≤ b)
    (hc : ∀ x ∈ Set.Ioo a b, c ≤ pfxIntegrand P x) :
    c * (b - a) ≤ pfxMaj P b - pfxMaj P a := by
  by_cases hb : b ≤ 2 * P
  · exact pfx_maj_slope_two hP ha hab hb hc
  by_cases ha2 : 2 * P ≤ a
  · exact pfx_maj_slope_three hP ha2 hab hc
  push Not at hb ha2
  have h1 := pfx_maj_slope_two hP ha ha2.le le_rfl fun x hx => hc x ⟨hx.1, hx.2.trans hb⟩
  have h2 := pfx_maj_slope_three hP le_rfl hb.le fun x hx => hc x ⟨ha2.trans hx.1, hx.2⟩
  linarith

private lemma pfx_maj_slope {P a b c : ℝ} (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b)
    (hc : ∀ x ∈ Set.Ioo a b, c ≤ pfxIntegrand P x) :
    c * (b - a) ≤ pfxMaj P b - pfxMaj P a := by
  by_cases ha6 : P / 6 ≤ a
  · exact pfx_maj_slope_upper hP ha6 hab hc
  by_cases hb6 : b ≤ P / 6
  · exact pfx_maj_slope_one hP ha hab hb6 hc
  push Not at ha6 hb6
  have h1 := pfx_maj_slope_one hP ha ha6.le le_rfl fun x hx => hc x ⟨hx.1, hx.2.trans hb6⟩
  have h2 := pfx_maj_slope_upper hP le_rfl hb6.le fun x hx => hc x ⟨ha6.trans hx.1, hx.2⟩
  linarith

private lemma pfx_maj_mono {P a b : ℝ} (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b) :
    pfxMaj P a ≤ pfxMaj P b := by
  have h := pfx_maj_slope (c := 0) hP ha hab fun x _ => pfx_integrand_nonneg P x
  linarith

private lemma pfx_integrand_antitoneOn {P : ℝ} (hP : 0 < P) :
    AntitoneOn (pfxIntegrand P) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  unfold pfxIntegrand
  have hexp : Real.exp (P / (2 * y)) ≤ Real.exp (P / (2 * x)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hP.le (by linarith) (by linarith)
  have hsqrt : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  calc
    Real.exp (P / (2 * y)) / Real.sqrt y
        ≤ Real.exp (P / (2 * x)) / Real.sqrt y :=
          div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg y)
    _ ≤ Real.exp (P / (2 * x)) / Real.sqrt x :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hsqrt_pos hsqrt

private lemma pfx_integrand_le_maj_diff {P : ℝ} (hP : 0 < P) {m : ℕ} (hm : 2 ≤ m) :
    pfxIntegrand P (m : ℝ) ≤ pfxMaj P (m : ℝ) - pfxMaj P ((m - 1 : ℕ) : ℝ) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < m - 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hab : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by rw [hcast]; linarith
  have h := pfx_maj_slope hP hm1_pos hab fun x hx =>
    pfx_integrand_antitoneOn hP (lt_trans hm1_pos hx.1) (lt_of_lt_of_le hm1_pos hab) hx.2.le
  have hba : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by rw [hcast]; ring
  rwa [hba, mul_one] at h

private lemma pfx_phi_three_eq (P x : ℝ) :
    pfxPhi P pfxQ3 x = 2 * Real.exp (1 / 4) * Real.sqrt x := by
  unfold pfxPhi pfxQ3
  have h : Real.exp (P / (2 * x)) * Real.exp (1 / 4 - P / (2 * x)) = Real.exp (1 / 4) := by
    rw [← Real.exp_add]
    ring_nf
  linear_combination (2 * Real.sqrt x) * h

private lemma pfx_sqrt_one_third_le : Real.sqrt (1 / 3) ≤ 5774 / 10000 := by
  have h := Real.sqrt_le_sqrt (show (1 / 3 : ℝ) ≤ (5774 / 10000) ^ 2 by norm_num)
  rwa [Real.sqrt_sq (by norm_num)] at h

private lemma pfx_mid_total_le {P : ℝ} (hP : 0 < P) :
    pfxPhi P pfxPoly (2 * P) - pfxPhi P pfxPoly (P / 6) ≤ Real.sqrt (P / 2) * (91 / 10) := by
  have h1 : P / (2 * (2 * P)) = 1 / 4 := by field_simp; ring
  have h2 : P / (2 * (P / 6)) = 3 := by field_simp; ring
  have hs1 : Real.sqrt (2 * P) = 2 * Real.sqrt (P / 2) := by
    rw [show 2 * P = 2 ^ 2 * (P / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (P / 6) = Real.sqrt (P / 2) * Real.sqrt (1 / 3) := by
    rw [show P / 6 = P / 2 * (1 / 3) by ring, Real.sqrt_mul (by positivity)]
  unfold pfxPhi
  rw [h1, h2, hs1, hs2, pfx_poly_quarter, pfx_poly_three]
  have hX := pfx_exp_quarter_lt
  have hY := pfx_exp_three_lt
  have hr := pfx_sqrt_one_third_le
  have hr0 := Real.sqrt_nonneg (1 / 3)
  have hY0 := (Real.exp_pos 3).le
  have hs := Real.sqrt_nonneg (P / 2)
  have hrY : Real.sqrt (1 / 3) * Real.exp 3 ≤ 5774 / 10000 * (200856 / 10000) :=
    mul_le_mul hr hY.le hY0 (by norm_num)
  have hin : 2 * Real.exp (1 / 4) * (9425894991 / 8192000000) +
      Real.sqrt (1 / 3) * Real.exp 3 * (132161 / 250000) ≤ 91 / 10 := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hin hs]

private lemma pfx_neg_phi_one_eq {P u_cut : ℝ} (hP : 0 < P) (hu0 : 0 < u_cut) :
    -pfxPhi P pfxQ1 (P / u_cut) =
      Real.sqrt (P / 2) * (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2)) := by
  unfold pfxPhi pfxQ1
  have harg : P / (2 * (P / u_cut)) = u_cut / 2 := by
    field_simp [hP.ne', hu0.ne']
  rw [harg, neg_neg]
  have hrpow : (u_cut / 2) ^ ((3 : ℝ) / 2) = (u_cut / 2) * Real.sqrt (u_cut / 2) := by
    have h32 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h32, Real.rpow_add (by positivity : (0 : ℝ) < u_cut / 2), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrpow, Real.sqrt_div hP.le u_cut, Real.sqrt_div hP.le 2, Real.sqrt_div hu0.le 2]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqu_ne : Real.sqrt u_cut ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
  field_simp

private lemma pfx_phi_one_nonpos {P x : ℝ} (hP : 0 < P) (hx : 0 < x) : pfxPhi P pfxQ1 x ≤ 0 := by
  unfold pfxPhi pfxQ1
  have : 0 ≤ Real.sqrt x * Real.exp (P / (2 * x)) * (2 / (P / (2 * x))) := by positivity
  linarith

private lemma pfx_maj_diff_le {P u_cut a b : ℝ} (hP : 0 < P) (hu : 6 < u_cut)
    (ha : P / u_cut < a) (hb : 0 < b) :
    pfxMaj P b - pfxMaj P a ≤
      Real.sqrt (P / 2) *
        (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
          2 * Real.exp (1 / 4) * Real.sqrt (2 * b / P)) := by
  have hu0 : 0 < u_cut := by linarith
  have hPu_pos : 0 < P / u_cut := div_pos hP hu0
  have hPu_le : P / u_cut ≤ P / 6 := (div_lt_div_of_pos_left hP (by norm_num) hu).le
  have hmono : pfxMaj P (P / u_cut) ≤ pfxMaj P a := pfx_maj_mono hP hPu_pos ha.le
  rw [pfx_maj_one hPu_le] at hmono
  have h16 := pfx_phi_one_nonpos hP (show 0 < P / 6 by positivity)
  have hb' : pfxMaj P b ≤ (pfxPhi P pfxPoly (2 * P) - pfxPhi P pfxPoly (P / 6)) +
      pfxPhi P pfxQ3 b := by
    have hmb := pfx_maj_mono hP hb (le_max_left b (2 * P))
    rw [pfx_maj_three hP (le_max_right b (2 * P))] at hmb
    rw [pfx_phi_three_eq] at hmb ⊢
    rw [pfx_phi_three_eq] at hmb
    have hsb := Real.sqrt_nonneg b
    have hs2 := Real.sqrt_nonneg (2 * P)
    have he := (Real.exp_pos (1 / 4)).le
    rcases le_total b (2 * P) with h | h
    · rw [max_eq_right h, sub_self] at hmb
      nlinarith [mul_nonneg he hsb]
    · rw [max_eq_left h] at hmb
      nlinarith [mul_nonneg he hs2]
  have hmid := pfx_mid_total_le hP
  have hone := pfx_neg_phi_one_eq hP hu0
  have hthree : pfxPhi P pfxQ3 b =
      Real.sqrt (P / 2) * (2 * Real.exp (1 / 4) * Real.sqrt (2 * b / P)) := by
    rw [pfx_phi_three_eq]
    have hmul : Real.sqrt (P / 2) * Real.sqrt (2 * b / P) = Real.sqrt b := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ P / 2)]
      congr 1
      field_simp
    rw [← hmul]
    ring
  rw [mul_add, mul_add]
  linarith

private lemma pfx_sum_Icc_sub_pred {a b : ℕ} (hab : a ≤ b) (H : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc a b, (H m - H (m - 1)) = H b - H (a - 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc a k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma pfx_tail_sum_le {M_tot : ℕ} {P u_cut : ℝ} (hu : 6 < u_cut) (hP : u_cut ≤ P) :
    ∑ m ∈ Finset.Icc (Nat.floor (P / u_cut) + 2) M_tot,
        Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ) ≤
      Real.sqrt (P / 2) *
        (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
          2 * Real.exp (1 / 4) * Real.sqrt (2 * (M_tot : ℝ) / P)) := by
  have hu0 : 0 < u_cut := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le hu0 hP
  set m₀ : ℕ := Nat.floor (P / u_cut)
  by_cases hle : m₀ + 2 ≤ M_tot
  · have hstep :
        ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
            Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ) ≤
          ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
            (pfxMaj P (m : ℝ) - pfxMaj P ((m - 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := by
        have := (Finset.mem_Icc.mp hm).1
        omega
      exact pfx_integrand_le_maj_diff hP0 hm2
    have htelesc :
        ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
            (pfxMaj P (m : ℝ) - pfxMaj P ((m - 1 : ℕ) : ℝ)) =
          pfxMaj P (M_tot : ℝ) - pfxMaj P ((m₀ + 1 : ℕ) : ℝ) := by
      have h := pfx_sum_Icc_sub_pred (a := m₀ + 2) (b := M_tot) hle
        (fun k => pfxMaj P (k : ℝ))
      simpa using h
    have ha : P / u_cut < ((m₀ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (P / u_cut)
    have hb : (0 : ℝ) < (M_tot : ℝ) := by
      exact_mod_cast (by omega : 0 < M_tot)
    exact le_trans hstep (htelesc ▸ pfx_maj_diff_le hP0 hu ha hb)
  · have hempty : Finset.Icc (m₀ + 2) M_tot = ∅ := Finset.Icc_eq_empty hle
    rw [hempty, Finset.sum_empty]
    positivity

private lemma pfx_prefix_sqrt_sum_le_0431 {M_tot : ℕ} {C_k P u_cut : ℝ} (q : ℕ → ℝ)
    (hCk : 0 ≤ C_k) (hu : 6 < u_cut) (hP : u_cut ≤ P)
    (hq_nonneg : ∀ m ∈ Finset.Icc 1 M_tot, 0 ≤ q m)
    (hq_bound : ∀ m ∈ Finset.Icc 1 M_tot,
      q m ≤ (C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) :
    ∑ m ∈ Finset.Icc 1 M_tot, Real.sqrt (q m) ≤
      Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m) +
        Real.sqrt C_k *
          (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
            Real.sqrt (P / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
                2 * Real.exp (1 / 4) * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
  have hu0 : 0 < u_cut := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le hu0 hP
  have hPu_nonneg : 0 ≤ P / u_cut := div_nonneg hP0.le hu0.le
  set m₀ : ℕ := Nat.floor (P / u_cut)
  have hm₀_le : (m₀ : ℝ) ≤ P / u_cut := Nat.floor_le hPu_nonneg
  have htr_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 M_tot, q m :=
    Finset.sum_nonneg hq_nonneg
  have hcs_aux : ∀ k : ℕ, k ≤ M_tot → k ≤ m₀ →
      ∑ m ∈ Finset.Icc 1 k, Real.sqrt (q m) ≤
        Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m) := by
    intro k hkM hkm₀
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k)
      (fun _ => (1 : ℝ)) (fun m => Real.sqrt (q m))
    have hcard : ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) ^ 2 = (k : ℝ) := by
      simp [Nat.card_Icc]
    have hsq_sum :
        ∑ m ∈ Finset.Icc 1 k, (Real.sqrt (q m)) ^ 2 = ∑ m ∈ Finset.Icc 1 k, q m := by
      refine Finset.sum_congr rfl fun m hm => Real.sq_sqrt ?_
      exact hq_nonneg m (Finset.Icc_subset_Icc_right hkM hm)
    have hsum_le : ∑ m ∈ Finset.Icc 1 k, q m ≤ ∑ m ∈ Finset.Icc 1 M_tot, q m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkM)
        fun m hm _ => hq_nonneg m hm
    have hk_le : (k : ℝ) ≤ P / u_cut := le_trans (by exact_mod_cast hkm₀) hm₀_le
    have hsq_le :
        (∑ m ∈ Finset.Icc 1 k, Real.sqrt (q m)) ^ 2 ≤
          (P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m := by
      have h1 : (∑ m ∈ Finset.Icc 1 k, Real.sqrt (q m)) ^ 2 ≤
          (k : ℝ) * ∑ m ∈ Finset.Icc 1 k, q m := by
        simpa [hcard, hsq_sum] using hcs
      exact le_trans h1 (mul_le_mul hk_le hsum_le (Finset.sum_nonneg fun m hm =>
        hq_nonneg m (Finset.Icc_subset_Icc_right hkM hm)) hPu_nonneg)
    exact Real.le_sqrt_of_sq_le hsq_le
  by_cases hM : M_tot ≤ m₀
  · have h1 := hcs_aux M_tot le_rfl hM
    have h2 : 0 ≤ Real.sqrt C_k *
        (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
          Real.sqrt (P / 2) *
            (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
              2 * Real.exp (1 / 4) * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
      positivity
    linarith
  · push Not at hM
    have hprefix : ∑ m ∈ Finset.Icc 1 m₀, Real.sqrt (q m) ≤
        Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m) :=
      hcs_aux m₀ hM.le le_rfl
    have hsplit1 :
        ∑ m ∈ Finset.Icc 1 M_tot, Real.sqrt (q m) =
          (∑ m ∈ Finset.Icc 1 m₀, Real.sqrt (q m)) +
            Real.sqrt (q (m₀ + 1)) +
            ∑ m ∈ Finset.Icc (m₀ + 2) M_tot, Real.sqrt (q m) := by
      have hA : Finset.Icc 1 M_tot = Finset.Icc 1 m₀ ∪ Finset.Icc (m₀ + 1) M_tot := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisjA : Disjoint (Finset.Icc 1 m₀) (Finset.Icc (m₀ + 1) M_tot) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2
        omega
      have hB : Finset.Icc (m₀ + 1) M_tot =
          insert (m₀ + 1) (Finset.Icc (m₀ + 2) M_tot) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmemB : m₀ + 1 ∉ Finset.Icc (m₀ + 2) M_tot := by
        simp only [Finset.mem_Icc]
        omega
      rw [hA, Finset.sum_union hdisjA, hB, Finset.sum_insert hnotmemB, add_assoc]
    have hsqrt_exp : ∀ t : ℝ, Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
      intro t
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      ring_nf
    have hterm_m0_1 :
        Real.sqrt (q (m₀ + 1)) ≤
          Real.sqrt C_k * (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2)) := by
      have hmem : m₀ + 1 ∈ Finset.Icc 1 M_tot := Finset.mem_Icc.mpr ⟨by omega, hM⟩
      have hbd := hq_bound (m₀ + 1) hmem
      have hm1_gt : P / u_cut < ((m₀ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (P / u_cut)
      have hm1_pos : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := lt_trans (div_pos hP0 hu0) hm1_gt
      have hinv_le : (((m₀ + 1 : ℕ) : ℝ))⁻¹ ≤ u_cut / P := by
        have h1 : (P / u_cut)⁻¹ = u_cut / P := inv_div P u_cut
        rw [← h1]
        exact inv_anti₀ (div_pos hP0 hu0) hm1_gt.le
      have hdiv_le : P / ((m₀ + 1 : ℕ) : ℝ) ≤ u_cut := by
        rw [div_le_iff₀ hm1_pos]
        have := (div_lt_iff₀ hu0).mp hm1_gt
        linarith
      have hq_le' : q (m₀ + 1) ≤ C_k * (u_cut / P) * Real.exp u_cut := by
        calc
          q (m₀ + 1) ≤ (C_k / ((m₀ + 1 : ℕ) : ℝ)) * Real.exp (P / ((m₀ + 1 : ℕ) : ℝ)) := hbd
          _ = C_k * (((m₀ + 1 : ℕ) : ℝ))⁻¹ * Real.exp (P / ((m₀ + 1 : ℕ) : ℝ)) := by
                rw [div_eq_mul_inv]
          _ ≤ C_k * (u_cut / P) * Real.exp u_cut := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hinv_le hCk
                · exact Real.exp_le_exp.mpr hdiv_le
                · positivity
                · positivity
      calc
        Real.sqrt (q (m₀ + 1)) ≤ Real.sqrt (C_k * (u_cut / P) * Real.exp u_cut) :=
          Real.sqrt_le_sqrt hq_le'
        _ = Real.sqrt C_k * (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2)) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ C_k * (u_cut / P)),
            Real.sqrt_mul hCk, hsqrt_exp, mul_assoc]
    have htail :
        ∑ m ∈ Finset.Icc (m₀ + 2) M_tot, Real.sqrt (q m) ≤
          Real.sqrt C_k *
            (Real.sqrt (P / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
                2 * Real.exp (1 / 4) * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
      have hpt :
          ∑ m ∈ Finset.Icc (m₀ + 2) M_tot, Real.sqrt (q m) ≤
            Real.sqrt C_k *
              ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
                Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmem : m ∈ Finset.Icc 1 M_tot := by
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        have hbd := hq_bound m hmem
        have h1 : Real.sqrt (q m) ≤ Real.sqrt ((C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) :=
          Real.sqrt_le_sqrt hbd
        have h2 :
            Real.sqrt ((C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) =
              Real.sqrt C_k * (Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ)) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ C_k / (m : ℝ)),
            Real.sqrt_div hCk, hsqrt_exp]
          have hdiv : P / (m : ℝ) / 2 = P / (2 * (m : ℝ)) := by
            rw [div_div, mul_comm]
          rw [hdiv]
          ring
        linarith
      exact le_trans hpt
        (mul_le_mul_of_nonneg_left (pfx_tail_sum_le hu hP) (Real.sqrt_nonneg C_k))
    rw [hsplit1]
    linarith

/-- The sequence-level prefix bound with bracket `B M`, as a predicate. -/
private def pfxSeqBound (C_k P u_cut : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ (M : ℕ) (q : ℕ → ℝ), (∀ m ∈ Finset.Icc 1 M, 0 ≤ q m) →
    (∀ m ∈ Finset.Icc 1 M, q m ≤ (C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) →
    ∑ m ∈ Finset.Icc 1 M, Real.sqrt (q m) ≤
      Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M, q m) + Real.sqrt C_k * B M

private lemma pfx_support_of_perm {n : ℕ} {C_k P u_cut : ℝ}
    (H_tot : Finset (Fin n)) (q d : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (B : ℕ → ℝ) (hseq : pfxSeqBound C_k P u_cut B)
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_supp : ∀ i, i ∉ H_tot → q i = 0)
    (hq_le : ∀ i ∈ H_tot, q i ≤ d i)
    (hd_anti : Antitone (d ∘ σ))
    (hd_bound : ∀ j : Fin n,
      d (σ j) ≤ (C_k / ((j : ℕ) + 1 : ℝ)) * Real.exp (P / ((j : ℕ) + 1 : ℝ))) :
    ∑ i : Fin n, Real.sqrt (q i) ≤
      Real.sqrt ((P / u_cut) * ∑ i : Fin n, q i) + Real.sqrt C_k * B H_tot.card := by
  let S : Finset (Fin n) := H_tot.map σ.symm.toEmbedding
  have hScard : S.card = H_tot.card := Finset.card_map _
  let e : Fin H_tot.card ≃o S := S.orderIsoOfFin hScard
  let idx : ℕ → Option (Fin n) := fun m =>
    if h : 1 ≤ m ∧ m ≤ H_tot.card then some (σ (e ⟨m - 1, by omega⟩).val) else none
  let q_ord : ℕ → ℝ := fun m =>
    match idx m with
    | some i => q i
    | none => 0
  have hstrict : StrictMono fun k : Fin H_tot.card => ((e k).val : ℕ) := by
    intro a b hab
    exact e.strictMono hab
  have hge : ∀ k : Fin H_tot.card, (k : ℕ) ≤ ((e k).val : ℕ) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : ((e ⟨k, by omega⟩).val : ℕ) < ((e ⟨k + 1, hk⟩).val : ℕ) :=
        hstrict (show (⟨k, by omega⟩ : Fin H_tot.card) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      have hprev := ih (by omega)
      dsimp at hprev ⊢
      omega
  have hmem_H : ∀ k : Fin H_tot.card, σ (e k).val ∈ H_tot := by
    intro k
    have hS : (e k).val ∈ S := (e k).property
    rcases Finset.mem_map.mp hS with ⟨a, ha, hEq⟩
    have : σ (e k).val = a := by
      simpa using congrArg σ hEq.symm
    rwa [this]
  have hsum_eq : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ i : Fin n, f (q i) = ∑ m ∈ Finset.Icc 1 H_tot.card, f (q_ord m) := by
    intro f hf0
    have h1 : ∑ i : Fin n, f (q i) = ∑ i ∈ H_tot, f (q i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ H_tot)
      intro i _ hi
      rw [hq_supp i hi, hf0]
    rw [h1]
    have h2 : ∑ i ∈ H_tot, f (q i) = ∑ k : Fin H_tot.card, f (q (σ (e k).val)) := by
      have hmap : ∑ i ∈ H_tot, f (q i) = ∑ j ∈ S, f (q (σ j)) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hmap]
      symm
      refine Finset.sum_bij (fun (k : Fin H_tot.card) _ => (e k).val)
        (fun k _ => (e k).property)
        (fun a _ b _ h => e.injective (Subtype.ext h))
        (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [h2]
    symm
    refine Finset.sum_bij
      (fun m hm => (⟨m - 1, by
        have := Finset.mem_Icc.mp hm
        omega⟩ : Fin H_tot.card))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have hval := congrArg Fin.val h
        dsimp at hval
        omega)
      (fun k _ => ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        apply Fin.ext
        simp⟩)
      (fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        simp [q_ord, idx, hm'.1, hm'.2])
  have hsqrt_sum : ∑ i : Fin n, Real.sqrt (q i) =
      ∑ m ∈ Finset.Icc 1 H_tot.card, Real.sqrt (q_ord m) :=
    hsum_eq Real.sqrt Real.sqrt_zero
  have hq_sum : ∑ i : Fin n, q i = ∑ m ∈ Finset.Icc 1 H_tot.card, q_ord m :=
    hsum_eq id rfl
  rw [hsqrt_sum, hq_sum]
  refine hseq H_tot.card q_ord ?_ ?_
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    simp only [q_ord, idx, hm'.1, hm'.2, and_self, ↓reduceDIte]
    exact hq_nonneg _
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    simp only [q_ord, idx, hm'.1, hm'.2, and_self, ↓reduceDIte]
    set k : Fin H_tot.card := ⟨m - 1, by omega⟩
    have hm_le_n : m - 1 < n := lt_of_le_of_lt (hge k) (e k).val.isLt
    set j₀ : Fin n := ⟨m - 1, hm_le_n⟩
    have hj_le : j₀ ≤ (e k).val := hge k
    have hj_cast : ((j₀ : ℕ) + 1 : ℝ) = (m : ℝ) := by
      have : j₀.val + 1 = m := by
        dsimp [j₀]
        omega
      exact_mod_cast this
    calc
      q (σ (e k).val) ≤ d (σ (e k).val) := hq_le _ (hmem_H k)
      _ ≤ d (σ j₀) := hd_anti hj_le
      _ ≤ (C_k / ((j₀ : ℕ) + 1 : ℝ)) * Real.exp (P / ((j₀ : ℕ) + 1 : ℝ)) := hd_bound j₀
      _ = (C_k / (m : ℝ)) * Real.exp (P / (m : ℝ)) := by rw [hj_cast]

private lemma pfx_support_of_min_le {n : ℕ} {C_k P u_cut : ℝ}
    (H_tot : Finset (Fin n)) (q d : Fin n → ℝ)
    (B : ℕ → ℝ) (hseq : pfxSeqBound C_k P u_cut B)
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_supp : ∀ i, i ∉ H_tot → q i = 0)
    (hq_le : ∀ i ∈ H_tot, q i ≤ d i)
    (hd_bound : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ i ∈ S, d i ≤ (C_k / (S.card : ℝ)) * Real.exp (P / (S.card : ℝ))) :
    ∑ i : Fin n, Real.sqrt (q i) ≤
      Real.sqrt ((P / u_cut) * ∑ i : Fin n, q i) + Real.sqrt C_k * B H_tot.card := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => OrderDual.toDual (d i))
  have hd_anti : Antitone (d ∘ σ) := by
    intro a b hab
    exact Tuple.monotone_sort (fun i => OrderDual.toDual (d i)) hab
  refine pfx_support_of_perm H_tot q d σ B hseq hq_nonneg hq_supp hq_le
    hd_anti ?_
  intro j
  let pref : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k ≤ j
  let S : Finset (Fin n) := pref.map σ.toEmbedding
  have hpref_card : pref.card = (j : ℕ) + 1 := by
    have hbij : pref = (Finset.Iic j) := by
      ext k
      simp [pref]
    rw [hbij, Fin.card_Iic]
  have hScard : S.card = (j : ℕ) + 1 := by
    rw [Finset.card_map, hpref_card]
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hScard]
    omega
  rcases hd_bound S hSne with ⟨i, hiS, hid⟩
  rcases Finset.mem_map.mp hiS with ⟨k, hk, rfl⟩
  have hkj : k ≤ j := (Finset.mem_filter.mp hk).2
  have hd_le : d (σ j) ≤ d (σ k) := hd_anti hkj
  rw [hScard] at hid
  push_cast at hid
  exact le_trans hd_le hid


private lemma pfx_gram_of_seq {n k : ℕ} {A Q Q_tot : Matrix (Fin n) (Fin n) ℂ}
    {U : Matrix (Fin n) (Fin k) ℂ} {H_tot : Finset (Fin n)} {u_cut : ℝ} (B : ℕ → ℝ)
    (hseq : pfxSeqBound (Real.exp (1 + Real.eulerMascheroniConstant) * k)
      (Real.log A.permanent.re) u_cut B)
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef)
    (hQU : Q = U * Uᴴ) (hQtot : Q_tot.PosSemidef) (hle : ∀ i, (Q_tot i i).re ≤ (Q i i).re)
    (hsupp : ∀ i, (Q_tot i i).re ≠ 0 → i ∈ H_tot) :
    ∑ i, Real.sqrt (Q_tot i i).re ≤
      Real.sqrt (Real.log A.permanent.re / u_cut * Q_tot.trace.re) +
        Real.sqrt (Real.exp (1 + Real.eulerMascheroniConstant) * k) * B H_tot.card := by
  have htr : ∑ i : Fin n, (Q_tot i i).re = Q_tot.trace.re := by
    simp [Matrix.trace, Complex.re_sum]
  rw [← htr]
  refine pfx_support_of_min_le H_tot (fun i => (Q_tot i i).re) (fun i => (Q i i).re) B hseq
    (fun i => (Complex.nonneg_iff.mp (hQtot.diag_nonneg (i := i))).1)
    (fun i hi => by
      by_contra h
      exact hi (hsupp i h))
    (fun i _ => hle i) ?_
  intro S hS
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => (Q i i).re) hS
  refine ⟨i, hi, ?_⟩
  by_cases hpos : 0 < (Q i i).re
  · exact le_of_prefix_diag hA hdiag hAQ hQU rfl (Finset.card_pos.mpr hS) hpos hmin
  · push Not at hpos
    refine le_trans hpos ?_
    positivity

/-- Unified prefix `∑ √(Q_tot)_ii` bound for a Gram-dominated diagonal, with the
sharp factor `√(P / 2)`, where `P = log per A`. If `A` is a PSD correlation matrix with
`A ≽ Q = U Uᴴ` (`rank Q ≤ k`), and the PSD matrix `Q_tot` has diagonal dominated by that of `Q`
and supported on `H_tot` with `|H_tot| = M_tot`, then for `6 < u_cut ≤ P` the sum
`∑ i, √((Q_tot)_ii)` is at most the Cauchy–Schwarz prefix term plus `√(e^{1+γ} k)` times the
explicit tail bracket. -/
theorem unified_prefix_sqrt_sum_le_0423_of_gram {n k M_tot : ℕ}
    {A Q Q_tot : Matrix (Fin n) (Fin n) ℂ} {U : Matrix (Fin n) (Fin k) ℂ}
    {H_tot : Finset (Fin n)} {u_cut : ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef)
    (hQU : Q = U * Uᴴ) (hQtot : Q_tot.PosSemidef) (hle : ∀ i, (Q_tot i i).re ≤ (Q i i).re)
    (hsupp : ∀ i, (Q_tot i i).re ≠ 0 → i ∈ H_tot) (hM : H_tot.card = M_tot)
    (hM1 : 1 ≤ M_tot) (_hP : 0 < Real.log A.permanent.re) (hu : 6 < u_cut)
    (huP : u_cut ≤ Real.log A.permanent.re) :
    ∑ i, Real.sqrt (Q_tot i i).re ≤
      Real.sqrt (Real.log A.permanent.re / u_cut * Q_tot.trace.re) +
        Real.sqrt (Real.exp (1 + Real.eulerMascheroniConstant) * k) *
          (Real.sqrt (u_cut / Real.log A.permanent.re) * Real.exp (u_cut / 2) +
            Real.sqrt (Real.log A.permanent.re / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / Real.log A.permanent.re))) := by
  subst hM
  exact pfx_gram_of_seq _
    (fun _ q h1 h2 => prefix_sqrt_sum_le_sharp q (by positivity) hu huP h1 h2)
    hA hdiag hAQ hQU hQtot hle hsupp

/-- Variant of `unified_prefix_sqrt_sum_le_0423_of_gram` with the `v₀ = 1/4` split tail: the
`v`-integral is split at `v = 1/4` and `v = 3`, replacing `2 e^3 √(2 M_tot / P)` by
`9.1 + 2 e^{1/4} √(2 M_tot / P)`. -/
theorem unified_prefix_sqrt_sum_le_0431_of_gram {n k M_tot : ℕ}
    {A Q Q_tot : Matrix (Fin n) (Fin n) ℂ} {U : Matrix (Fin n) (Fin k) ℂ}
    {H_tot : Finset (Fin n)} {u_cut : ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef)
    (hQU : Q = U * Uᴴ) (hQtot : Q_tot.PosSemidef) (hle : ∀ i, (Q_tot i i).re ≤ (Q i i).re)
    (hsupp : ∀ i, (Q_tot i i).re ≠ 0 → i ∈ H_tot) (hM : H_tot.card = M_tot)
    (hM1 : 1 ≤ M_tot) (_hP : 0 < Real.log A.permanent.re) (hu : 6 < u_cut)
    (huP : u_cut ≤ Real.log A.permanent.re) :
    ∑ i, Real.sqrt (Q_tot i i).re ≤
      Real.sqrt (Real.log A.permanent.re / u_cut * Q_tot.trace.re) +
        Real.sqrt (Real.exp (1 + Real.eulerMascheroniConstant) * k) *
          (Real.sqrt (u_cut / Real.log A.permanent.re) * Real.exp (u_cut / 2) +
            Real.sqrt (Real.log A.permanent.re / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
                2 * Real.exp (1 / 4) *
                  Real.sqrt (2 * (M_tot : ℝ) / Real.log A.permanent.re))) := by
  subst hM
  exact pfx_gram_of_seq _
    (fun _ q h1 h2 => pfx_prefix_sqrt_sum_le_0431 q (by positivity) hu huP h1 h2)
    hA hdiag hAQ hQU hQtot hle hsupp

end CgsPartPrefix

section CgsPartLayerCake

open Set Finset Matrix
open scoped ComplexOrder

/-- Potential `min(q, t) + t log(max(q, t) / t)` whose right derivative in `t` is
`log(max(q, t)) - log t`. -/
private noncomputable def lyrPsi (q t : ℝ) : ℝ :=
  min q t + t * (Real.log (max q t) - Real.log t)

private theorem lyrPsi_hasDerivWithinAt {q x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (lyrPsi q) (Real.log (max q x) - Real.log x) (Ici x) x := by
  rcases lt_or_ge x q with hxq | hqx
  · have hd : HasDerivAt (fun t => t + t * (Real.log q - Real.log t))
        (Real.log q - Real.log x) x := by
      have := (hasDerivAt_id x).add ((hasDerivAt_id x).mul
        ((hasDerivAt_const x (Real.log q)).sub (Real.hasDerivAt_log hx.ne')))
      convert this using 1
      · ext t; simp
      change Real.log q - Real.log x = 1 + (1 * (Real.log q - Real.log x) + x * (0 - x⁻¹))
      field_simp
      ring
    have hev : lyrPsi q =ᶠ[nhds x] fun t => t + t * (Real.log q - Real.log t) := by
      filter_upwards [eventually_lt_nhds hxq] with t ht
      simp [lyrPsi, min_eq_right ht.le, max_eq_left ht.le]
    rw [max_eq_left hxq.le]
    exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
  · rw [max_eq_right hqx, sub_self]
    refine (hasDerivWithinAt_const x (Ici x) q).congr (fun t ht => ?_) ?_
    · have : q ≤ t := hqx.trans ht
      simp [lyrPsi, min_eq_left this, max_eq_right this]
    · simp [lyrPsi, min_eq_left hqx, max_eq_right hqx]

private theorem lyrPsi_continuousAt {q x : ℝ} (hx : 0 < x) : ContinuousAt (lyrPsi q) x := by
  unfold lyrPsi
  have h1 : ContinuousAt (fun t => Real.log (max q t)) x :=
    (continuous_const.max continuous_id).continuousAt.log
      (lt_of_lt_of_le hx (le_max_right q x)).ne'
  exact (continuous_const.min continuous_id).continuousAt.add
    (continuousAt_id.mul (h1.sub (Real.continuousAt_log hx.ne')))

/-- Integrated form of `G(t) ≤ c / t + P`. -/
private theorem lyrPsi_sum_le {n : ℕ} (q : Fin n → ℝ) {c P t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ ≤ t₂)
    (hG : ∀ t, 0 < t → ∑ i, (Real.log (max (q i) t) - Real.log t) ≤ c / t + P) :
    ∑ i, lyrPsi (q i) t₂ ≤
      ∑ i, lyrPsi (q i) t₁ + c * (Real.log t₂ - Real.log t₁) + P * (t₂ - t₁) := by
  have hpos : ∀ x ∈ Icc t₁ t₂, 0 < x := fun x hx => ht₁.trans_le hx.1
  have hpos' : ∀ x ∈ Ico t₁ t₂, 0 < x := fun x hx => ht₁.trans_le hx.1
  refine image_le_of_deriv_right_le_deriv_boundary (f := fun t => ∑ i, lyrPsi (q i) t)
    (f' := fun t => ∑ i, (Real.log (max (q i) t) - Real.log t))
    (B := fun t => ∑ i, lyrPsi (q i) t₁ + c * (Real.log t - Real.log t₁) + P * (t - t₁))
    (B' := fun t => c * t⁻¹ + P) ?_ ?_ ?_ ?_ ?_ ?_ ⟨ht, le_rfl⟩
  · exact continuousOn_finsetSum _ fun i _ x hx =>
      (lyrPsi_continuousAt (hpos x hx)).continuousWithinAt
  · intro x hx
    exact HasDerivWithinAt.fun_sum fun i _ => lyrPsi_hasDerivWithinAt (hpos' x hx)
  · simp
  · intro x hx
    have := Real.continuousAt_log (hpos x hx).ne'
    fun_prop
  · intro x hx
    have := ((((Real.hasDerivAt_log (hpos' x hx).ne').sub_const (Real.log t₁)).const_mul c).add
      (((hasDerivAt_id x).sub_const t₁).const_mul P)).const_add (∑ i, lyrPsi (q i) t₁)
    convert this.hasDerivWithinAt using 1
    · ext t; simp only [Pi.add_apply, id]; ring
    · simp
  · intro x hx
    have := hG x (hpos' x hx)
    simpa [div_eq_mul_inv] using this

/-- Real-variable core of the layer-cake bound: the discrete layer-cake argument. -/
private theorem lyrTail_real {n M : ℕ} (q : Fin n → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hanti : Antitone q)
    {c P : ℝ} (hc : 0 < c) (hP0 : 0 ≤ P) (hM1 : 1 ≤ M) (hPM : P ≤ M) (hMn : M < n)
    (hG : ∀ t, 0 < t → ∑ i, (Real.log (max (q i) t) - Real.log t) ≤ c / t + P)
    (hpre : 0 < q ⟨M, hMn⟩ → q ⟨M, hMn⟩ ≤ Real.exp 1 * c / M * Real.exp (P / M)) :
    ∑ i : Fin n, (if M ≤ i.val then q i else 0) ≤
      c * (Real.log ((n : ℝ) / M) + 3 + P / M) := by
  classical
  set m : Fin n := ⟨M, hMn⟩
  set t₂ := q m with ht₂
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hnM : (M : ℝ) < n := by exact_mod_cast hMn
  have hnR : (0 : ℝ) < n := by linarith
  have hlognM : 0 ≤ Real.log ((n : ℝ) / M) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hPM0 : 0 ≤ P / M := div_nonneg hP0 (by linarith)
  have hterm : ∀ i : Fin n, (if M ≤ i.val then q i else 0) ≤ t₂ := fun i => by
    split_ifs with h
    · exact hanti (show m ≤ i from h)
    · exact hq0 m
  rcases le_or_gt t₂ (c / n) with hsmall | hbig
  · calc ∑ i : Fin n, (if M ≤ i.val then q i else 0) ≤ ∑ _i : Fin n, t₂ :=
          sum_le_sum fun i _ => hterm i
      _ = n * t₂ := by simp
      _ ≤ c := by rw [le_div_iff₀ hnR] at hsmall; linarith
      _ ≤ _ := by nlinarith
  set t₁ := c / n with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  have ht₂0 : 0 < t₂ := ht₁0.trans hbig
  have hnt₁ : n * t₁ = c := by rw [ht₁]; field_simp
  -- `∑ min (q i) t₂ = M t₂ + T_L`
  have hmin : ∑ i, min (q i) t₂ =
      ∑ i, ((if i < m then t₂ else 0) + (if M ≤ i.val then q i else 0)) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i < m
    · have h' : ¬ M ≤ i.val := by
        have : i.val < M := h
        omega
      simp only [h, h', ite_true, ite_false, add_zero]
      exact min_eq_right (hanti h.le)
    · have h' : M ≤ i.val := not_lt.mp h
      simp only [h, h', ite_true, ite_false, zero_add]
      exact min_eq_left (hanti (show m ≤ i from h'))
  have hcount : ∑ i : Fin n, (if i < m then t₂ else 0) = M * t₂ := by
    rw [← Finset.sum_filter, show univ.filter (fun i : Fin n => i < m) = Finset.Iio m by ext; simp,
      sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [sum_add_distrib, hcount] at hmin
  -- the potential
  have hpsi : ∀ t, ∑ i, lyrPsi (q i) t =
      ∑ i, min (q i) t + t * ∑ i, (Real.log (max (q i) t) - Real.log t) := fun t => by
    rw [mul_sum, ← sum_add_distrib]; rfl
  have hψ₂ : ∑ i, min (q i) t₂ ≤ ∑ i, lyrPsi (q i) t₂ := by
    rw [hpsi]
    have : 0 ≤ ∑ i, (Real.log (max (q i) t₂) - Real.log t₂) := sum_nonneg fun i _ =>
      sub_nonneg.mpr (Real.log_le_log ht₂0 (le_max_right _ _))
    nlinarith
  have hψ₁ : ∑ i, lyrPsi (q i) t₁ ≤ 2 * c + P * t₁ := by
    rw [hpsi]
    have h1 : ∑ i, min (q i) t₁ ≤ n * t₁ := by
      calc ∑ i, min (q i) t₁ ≤ ∑ _i : Fin n, t₁ := sum_le_sum fun i _ => min_le_right _ _
        _ = n * t₁ := by simp
    have h2 := mul_le_mul_of_nonneg_left (hG t₁ ht₁0) ht₁0.le
    have h3 : t₁ * (c / t₁ + P) = c + P * t₁ := by field_simp
    linarith
  have hmv := lyrPsi_sum_le q ht₁0 hbig.le hG
  -- `log t₂ - log t₁ ≤ log (n / M) + 1 + P / M`
  have hlog : Real.log t₂ - Real.log t₁ ≤ Real.log ((n : ℝ) / M) + 1 + P / M := by
    have h := Real.log_le_log ht₂0 (hpre ht₂0)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hc.ne',
      Real.log_exp] at h
    rw [ht₁, Real.log_div hc.ne' hnR.ne', Real.log_div hnR.ne' (by positivity)]
    linarith
  have hPMt : (P - M) * t₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht₂0.le
  nlinarith

/-- Wick–Jensen lower bound on a principal block:
`∑_{i ∈ S} log Q_ii ≤ P + m (1 + γ + log k - log m)`. -/
private theorem lyrSumLog_le {n k : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef) {U : Matrix (Fin n) (Fin k) ℂ}
    (hQU : Q = U * Uᴴ) (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : 0 < S.card)
    (hpos : ∀ i ∈ S, 0 < (Q i i).re) :
    ∑ i ∈ S, Real.log (Q i i).re ≤ Real.log A.permanent.re +
      S.card * (1 + Real.eulerMascheroniConstant + Real.log k - Real.log S.card) := by
  set m := S.card with hm
  set e : Fin m ≃ S := S.equivFin.symm
  set f : Fin m → Fin n := fun a => (e a).val
  set QS := Q.submatrix f f
  set US : Matrix (Fin m) (Fin k) ℂ := U.submatrix f id
  have hQS : QS = US * USᴴ := by
    ext a b; simp [QS, US, hQU, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hdQS : ∀ a, 0 < (QS a a).re := fun a => hpos _ (e a).property
  have hrank := log_permanent_ge_of_rank_le hQS hdQS
  have hmR : (0 : ℝ) < m := by exact_mod_cast hS
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQpsd : Q.PosSemidef := hQU ▸ posSemidef_self_mul_conjTranspose U
  have hmono : QS.permanent.re ≤ (A.submatrix f f).permanent.re :=
    permanent_mono_of_le (hQpsd.submatrix f) (by
      have := hAQ.submatrix f
      rwa [Matrix.submatrix_sub] at this)
  have hle := hmono.trans (permanent_submatrix_le_of_corr hA hdiag e)
  have hQSpos : 0 < QS.permanent.re :=
    lt_of_lt_of_le (prod_pos fun a _ => hdQS a) (prod_diag_le_permanent_of_posSemidef
      (hQS ▸ posSemidef_self_mul_conjTranspose US))
  have hlog := Real.log_le_log hQSpos hle
  have hsum : ∑ a, Real.log (QS a a).re = ∑ i ∈ S, Real.log (Q i i).re := by
    rw [← Finset.sum_coe_sort S]
    exact e.sum_comp (fun i : S => Real.log (Q i.val i.val).re)
  have hmk : (m : ℝ) * Real.log m - m * Real.log k ≤ (m + k) * Real.log (1 + (m : ℝ) / k) := by
    have h1 : Real.log m - Real.log k ≤ Real.log (1 + (m : ℝ) / k) := by
      rw [← Real.log_div hmR.ne' hkR.ne']
      exact Real.log_le_log (by positivity) (by linarith [div_pos hmR hkR])
    have h2 : 0 ≤ Real.log (1 + (m : ℝ) / k) := Real.log_nonneg (by linarith [div_pos hmR hkR])
    nlinarith
  rw [← hsum]
  linarith

/-- Step 1: `∑_i (log max(q_i, t) - log t) ≤ e^γ k / t + P` for every `t > 0`. -/
private theorem lyrG_le {n k : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef) {U : Matrix (Fin n) (Fin k) ℂ}
    (hQU : Q = U * Uᴴ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n))
    (hP : 0 ≤ Real.log A.permanent.re) {t : ℝ} (ht : 0 < t) :
    ∑ i, (Real.log (max (Q (σ i) (σ i)).re t) - Real.log t) ≤
      Real.exp Real.eulerMascheroniConstant * k / t + Real.log A.permanent.re := by
  classical
  set q : Fin n → ℝ := fun i => (Q (σ i) (σ i)).re with hq
  set S' := univ.filter fun i => t ≤ q i
  have hsplit : ∑ i, (Real.log (max (q i) t) - Real.log t) =
      ∑ i ∈ S', (Real.log (q i) - Real.log t) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [max_eq_left h]
    · rw [max_eq_right (not_le.mp h).le, sub_self]
  change ∑ i, (Real.log (max (q i) t) - Real.log t) ≤ _
  rw [hsplit]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < Real.exp Real.eulerMascheroniConstant * k / t := by positivity
  rcases Nat.eq_zero_or_pos S'.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0, sum_empty]; linarith
  set S := S'.map σ.toEmbedding
  have hSc : S.card = S'.card := card_map _
  have hmain := lyrSumLog_le hA hdiag hAQ hQU hk (S := S) (hSc ▸ hpos) (by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    exact ht.trans_le (mem_filter.mp hi).2)
  rw [sum_map, hSc] at hmain
  set m := S'.card
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hpos
  have hx : 0 < Real.exp Real.eulerMascheroniConstant * k / (m * t) := by positivity
  have hlx := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_mul hmR.ne' ht.ne'] at hlx
  have hmx : (m : ℝ) * (Real.exp Real.eulerMascheroniConstant * k / (m * t)) =
      Real.exp Real.eulerMascheroniConstant * k / t := by
    field_simp
  have := mul_le_mul_of_nonneg_left hlx hmR.le
  simp only [Equiv.toEmbedding_apply] at hmain
  nlinarith

/-- A positive semidefinite matrix of rank at most `k` is a Gram matrix `U Uᴴ` with `U` having
`k` columns. -/
theorem exists_gram_of_rank_le {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (hrank : Q.rank ≤ k) : ∃ U : Matrix (Fin n) (Fin k) ℂ, Q = U * Uᴴ := by
  classical
  obtain ⟨hg, -⟩ := eigen_gram hQ
  set V : Matrix (Fin n) (Fin n) ℂ := fun i r =>
    (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i r *
      (√(hQ.isHermitian.eigenvalues r) : ℂ) with hV
  have hT : Fintype.card {r // hQ.isHermitian.eigenvalues r ≠ 0} ≤ k := by
    rw [← hQ.isHermitian.rank_eq_card_non_zero_eigs]; exact hrank
  let f : {r // hQ.isHermitian.eigenvalues r ≠ 0} ↪ Fin k :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hT)
  refine ⟨Matrix.of fun i => Function.extend f (fun r => V i r.val) 0, ?_⟩
  have hV0 : ∀ i r, hQ.isHermitian.eigenvalues r = 0 → V i r = 0 := by
    intro i r hr; simp [hV, hr]
  ext i j
  rw [hg i j, Matrix.mul_apply]
  change ∑ r, V i r * star (V j r) = _
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_bij_ne_zero
    (fun r _ h => f ⟨r, fun h0 => h (by rw [hV0 i r h0, zero_mul])⟩)
    (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _ _ b _ _ hab
    exact congrArg Subtype.val (f.injective hab)
  · intro b _ hb
    by_cases hex : ∃ r, f r = b
    · obtain ⟨r, rfl⟩ := hex
      refine ⟨r.val, mem_univ _, ?_, rfl⟩
      simpa [f.injective.extend_apply] using hb
    · exfalso; apply hb; rw [Function.extend_apply' _ _ _ hex]; simp
  · intro r _ _
    simp [f.injective.extend_apply, V]

/-- **Layer-cake light-tail bound.** Let `A` be a PSD correlation
matrix with `P = log per A > 0`, let `A ≽ Q = U Uᴴ` with `U` of width `k ≥ 1`, and let `σ` sort
the diagonal of `Q` in nonincreasing order. For every integer `M` with `1 ≤ M`, `P ≤ M < n`, the
light tail `T_L = ∑_{i ≥ M} Q_{σ i, σ i}` satisfies
`T_L ≤ e^γ k (log (n / M) + 3 + P / M)`. -/
theorem layerCake_light_tail_le_0431_of_gram {n k M : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef)
    {U : Matrix (Fin n) (Fin k) ℂ} (hQU : Q = U * Uᴴ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n))
    (hσ : Antitone fun i => (Q (σ i) (σ i)).re) (hP : 0 < Real.log A.permanent.re)
    (hM1 : 1 ≤ M) (hPM : Real.log A.permanent.re ≤ M) (hMn : M < n) :
    ∑ i : Fin n, (if M ≤ i.val then (Q (σ i) (σ i)).re else 0) ≤
      Real.exp Real.eulerMascheroniConstant * k *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) := by
  have hQpsd : Q.PosSemidef := hQU ▸ posSemidef_self_mul_conjTranspose U
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine lyrTail_real (fun i => (Q (σ i) (σ i)).re) (fun i => ?_) hσ (by positivity) hP.le hM1
    hPM hMn (fun t ht => lyrG_le hA hdiag hAQ hQU hk σ hP.le ht) (fun hpos => ?_)
  · exact (Complex.nonneg_iff.mp hQpsd.diag_nonneg).1
  · have hS : ((Finset.Iio (⟨M, hMn⟩ : Fin n)).map σ.toEmbedding).card = M := by
      rw [card_map, Fin.card_Iio]
    have h := le_of_prefix_diag hA hdiag hAQ hQU hS (by omega) hpos fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact hσ (mem_Iio.mp hj).le
    calc _ ≤ _ := h
      _ = _ := by rw [Real.exp_add]; ring

/-- **Layer-cake light-tail bound.** Let `A` be a PSD correlation matrix with
`P = log per A > 0`, let `A ≽ Q ≽ 0` with `rank Q ≤ k` and `k ≥ 1`, and let `σ` sort the diagonal
of `Q` in nonincreasing order. For every integer `M` with `1 ≤ M`, `P ≤ M < n`, the light tail
`T_L = ∑_{i ≥ M} Q_{σ i, σ i}` satisfies `T_L ≤ e^γ k (log (n / M) + 3 + P / M)`. -/
theorem layerCake_light_tail_le_0431 {n k M : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hQ : Q.PosSemidef) (hAQ : (A - Q).PosSemidef)
    (hrank : Q.rank ≤ k) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n))
    (hσ : Antitone fun i => (Q (σ i) (σ i)).re) (hP : 0 < Real.log A.permanent.re)
    (hM1 : 1 ≤ M) (hPM : Real.log A.permanent.re ≤ M) (hMn : M < n) :
    ∑ i : Fin n, (if M ≤ i.val then (Q (σ i) (σ i)).re else 0) ≤
      Real.exp Real.eulerMascheroniConstant * k *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) := by
  obtain ⟨U, hQU⟩ := exists_gram_of_rank_le hQ hrank
  exact layerCake_light_tail_le_0431_of_gram hA hdiag hAQ hQU hk σ hσ hP hM1 hPM hMn

end CgsPartLayerCake

section CgsPartRank

open scoped Matrix ComplexOrder

/-- **Unified prefix `√q_m` tail bound** (with the sharp factor
`√(P/2)`). Let `A ≽ Q ≽ 0` with `A` a PSD correlation matrix, `rank Q ≤ k`, `P = log per A > 0`,
and `Q_tot ≽ 0` with `(Q_tot)_ii ≤ Q_ii` whose nonzero diagonal lies in `H_tot`,
`|H_tot| = M_tot ≥ 1`. For every `u_cut ∈ (6, P]`,
`∑ √(Q_tot)_ii ≤ √((P/u_cut) tr Q_tot) + √(e^{1+γ} k) (√(u_cut/P) e^{u_cut/2} +
√(P/2) (2 e^{u_cut/2} / (u_cut/2)^{3/2} + 2 e³ √(2 M_tot / P)))`. -/
theorem unified_prefix_sqrt_sum_le_0423 {n k M_tot : ℕ}
    {A Q Q_tot : Matrix (Fin n) (Fin n) ℂ} {H_tot : Finset (Fin n)} {u_cut : ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hQ : Q.PosSemidef) (hAQ : (A - Q).PosSemidef)
    (hrank : Q.rank ≤ k) (_hk : 1 ≤ k) (hQtot : Q_tot.PosSemidef)
    (hle : ∀ i, (Q_tot i i).re ≤ (Q i i).re) (hsupp : ∀ i, (Q_tot i i).re ≠ 0 → i ∈ H_tot)
    (hM : H_tot.card = M_tot) (hM1 : 1 ≤ M_tot) (hP : 0 < Real.log A.permanent.re)
    (hu : 6 < u_cut) (huP : u_cut ≤ Real.log A.permanent.re) :
    ∑ i, Real.sqrt (Q_tot i i).re ≤
      Real.sqrt (Real.log A.permanent.re / u_cut * Q_tot.trace.re) +
        Real.sqrt (Real.exp (1 + Real.eulerMascheroniConstant) * k) *
          (Real.sqrt (u_cut / Real.log A.permanent.re) * Real.exp (u_cut / 2) +
            Real.sqrt (Real.log A.permanent.re / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / Real.log A.permanent.re))) := by
  obtain ⟨U, hQU⟩ := exists_gram_of_rank_le hQ hrank
  exact unified_prefix_sqrt_sum_le_0423_of_gram hA hdiag hAQ hQU hQtot hle hsupp hM hM1 hP hu
    huP

/-- **Unified prefix `√q_m` tail bound split at `v₀ = 1/4`**: as
`unified_prefix_sqrt_sum_le_0423`, with `2 e³ √(2 M_tot / P)` replaced by
`9.1 + 2 e^{1/4} √(2 M_tot / P)`. -/
theorem unified_prefix_sqrt_sum_le_0431 {n k M_tot : ℕ}
    {A Q Q_tot : Matrix (Fin n) (Fin n) ℂ} {H_tot : Finset (Fin n)} {u_cut : ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hQ : Q.PosSemidef) (hAQ : (A - Q).PosSemidef)
    (hrank : Q.rank ≤ k) (_hk : 1 ≤ k) (hQtot : Q_tot.PosSemidef)
    (hle : ∀ i, (Q_tot i i).re ≤ (Q i i).re) (hsupp : ∀ i, (Q_tot i i).re ≠ 0 → i ∈ H_tot)
    (hM : H_tot.card = M_tot) (hM1 : 1 ≤ M_tot) (hP : 0 < Real.log A.permanent.re)
    (hu : 6 < u_cut) (huP : u_cut ≤ Real.log A.permanent.re) :
    ∑ i, Real.sqrt (Q_tot i i).re ≤
      Real.sqrt (Real.log A.permanent.re / u_cut * Q_tot.trace.re) +
        Real.sqrt (Real.exp (1 + Real.eulerMascheroniConstant) * k) *
          (Real.sqrt (u_cut / Real.log A.permanent.re) * Real.exp (u_cut / 2) +
            Real.sqrt (Real.log A.permanent.re / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) + (91 / 10 : ℝ) +
                2 * Real.exp (1 / 4) *
                  Real.sqrt (2 * (M_tot : ℝ) / Real.log A.permanent.re))) := by
  obtain ⟨U, hQU⟩ := exists_gram_of_rank_le hQ hrank
  exact unified_prefix_sqrt_sum_le_0431_of_gram hA hdiag hAQ hQU hQtot hle hsupp hM hM1 hP hu
    huP

end CgsPartRank

end Lieb
