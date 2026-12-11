/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Fixed Cell Laurent Gram -/

@[expose] public section
noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the Laurent Gram matrix. -/
local instance fixedCellLaurentHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- In unit-period quotient coordinates, U is the measured angular window, so the
monomial norm of the printed torus complement is the L² norm for Haar|Uᶜ. -/
def fixedCellExteriorMode {d : ℕ} (U : Set (UnitAddTorus (Fin d))) (k : Fin d → ℤ) :
    Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ) :=
  LpToLpRestrictCLM (UnitAddTorus (Fin d)) ℂ ℂ volume 2 Uᶜ (UnitAddTorus.mFourierLp 2 k)

private theorem fixedCellExteriorMode_ae {d : ℕ} (U : Set (UnitAddTorus (Fin d))) (k : Fin d → ℤ) :
    ⇑(fixedCellExteriorMode U k) =ᵐ[(volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ]
      UnitAddTorus.mFourier k :=
  (LpToLpRestrictCLM_coeFn ℂ Uᶜ (UnitAddTorus.mFourierLp 2 k)).trans
    (ae_mono Measure.restrict_le_self (UnitAddTorus.coeFn_mFourierLp 2 k))

private theorem det_gram_eq_gs {I E : Type*} [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : I → E) :
    (Matrix.gram ℂ v).det = ∏ j, ((‖gramSchmidt ℂ v j‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let g := gramSchmidt ℂ v
  let B : Matrix I I ℂ := fun i j => if i = j then 1 else
    if i < j then inner ℂ (g i) (v j) / (‖g i‖ : ℂ)^2 else 0
  let D : Matrix I I ℂ := Matrix.diagonal (fun i => ((‖g i‖ ^ 2 : ℝ) : ℂ))
  have coeff (j : I) : v j = ∑ k, B k j • g k := by
    trans g j + ∑ k ∈ Finset.Iio j, (inner ℂ (g k) (v j) / (‖g k‖ : ℂ)^2) • g k
    · exact gramSchmidt_def'' ℂ v j
    have part (k : I) : B k j • g k = (if k = j then g k else 0) +
        (if k < j then (inner ℂ (g k) (v j) / (‖g k‖ : ℂ)^2) • g k else 0) := by
      by_cases h : k = j
      · subst k
        simp [B]
      · by_cases hlt : k < j <;> simp [B, h, hlt]
    simp_rw [part, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun k : I => k < j) = Finset.Iio j := by ext k; simp
    rw [he]
  have dh (k l : I) : inner ℂ (g k) (g l) = D k l := by
    by_cases h : k = l
    · subst l
      simp [D]
    · simp [D, h, show inner ℂ (g k) (g l) = 0 from
        gramSchmidt_orthogonal ℂ v h]
  have hG : Matrix.gram ℂ v = B.conjTranspose * (D * B) := by
    ext i j
    rw [Matrix.gram_apply, coeff i, coeff j, Matrix.mul_apply]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, dh,
      Matrix.conjTranspose_apply, Matrix.diagonal_mul, D]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq]
      change _ = starRingEnd ℂ (B k i) * (_ * B k j)
      ring
    · intro b _ hb
      rw [Matrix.diagonal_apply_ne _ hb]
      simp
    · simp
  have hB : B.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    change (if i = j then 1 else if i < j then _ else 0) = 0
    rw [ite_eq_right (ne_of_gt hji), ite_eq_right (not_lt_of_ge hji.le)]
  have hdetB : B.det = 1 := by rw [Matrix.det_of_isUpperTriangular hB]; simp [B]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdetB, star_one, mul_one,
    one_mul, Matrix.det_diagonal]

/-- Appendix A.1 finite factorization on the actual normalized Haar complement.
e is the enumeration of the retained Laurent grade in increasing leading-index
order. Each resulting number is the attained squared monic norm, not a supplied
minimum, and the Gram matrix entries are the printed restricted integrals. -/
theorem fixedCell_laurent_gram_monic_product {d : ℕ}
    (U : Set (UnitAddTorus (Fin d))) (K : Finset (Fin d → ℤ))
    (e : Fin K.card ≃ K) :
    ∃ q : Fin K.card →
      Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ),
      (∀ j, ∃ w ∈ Submodule.span ℂ ((fun i => fixedCellExteriorMode U (e i).val) '' Set.Iio j),
        q j = fixedCellExteriorMode U (e j).val + w) ∧
      (∀ j w, w ∈ Submodule.span ℂ ((fun i => fixedCellExteriorMode U (e i).val) '' Set.Iio j) →
        ‖q j‖ ^ 2 ≤ ‖fixedCellExteriorMode U (e j).val + w‖ ^ 2) ∧
      (Matrix.of (fun i j : Fin K.card => ∫ t in Uᶜ,
        conj (UnitAddTorus.mFourier (e i).val t) * UnitAddTorus.mFourier (e j).val t)).det =
          ∏ j, ((‖q j‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let v : Fin K.card → Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ) :=
    fun j => fixedCellExteriorMode U (e j).val
  let q := gramSchmidt ℂ v
  have adjustment (j : Fin K.card) : v j - q j ∈ Submodule.span ℂ (v '' Set.Iio j) := by
    change v j - gramSchmidt ℂ v j ∈ _
    rw [gramSchmidt_def ℂ v j, sub_sub_cancel, ← span_gramSchmidt_Iio ℂ v j]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    rw [Submodule.starProjection_singleton]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro j
    refine ⟨q j-v j, ?_, ?_⟩
    · change q j-v j ∈ Submodule.span ℂ (v '' Set.Iio j)
      simpa only [neg_sub] using (Submodule.span ℂ (v '' Set.Iio j)).neg_mem (adjustment j)
    · change q j = v j + (q j-v j)
      abel
  · intro j w hw
    change w ∈ Submodule.span ℂ (v '' Set.Iio j) at hw
    have W : v j - q j + w ∈ Submodule.span ℂ (v '' Set.Iio j) :=
      Submodule.add_mem _ (adjustment j) hw
    let l := innerₛₗ ℂ (q j)
    have ortho : Submodule.span ℂ (v '' Set.Iio j) ≤ LinearMap.ker l := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact gramSchmidt_inv_triangular ℂ v hi
    have hz : inner ℂ (q j) (v j - q j + w) = 0 := ortho W
    change ‖q j‖ ^ 2 ≤ ‖v j + w‖ ^ 2
    rw [show v j + w = q j + (v j-q j + w) by abel]
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · convert det_gram_eq_gs v using 1
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.gram_apply, L2.inner_def]
    symm
    apply integral_congr_ae
    filter_upwards [fixedCellExteriorMode_ae U (e i).val, fixedCellExteriorMode_ae U (e j).val]
      with t hi hj
    change inner ℂ (fixedCellExteriorMode U (e i).val t) (fixedCellExteriorMode U (e j).val t) = _
    rw [hi, hj]
    exact RCLike.inner_apply' _ _

/-- The finite hard determinant is I minus the inside-mode Gram operator.
Normalized torus Haar splits over the same measured angular window and its
complement; the result uses the characters on both sides, not a supplied matrix. -/
theorem fixedCell_hard_gram_eq_complement {d : ℕ}
    (U : Set (UnitAddTorus (Fin d))) (hU : MeasurableSet U)
    (K : Finset (Fin d → ℤ)) (e : Fin K.card ≃ K) :
    (1 : Matrix (Fin K.card) (Fin K.card) ℂ) -
      Matrix.of (fun i j => ∫ t in U,
        conj (UnitAddTorus.mFourier (e i).val t) * UnitAddTorus.mFourier (e j).val t) =
      Matrix.of (fun i j => ∫ t in Uᶜ,
        conj (UnitAddTorus.mFourier (e i).val t) * UnitAddTorus.mFourier (e j).val t) := by
  classical
  ext i j
  let f : UnitAddTorus (Fin d) → ℂ := fun t =>
    conj (UnitAddTorus.mFourier (e i).val t) * UnitAddTorus.mFourier (e j).val t
  change (1 : Matrix (Fin K.card) (Fin K.card) ℂ) i j - (∫ t in U, f t) =
    ∫ t in Uᶜ, f t
  let u := UnitAddTorus.mFourierLp (d := Fin d) 2 (e i).val
  let v := UnitAddTorus.mFourierLp (d := Fin d) 2 (e j).val
  have rep : (fun t : UnitAddTorus (Fin d) => inner ℂ (u t) (v t)) =ᵐ[volume] f := by
    filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 (e i).val,
      UnitAddTorus.coeFn_mFourierLp 2 (e j).val] with t hi hj
    rw [show u t = UnitAddTorus.mFourier (e i).val t from hi,
      show v t = UnitAddTorus.mFourier (e j).val t from hj]
    exact RCLike.inner_apply' _ _
  have hfi : Integrable f := (L2.integrable_inner (𝕜 := ℂ) u v).congr rep
  have full : (∫ t, f t) = (1 : Matrix (Fin K.card) (Fin K.card) ℂ) i j := by
    rw [← integral_congr_ae rep, ← L2.inner_def, Matrix.one_apply]
    exact (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier.comp
      (fun k : Fin K.card => (e k).val) (Subtype.val_injective.comp e.injective))) i j
  rw [← full, ← integral_add_compl hU hfi, add_sub_cancel_left]

end C181Broader
