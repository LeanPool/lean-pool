/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Brownian fredholm finite -/

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace PathLaws

/-- Expand the determinant by row multilinearity
(`MultilinearMap.map_add_univ`) and retain the principal minors via
`Matrix.det_piecewise_one_eq_submatrix_det`, including the empty minor. -/
theorem det_one_sub_sum_principal_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) :
    det (1 - K) =
      ∑ s : Finset ι, (-1 : ℝ)^s.card *
        (K.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  classical
  let D := (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  -- Expand the determinant multilinearly, choosing a row from each summand.
  have he : 1 - K = Matrix.of ((fun i => (-K) i) + fun i => (1 : Matrix ι ι ℝ) i) := by
    ext i j
    simp [sub_eq_add_neg, add_comm]
  rw [he]
  change D ((fun i => (-K) i) + fun i => (1 : Matrix ι ι ℝ) i) = _
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl ?_
  intro s _
  -- Pull out one minus sign for each selected row, then take the minor.
  have hs :
      s.piecewise (fun i => (-K : Matrix ι ι ℝ) i) (fun i => (1 : Matrix ι ι ℝ) i) =
      fun i => (if i ∈ s then (-1 : ℝ) else 1) •
        s.piecewise K.row (1 : Matrix ι ι ℝ).row i := by
    ext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [hs, D.map_smul_univ]
  simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  congr 1
  exact det_piecewise_one_eq_submatrix_det K s

/-- The principal-minor expansion with column weights. Apply
`Matrix.det_mul` and `Matrix.det_diagonal` to the restricted product. -/
theorem det_one_sub_mul_diagonal_sum_principal_minors {ι : Type*}
    [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (w : ι → ℝ) :
    det (1 - K * diagonal w) =
      ∑ s : Finset ι, (-1 : ℝ)^s.card *
        (K.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det *
          ∏ i : s, w i := by
  classical
  -- Restricting a column-weighted matrix restricts both factors.
  rw [det_one_sub_sum_principal_minors]
  apply Finset.sum_congr rfl
  intro s _
  have hsub : (K * diagonal w).submatrix (Subtype.val : s → ι) Subtype.val =
      K.submatrix (Subtype.val : s → ι) Subtype.val * diagonal (fun i : s => w i) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  ring

/-- A finite Fredholm coefficient above the cardinality vanishes: repeated
coordinates give repeated rows, by `Matrix.det_zero_of_row_eq`. -/
theorem fredholm_inner_sum_eq_zero_of_card_lt {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (w : ι → ℝ) (m : ℕ) (hm : Fintype.card ι < m) :
    (∑ x : Fin m → ι, (Matrix.of (fun i j => K (x i) (x j))).det *
      ∏ i, w (x i)) = 0 := by
  classical
  -- A map from the larger finite type cannot be injective.
  apply Finset.sum_eq_zero
  intro x _
  have hni : ¬ Function.Injective x :=
    Fintype.not_injective_of_card_lt x (by simpa only [Fintype.card_fin] using hm)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hni
  -- Equal coordinates make two rows of the kernel matrix equal.
  have hd : (Matrix.of (fun i j => K (x i) (x j))).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    ext k
    simp only [Matrix.of_apply, hij]
  rw [hd, zero_mul]

-- Enumerations of a set are exactly the injective tuples with that image.
private noncomputable def tupleFiberEquiv {ι : Type*} [DecidableEq ι]
    (m : ℕ) (s : Finset ι) :
    (Fin m ≃ s) ≃ {x : {x : Fin m → ι // Function.Injective x} //
      Finset.univ.image x.val = s} := by
  classical
  -- Forget the codomain restriction; surjectivity identifies the image.
  let f : (Fin m ≃ s) → {x : {x : Fin m → ι // Function.Injective x} //
      Finset.univ.image x.val = s} := fun e =>
    ⟨⟨fun i => e i, Subtype.val_injective.comp e.injective⟩, by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro ha
        exact ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro e e' he
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrFun (congrArg (fun x => x.val.val) he) i
  · rintro ⟨⟨x, hx⟩, hs⟩
    -- Conversely, corestrict an injective tuple to its image.
    have hmem : ∀ i, x i ∈ s := by
      intro i
      rw [← hs]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    let g : Fin m → s := fun i => ⟨x i, hmem i⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j h
        exact hx (congrArg Subtype.val h)
      · intro a
        have ha : a.val ∈ Finset.univ.image x := hs ▸ a.property
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
        exact ⟨i, Subtype.ext hi⟩
    refine ⟨Equiv.ofBijective g hg, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

-- Every enumeration of the same finite set gives the same weighted minor.
private theorem weighted_minor_reindex {ι : Type*} [DecidableEq ι]
    (K : Matrix ι ι ℝ) (w : ι → ℝ) (m : ℕ) (s : Finset ι) (e : Fin m ≃ s) :
    (Matrix.of (fun i j => K (e i) (e j))).det * (∏ i, w (e i)) =
      (K.submatrix (Subtype.val : s → ι) Subtype.val).det * ∏ i : s, w i := by
  -- Reindex the rows and columns simultaneously, and then the product.
  have hd : (Matrix.of (fun i j => K (e i) (e j))).det =
      (K.submatrix (Subtype.val : s → ι) Subtype.val).det := by
    exact Matrix.det_submatrix_equiv_self e
      (K.submatrix (Subtype.val : s → ι) Subtype.val)
  have hp : (∏ i, w (e i)) = ∏ i : s, w i :=
    Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [hd, hp]

-- Group the injective tuples by image and count each fiber of enumerations.
private theorem fredholm_coefficient_by_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (w : ι → ℝ) (m : ℕ) :
    (∑ x : Fin m → ι, (Matrix.of (fun i j => K (x i) (x j))).det * ∏ i, w (x i)) =
      (m.factorial : ℝ) * ∑ s : Finset ι, if s.card = m then
        (K.submatrix (Subtype.val : s → ι) Subtype.val).det * ∏ i : s, w i else 0 := by
  classical
  let F : (Fin m → ι) → ℝ := fun x =>
    (Matrix.of (fun i j => K (x i) (x j))).det * ∏ i, w (x i)
  -- Discard noninjective tuples because they have two equal rows.
  have hzero : ∀ x, ¬ Function.Injective x → F x = 0 := by
    intro x hx
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hx
    have hd : (Matrix.of (fun i j => K (x i) (x j))).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      ext k
      simp only [Matrix.of_apply, hij]
    simp only [F, hd, zero_mul]
  have hrestrict : (∑ x : Fin m → ι, F x) =
      ∑ x : {x : Fin m → ι // Function.Injective x}, F x.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun x : Fin m → ι => Function.Injective x) F
    have hz : (∑ x : {x : Fin m → ι // ¬ Function.Injective x}, F x.val) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      exact hzero x.val x.property
    rw [hz, add_zero] at h
    exact h.symm
  rw [show (∑ x : Fin m → ι, (Matrix.of (fun i j => K (x i) (x j))).det *
      ∏ i, w (x i)) = ∑ x, F x by rfl, hrestrict]
  rw [← Fintype.sum_fiberwise (fun x : {x : Fin m → ι // Function.Injective x} =>
    Finset.univ.image x.val) (fun x => F x.val), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  -- An image of the right size has a factorial-sized fiber; all others are empty.
  by_cases hs : s.card = m
  · let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
    have hsum : (∑ x : {x : {x : Fin m → ι // Function.Injective x} //
        Finset.univ.image x.val = s}, F x.val.val) =
        ∑ e' : Fin m ≃ s, F (fun i => e' i) := by
      apply (Fintype.sum_equiv (tupleFiberEquiv m s) _ _ ?_).symm
      intro e'
      rfl
    rw [hsum]
    simp only [hs, ↓reduceIte]
    simp_rw [show ∀ e' : Fin m ≃ s, F (fun i => e' i) =
        (K.submatrix (Subtype.val : s → ι) Subtype.val).det * ∏ i : s, w i from
      fun e' => weighted_minor_reindex K w m s e']
    have hcard : Fintype.card (Fin m ≃ s) = (Fintype.card (Fin m)).factorial :=
      Fintype.card_equiv e
    rw [Finset.sum_const, Finset.card_univ, hcard]
    simp only [Fintype.card_fin, nsmul_eq_mul]
  · have hempty : IsEmpty (Fin m ≃ s) := ⟨fun e => hs (by
        have hc := Fintype.card_congr e
        simpa only [Fintype.card_fin, Fintype.card_coe] using hc.symm)⟩
    have hfiber : IsEmpty {x : {x : Fin m → ι // Function.Injective x} //
        Finset.univ.image x.val = s} := ⟨fun x => hempty.false ((tupleFiberEquiv m s).symm x)⟩
    simp only [hs, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero (fun x _ => (hfiber.false x).elim)

/-- The finite weighted Fredholm expansion. Group injective tuples by image,
using `Matrix.det_submatrix_equiv_self` for the common minor and
`Fintype.card_equiv` for the factorial multiplicity. -/
theorem det_one_sub_mul_diagonal_fredholm_expansion {ι : Type*}
    [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (w : ι → ℝ) :
    det (1 - K * diagonal w) =
      ∑ m ∈ Finset.range (Fintype.card ι + 1), ((-1 : ℝ)^m / (m.factorial : ℝ)) *
        ∑ x : Fin m → ι, (Matrix.of (fun i j => K (x i) (x j))).det * ∏ i, w (x i) := by
  classical
  -- Replace each tuple sum by its image fibers, cancelling the factorial.
  rw [det_one_sub_mul_diagonal_sum_principal_minors]
  simp_rw [fredholm_coefficient_by_image]
  have hc (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  simp_rw [← mul_assoc, div_mul_cancel₀ _ (hc _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  -- The unique term indexed by the size of this set includes the empty set.
  have hs : s.card ∈ Finset.range (Fintype.card ι + 1) := by
    simp only [Finset.mem_range]
    have := Finset.card_le_univ s
    omega
  rw [Finset.sum_eq_single_of_mem s.card hs]
  · simp only [↓reduceIte]
    ring
  · intro m _ hm
    simp only [Ne.symm hm, ↓reduceIte, mul_zero]

end PathLaws
