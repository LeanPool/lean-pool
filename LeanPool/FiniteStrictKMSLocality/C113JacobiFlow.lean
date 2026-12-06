/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JacobiCompound
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-! The exponential flow on minors of the Jacobi matrix. -/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace

namespace C113Jacobi

/-- The finite matrix of ordered minors of any fixed degree. -/
noncomputable def minors {N p : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Ordered p N) (Ordered p N) ℝ :=
  Matrix.of fun I J => (M.submatrix I.val J.val).det

private theorem minors_one {N p : ℕ} :
    (minors (1 : Matrix (Fin N) (Fin N) ℝ) : Matrix (Ordered p N) (Ordered p N) ℝ) = 1 := by
  ext I J
  by_cases h : I = J
  · subst J
    change ((1 : Matrix (Fin N) (Fin N) ℝ).submatrix I.val I.val).det = _
    rw [Matrix.submatrix_one _ I.property.injective]
    simp
  · rw [Matrix.one_apply_ne h]
    change ((1 : Matrix (Fin N) (Fin N) ℝ).submatrix I.val J.val).det = 0
    have h_range : Set.range I.val ≠ Set.range J.val := by
      intro hr
      exact h (Subtype.ext (I.property.eq_of_range_eq J.property hr))
    have hnot : ¬ (Set.range I.val ⊆ Set.range J.val) := by
      grind [I.property.injective.range_eq_range_iff_subset]
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := Set.not_subset.mp hnot
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro s
    exact Matrix.one_apply_ne (fun hh => hr ⟨s, hh.symm⟩)

private theorem det_update_eq_minor {N p : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (I J H : Ordered p N) (r : Fin p) (hs : ∀ s ≠ r, H.val s = I.val s) :
    (Matrix.updateRow (M.submatrix I.val J.val) r (fun s => M (H.val r) (J.val s))).det =
      minors M H J := by
  change _ = (M.submatrix H.val J.val).det
  congr 1
  ext a b
  by_cases ha : a = r
  · subst a
    simp
  · simp [Matrix.updateRow_ne, ha, hs a ha]

private theorem det_update_eq_zero_of_occupied {N p : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (I J : Ordered p N) (r s : Fin p) (hs : s ≠ r) (j : Fin N) (hj : I.val s = j) :
    (Matrix.updateRow (M.submatrix I.val J.val) r (fun t => M j (J.val t))).det = 0 := by
  have hrow : (fun t => M j (J.val t)) = (M.submatrix I.val J.val) s := by
    funext t
    simp [← hj]
  rw [hrow]
  exact Matrix.det_updateRow_eq_zero (M := M.submatrix I.val J.val) hs

private theorem sum_updates_eq_additiveCompound_mul {N p : ℕ}
    (A M : Matrix (Fin N) (Fin N) ℝ) (hzero : ∀ i j, ¬ Neighbor i j → A i j = 0)
    (I J : Ordered p N) :
    (∑ r, (Matrix.updateRow (M.submatrix I.val J.val) r
      ((A * M).submatrix I.val J.val r)).det) =
      (additiveCompound A * minors M : Matrix (Ordered p N) (Ordered p N) ℝ) I J := by
  classical
  rw [Matrix.mul_apply]
  simp only [additiveCompound, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have heq : ((A * M).submatrix I.val J.val r) =
      ∑ j, (A (I.val r) j) • (fun s => M j (J.val s)) := by
    funext s
    simp [Matrix.mul_apply]
  rw [heq]
  let rows : Fin p → Fin p → ℝ := fun a b => M (I.val a) (J.val b)
  change Matrix.detRowAlternating (Function.update rows r _) = _
  rw [AlternatingMap.map_update_sum]
  simp only [AlternatingMap.map_update_smul, smul_eq_mul]
  change (∑ j, A (I.val r) j * (Matrix.updateRow (M.submatrix I.val J.val) r
    (fun s => M j (J.val s))).det) = _
  rw [← Finset.sum_fiberwise Finset.univ (fun H : Ordered p N => H.val r)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hadj : Neighbor (I.val r) j
  · by_cases hfree : ∀ s ≠ r, I.val s ≠ j
    · let H : Ordered p N := ⟨Function.update I.val r j,
        strictMono_update_of_neighbor I r j hadj hfree⟩
      have hHr : H.val r = j := Function.update_self r j I.val
      have hHs : ∀ s ≠ r, H.val s = I.val s := fun _ hs => Function.update_of_ne hs j I.val
      rw [Finset.sum_eq_single H]
      · rw [ite_eq_left hHs, ← det_update_eq_minor M I J H r hHs, hHr]
      · intro K hK hKH
        have hKr := (Finset.mem_filter.mp hK).2
        have hKs : ¬ ∀ s ≠ r, K.val s = I.val s := by
          intro hKs
          apply hKH
          apply Subtype.ext
          funext s
          by_cases hs : s = r
          · subst s
            exact hKr.trans hHr.symm
          · rw [hKs s hs, hHs s hs]
        simp [hKs]
      · intro h
        exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHr⟩)).elim
    · push Not at hfree
      obtain ⟨s, hs, hjs⟩ := hfree
      rw [det_update_eq_zero_of_occupied M I J r s hs j hjs, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro H hH
      have hHr := (Finset.mem_filter.mp hH).2
      have hHs : ¬ ∀ s ≠ r, H.val s = I.val s := by
        intro hc
        exact hs (H.property.injective ((hc s hs).trans (hjs.trans hHr.symm)))
      simp [hHs]
  · rw [hzero (I.val r) j hadj, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro H hH
    have hHr := (Finset.mem_filter.mp hH).2
    simp [hHr, hzero (I.val r) j hadj]

private def matrixEntry {ι κ : Type*} (i : ι) (j : κ) :
    Matrix ι κ ℝ →L[ℝ] ℝ where
  toLinearMap := { toFun := fun M => M i j
                   map_add' := fun _ _ => rfl
                   map_smul' := fun _ _ => rfl }
  cont := continuous_apply_apply i j

private def matrixOfCLM {ι κ : Type*} :
    (ι → κ → ℝ) →L[ℝ] Matrix ι κ ℝ where
  toLinearMap := { toFun := Matrix.of
                   map_add' := fun _ _ => rfl
                   map_smul' := fun _ _ => rfl }
  cont := continuous_matrix (fun i j => continuous_apply_apply i j)

private theorem hasDerivAt_minors_exp {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hzero : ∀ i j, ¬ Neighbor i j → A i j = 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => minors (exp (s • A)))
      (additiveCompound A * minors (exp (t • A)) : Matrix (Ordered p N) (Ordered p N) ℝ) t := by
  let F (s : ℝ) : Matrix (Fin N) (Fin N) ℝ := exp (s • A)
  have hA := hasDerivAt_exp_smul_const' A t
  have hentry (i j : Fin N) : HasDerivAt (fun s => F s i j) ((A * F t) i j) t :=
    (matrixEntry i j).hasFDerivAt.comp_hasDerivAt t hA
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Fin p → ℝ) ℝ :=
    ⟨(Matrix.detRowAlternating : (Fin p → ℝ) [⋀^Fin p]→ₗ[ℝ] ℝ).toMultilinearMap,
      by exact Continuous.matrix_det continuous_id⟩
  have hminor (I J : Ordered p N) : HasDerivAt (fun s => minors (F s) I J)
      ((additiveCompound A * minors (F t) : Matrix (Ordered p N) (Ordered p N) ℝ) I J) t := by
    have hsub : HasDerivAt (fun s : ℝ => (fun i j => F s (I.val i) (J.val j)))
        (fun i j => (A * F t) (I.val i) (J.val j)) t :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hentry (I.val i) (J.val j)
    have hD := (D.hasFDerivAt _).comp_hasDerivAt t hsub
    rw [ContinuousMultilinearMap.linearDeriv_apply] at hD
    rw [← sum_updates_eq_additiveCompound_mul A (F t) hzero I J]
    exact hD
  have hpi := hasDerivAt_pi.2 fun I => hasDerivAt_pi.2 fun J => hminor I J
  exact matrixOfCLM.hasFDerivAt.comp_hasDerivAt t hpi

/-- A zero-diagonal tridiagonal matrix flows to its ordered minors via the corresponding path
additive compound. The identity holds at arbitrary real flow time. -/
theorem minors_exp_smul {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hzero : ∀ i j, ¬ Neighbor i j → A i j = 0) (t : ℝ) :
    minors (exp (t • A)) =
      exp (t • (additiveCompound A : Matrix (Ordered p N) (Ordered p N) ℝ)) := by
  let B : Matrix (Ordered p N) (Ordered p N) ℝ := additiveCompound A
  -- Multiplying on the left by the reverse compound flow cancels both derivative terms.
  let H (s : ℝ) := exp (s • (-B)) * minors (exp (s • A))
  have hH (s : ℝ) : HasDerivAt H 0 s := by
    have h₁ : HasDerivAt (fun u : ℝ => exp (u • (-B))) (exp (s • (-B)) * (-B)) s :=
      hasDerivAt_exp_smul_const (-B) s
    have h₂ : HasDerivAt (fun u : ℝ => minors (exp (u • A))) (B * minors (exp (s • A))) s :=
      hasDerivAt_minors_exp (p := p) A hzero s
    have hz : (exp (s • (-B)) * (-B)) * minors (exp (s • A)) +
        exp (s • (-B)) * (B * minors (exp (s • A))) = 0 := by
      rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
    have hprod : HasDerivAt H ((exp (s • (-B)) * (-B)) * minors (exp (s • A)) +
        exp (s • (-B)) * (B * minors (exp (s • A)))) s := h₁.mul h₂
    exact hz ▸ hprod
  have hc := is_const_of_deriv_eq_zero (fun s => (hH s).differentiableAt)
    (fun s => (hH s).deriv) t 0
  have hbase : H 0 = 1 := by simp [H, minors_one]
  have hi : exp (t • B) * exp (t • (-B)) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • B)).neg_right,
      add_neg_cancel, exp_zero]
  have hs : exp (t • (-B)) * minors (exp (t • A)) = 1 := hc.trans hbase
  calc
    minors (exp (t • A)) = (exp (t • B) * exp (t • (-B))) * minors (exp (t • A)) := by
      rw [hi, one_mul]
    _ = exp (t • B) := by rw [mul_assoc, hs, mul_one]

/-- Every ordered square minor of the exponential of a positive nearest-neighbor open path
with zero diagonal is strictly positive. This includes the full determinant. -/
theorem exp_ordered_minor_pos {N p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hzero : ∀ i j, ¬ Neighbor i j → A i j = 0)
    (hpos : ∀ i j, Neighbor i j → 0 < A i j) {I J : Fin p → Fin N}
    (hI : StrictMono I) (hJ : StrictMono J) : 0 < ((exp A).submatrix I J).det := by
  have hp : p ≤ N := by simpa using Fintype.card_le_of_injective I hI.injective
  have hn (i j : Fin N) : 0 ≤ A i j := by
    by_cases h : Neighbor i j
    · exact (hpos i j h).le
    · rw [hzero i j h]
  have h := exp_additiveCompound_apply_pos hp hn hpos ⟨I, hI⟩ ⟨J, hJ⟩
  have he : (minors (exp A) : Matrix (Ordered p N) (Ordered p N) ℝ) = exp (additiveCompound A) := by
    simpa using minors_exp_smul (p := p) A hzero 1
  rw [← he] at h
  exact h

end C113Jacobi
