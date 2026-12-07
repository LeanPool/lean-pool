/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Ext

/-! Removing order from a principal-minor sum. Repeated indices give a repeated
row; every subset of the correct size is covered precisely n! times. -/

@[expose] public section

noncomputable section
open Finset Matrix Polynomial
namespace C182Fredholm
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]

private theorem fiber_minor (G : Matrix J J R) (n : ℕ) (s : Finset J) (hs : s.card = n) :
    (∑ f : Fin n → J with univ.image f = s, (G.submatrix f f).det) =
      (n.factorial : R) * (G.submatrix (Subtype.val : s → J) Subtype.val).det := by
  classical
  let subG := (G.submatrix (Subtype.val : s → J) Subtype.val).det
  let F (e : Fin n ≃ s) : Fin n → J := fun i => (e i).val
  calc
    _ = ∑ _ : Fin n ≃ s, subG := by
      symm
      refine Finset.sum_bij (fun e _ => F e) ?_ ?_ ?_ ?_
      · intro e _
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        ext j
        constructor
        · intro hj
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          exact (e i).property
        · intro hj
          obtain ⟨i, hi⟩ := e.surjective (⟨j,hj⟩ : s)
          exact Finset.mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
      · intro e _ e' _ he
        apply Equiv.ext
        intro i
        exact Subtype.ext (congrFun he i)
      · intro f hf
        have h := (Finset.mem_filter.mp hf).2
        let g (i : Fin n) : s := ⟨f i, h ▸ mem_image_of_mem _ (mem_univ i)⟩
        have hg : Function.Surjective g := by
          intro j
          have hj : j.val ∈ univ.image f := by rw [h]; exact j.property
          obtain ⟨i, _, hi⟩ := mem_image.mp hj
          exact ⟨i, Subtype.ext hi⟩
        have hbij : Function.Bijective g :=
          (Fintype.bijective_iff_surjective_and_card _).2 ⟨hg,by simp [hs]⟩
        exact ⟨Equiv.ofBijective g hbij, mem_univ _, rfl⟩
      · intro e _
        exact (Matrix.det_submatrix_equiv_self e (G.submatrix Subtype.val Subtype.val)).symm
    _ = _ := by
      simp [subG, Fintype.card_equiv (s.equivFinOfCardEq hs).symm]

theorem ordered_minors_eq_factorial (G : Matrix J J R) (n : ℕ) :
    (∑ f : Fin n → J, (G.submatrix f f).det) =
      (n.factorial : R) * ∑ s ∈ univ.powersetCard n,
        (G.submatrix (Subtype.val : s → J) Subtype.val).det := by
  classical
  let good := (univ : Finset J).powersetCard n
  let img := fun f : Fin n → J => univ.image f
  calc
    _ = ∑ f : Fin n → J with img f ∈ good, (G.submatrix f f).det := by
      symm
      apply sum_subset (filter_subset _ _)
      intro f hf hn
      have hni : ¬Function.Injective f := by
        intro hin
        apply hn
        exact mem_filter.mpr ⟨hf, mem_powersetCard.mpr ⟨subset_univ _,
          (card_image_of_injective _ hin).trans (by simp)⟩⟩
      obtain ⟨i,j,hij,hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
        simpa [Function.Injective] using hni
      exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [hij])
    _ = ∑ s ∈ good, ∑ f : Fin n → J with img f = s, (G.submatrix f f).det :=
      (sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro s hs
      exact fiber_minor G n s (mem_powersetCard.mp hs).2

theorem ordered_minors_eq_det_coeff (G : Matrix J J R) (n : ℕ) :
    (∑ f : Fin n → J, (G.submatrix f f).det) =
      (n.factorial : R) * (Matrix.det (1 + (X : R[X]) • G.map C)).coeff n := by
  rw [ordered_minors_eq_factorial, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

end C182Fredholm
