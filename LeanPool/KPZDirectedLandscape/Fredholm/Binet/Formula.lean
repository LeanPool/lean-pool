/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The rectangular Cauchy–Binet formula over a commutative ring. -/

namespace KPZDirectedLandscape.Fredholm.Binet

open Function

abbrev SelectedSet (k r : ℕ) :=
  ↥((Finset.univ : Finset (Fin r)).powersetCard k)

/-- The increasing enumeration of a selected set of inner indices. -/
def sortedSelection {k r : ℕ} (s : SelectedSet k r) : Fin k ↪o Fin r :=
  s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2

private def selectionOfPair {k r : ℕ}
    (p : SelectedSet k r × Equiv.Perm (Fin k)) :
    {u : Fin k → Fin r // Injective u} :=
  ⟨sortedSelection p.1 ∘ p.2, (sortedSelection p.1).injective.comp p.2.injective⟩

private theorem image_selectionOfPair {k r : ℕ}
    (p : SelectedSet k r × Equiv.Perm (Fin k)) :
    Finset.univ.image (selectionOfPair p).val = p.1.val := by
  apply Finset.coe_injective
  change (↑(Finset.univ.image (sortedSelection p.1 ∘ p.2)) : Set (Fin r)) = _
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
    Set.range_eq_univ.mpr p.2.surjective, Set.image_univ]
  exact Finset.range_orderEmbOfFin _ _

private theorem selectionOfPair_injective {k r : ℕ} :
    Injective (selectionOfPair (k := k) (r := r)) := by
  rintro ⟨s, σ⟩ ⟨t, τ⟩ h
  have hst : s = t := Subtype.ext <| by
    rw [← image_selectionOfPair (s, σ), h, image_selectionOfPair]
  subst t
  congr 1
  apply Equiv.ext
  intro i
  exact (sortedSelection s).injective (congrArg (fun u => u.val i) h)

private theorem selectionOfPair_surjective {k r : ℕ} :
    Surjective (selectionOfPair (k := k) (r := r)) := by
  intro u
  let s : SelectedSet k r :=
    ⟨Finset.univ.image u.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ u.property).trans (by simp)⟩⟩
  let toImage : Fin k → (s.val : Finset (Fin r)) :=
    fun i => ⟨u.val i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hToImage : Bijective toImage := by
    constructor
    · intro i j h
      exact u.property (congrArg Subtype.val h)
    · intro y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i, Subtype.ext hi⟩
  let e := (s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.property).2).toEquiv
  let σ : Equiv.Perm (Fin k) := (Equiv.ofBijective toImage hToImage).trans e.symm
  refine ⟨(s, σ), Subtype.ext (funext fun i => ?_)⟩
  change s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 (σ i) = u.val i
  rw [← Finset.coe_orderIsoOfFin_apply]
  change (↑(e (e.symm (toImage i))) : Fin r) = u.val i
  rw [Equiv.apply_symm_apply]

/-- Each ordered injective selection is a sorted selection followed by a permutation. -/
noncomputable def selectionEquiv (k r : ℕ) :
    SelectedSet k r × Equiv.Perm (Fin k) ≃ {u : Fin k → Fin r // Injective u} :=
  Equiv.ofBijective selectionOfPair ⟨selectionOfPair_injective, selectionOfPair_surjective⟩

theorem selectionEquiv_apply {k r : ℕ} (s : SelectedSet k r) (σ : Equiv.Perm (Fin k))
    (i : Fin k) : (selectionEquiv k r (s, σ)).val i = sortedSelection s (σ i) :=
  rfl

end KPZDirectedLandscape.Fredholm.Binet

namespace KPZDirectedLandscape.Fredholm.Binet

open scoped BigOperators

variable {R : Type*} [CommRing R] {k r : ℕ}

private theorem det_mul_sum_selections
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ u : Fin k → Fin r, (∏ j, B (u j) j) * (A.submatrix id u).det := by
  let columnTerm : Fin k → Fin r → Fin k → R :=
    fun j a => B a j • fun i => A i a
  have hRows : (A * B).transpose = fun j => ∑ a, columnTerm j a := by
    ext j i
    simp only [Matrix.transpose_apply, Matrix.mul_apply, columnTerm, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  let D := (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap
  calc
    (A * B).det = D (fun j => ∑ a, columnTerm j a) := by
      rw [← Matrix.det_transpose (A * B)]
      change D ((A * B).transpose) = _
      rw [hRows]
    _ = ∑ u : Fin k → Fin r, D (fun j => columnTerm j (u j)) := D.map_sum columnTerm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        D (fun j => columnTerm j (u j)) =
            (∏ j, B (u j) j) * (A.submatrix id u).transpose.det :=
          D.map_smul_univ (fun j => B (u j) j) (A.submatrix id u).transpose
        _ = _ := by rw [Matrix.det_transpose]

theorem det_mul_sum_injective
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ u : {u : Fin k → Fin r // Function.Injective u},
        (∏ j, B (u.val j) j) * (A.submatrix id u.val).det := by
  classical
  let summand (u : Fin k → Fin r) := (∏ j, B (u j) j) * (A.submatrix id u).det
  have hZero (u : Fin k → Fin r) (hu : ¬ Function.Injective u) : summand u = 0 := by
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, u i = u j ∧ i ≠ j := by
      simpa only [Function.Injective, not_forall, not_imp, exists_prop] using hu
    have hdet : (A.submatrix id u).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun x => congrArg (A x) hij)
    simp only [summand, hdet, mul_zero]
  calc
    (A * B).det = ∑ u : Fin k → Fin r, summand u := det_mul_sum_selections A B
    _ = ∑ u ∈ Finset.univ.filter Function.Injective, summand u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => hZero u ?_
      simpa only [Finset.mem_filter_univ] using hu
    _ = _ := Finset.sum_subtype (Finset.univ.filter Function.Injective)
      Finset.mem_filter_univ summand

end KPZDirectedLandscape.Fredholm.Binet

namespace KPZDirectedLandscape.Fredholm

open scoped BigOperators

private theorem sum_permuted_minors {R : Type*} [CommRing R] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R)
    (e : Fin k → Fin r) :
    (∑ σ : Equiv.Perm (Fin k), (∏ j, B (e (σ j)) j) *
      (A.submatrix id (e ∘ σ)).det) =
      (A.submatrix id e).det * (B.submatrix e id).det := by
  rw [Matrix.det_apply' (B.submatrix e id), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hMinor : A.submatrix id (e ∘ σ) = (A.submatrix id e).submatrix id σ := rfl
  rw [hMinor, Matrix.det_permute']
  simp only [Matrix.submatrix_apply, id_eq]
  ac_rfl

public section

/-- The determinant of a rectangular product is the sum of products of
corresponding square minors. The sum is empty when `r < k`. -/
theorem det_mul_eq_sum_powersetCard {R : Type*} [CommRing R] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ s ∈ ((Finset.univ : Finset (Fin r)).powersetCard k).attach,
        let e := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
        (A.submatrix id e).det * (B.submatrix e id).det := by
  classical
  calc
    (A * B).det =
        ∑ u : {u : Fin k → Fin r // Function.Injective u},
          (∏ j, B (u.val j) j) * (A.submatrix id u.val).det :=
      Binet.det_mul_sum_injective A B
    _ = ∑ p : Binet.SelectedSet k r × Equiv.Perm (Fin k),
          (∏ j, B (Binet.sortedSelection p.1 (p.2 j)) j) *
            (A.submatrix id (Binet.sortedSelection p.1 ∘ p.2)).det := by
      symm
      refine Fintype.sum_equiv (Binet.selectionEquiv k r) _ _ ?_
      rintro ⟨s, σ⟩
      have hSelection : (Binet.selectionEquiv k r (s, σ)).val =
          Binet.sortedSelection s ∘ σ :=
        funext (Binet.selectionEquiv_apply s σ)
      rw [hSelection]
      rfl
    _ = ∑ s : Binet.SelectedSet k r,
          (A.submatrix id (Binet.sortedSelection s)).det *
            (B.submatrix (Binet.sortedSelection s) id).det := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => sum_permuted_minors A B (Binet.sortedSelection s)
    _ = _ := rfl

end

end KPZDirectedLandscape.Fredholm
