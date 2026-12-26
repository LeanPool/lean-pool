/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.CauchyBinetExpansion

/-! # Cauchy–Binet: grouping by the image of injections

Choose a bijection with each finite subset of the required cardinality.
Every injection is uniquely a chosen bijection followed (on its domain)
by a permutation. No order on the intermediate index type is needed.
The proof follows the mathematical discussion of stage 057, without
incorporating external formalization code. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {m n : Type*}

/-- A reference enumeration of a subset of the appropriate cardinality. -/
noncomputable def subsetIndexEquiv [Fintype m]
    (s : {s : Finset n // s.card = Fintype.card m}) : m ≃ ↥s.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, s.property])

/-- The reference enumeration, viewed as an injection into the ambient type. -/
noncomputable def subsetIndexMap [Fintype m]
    (s : {s : Finset n // s.card = Fintype.card m}) : m → n :=
  fun i => (subsetIndexEquiv (m := m) s i).val

theorem subsetIndexMap_injective [Fintype m] (s : {s : Finset n // s.card = Fintype.card m}) :
    Function.Injective (subsetIndexMap (m := m) s) := by
  classical
  intro i j h
  apply (subsetIndexEquiv (m := m) s).injective
  exact Subtype.ext h

/-- Permuting a reference enumeration does not change its image. -/
theorem image_subsetIndexMap_comp_perm [Fintype m] [DecidableEq n]
    (s : {s : Finset n // s.card = Fintype.card m}) (σ : Equiv.Perm m) :
    Finset.univ.image (subsetIndexMap (m := m) s ∘ σ) = s.val := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact (subsetIndexEquiv (m := m) s (σ i)).property
  · intro hj
    obtain ⟨i, hi⟩ := (subsetIndexEquiv (m := m) s).surjective ⟨j, hj⟩
    refine Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_univ _, ?_⟩
    change (subsetIndexEquiv (m := m) s (σ (σ.symm i))).val = j
    simpa only [Equiv.apply_symm_apply] using congrArg Subtype.val hi

/-- Group a sum over injections by image, and then by permutations.
    This is a purely combinatorial identity, independent of matrices. -/
theorem sum_injectiveIndexFunctions_by_image [Fintype m] [DecidableEq m]
    [Fintype n] [DecidablePred (fun f : m → n => Function.Injective f)]
    {Q : Type*} [AddCommMonoid Q] (F : (m → n) → Q) :
    (∑ f ∈ (Finset.univ : Finset (m → n)).filter
      (fun f => Function.Injective f), F f) =
    ∑ s : {s : Finset n // s.card = Fintype.card m},
      ∑ σ : Equiv.Perm m, F (subsetIndexMap (m := m) s ∘ σ) := by
  classical
  rw [← Fintype.sum_prod_type' (fun (s : {s : Finset n // s.card = Fintype.card m})
    (σ : Equiv.Perm m) => F (subsetIndexMap (m := m) s ∘ σ))]
  symm
  refine Finset.sum_bij (fun p _ => subsetIndexMap (m := m) p.1 ∘ p.2) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (subsetIndexMap_injective (m := m) p.1).comp p.2.injective⟩
  · intro p _ q _ hpq
    have hs : p.1 = q.1 := by
      apply Subtype.ext
      rw [← image_subsetIndexMap_comp_perm p.1 p.2,
        ← image_subsetIndexMap_comp_perm q.1 q.2, hpq]
    rcases p with ⟨s, σ⟩
    rcases q with ⟨t, τ⟩
    change s = t at hs
    subst t
    have hperm : σ = τ := by
      apply Equiv.ext
      intro i
      apply subsetIndexMap_injective (m := m) s
      exact congrFun hpq i
    rw [hperm]
  · intro f hf
    have hinj := (Finset.mem_filter.mp hf).2
    let s : {s : Finset n // s.card = Fintype.card m} :=
      ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩
    let g : m → ↥s.val := fun i =>
      ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j hij
        exact hinj (congrArg Subtype.val hij)
      · intro j
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
          (show j.val ∈ Finset.univ.image f from j.property)
        exact ⟨i, Subtype.ext hi⟩
    let σ : Equiv.Perm m := (Equiv.ofBijective g hg).trans (subsetIndexEquiv (m := m) s).symm
    refine ⟨(s, σ), Finset.mem_univ _, ?_⟩
    funext i
    change (subsetIndexEquiv (m := m) s ((subsetIndexEquiv (m := m) s).symm (g i))).val = f i
    rw [Equiv.apply_symm_apply]
  · intro p _
    rfl

variable {R : Type*} [CommRing R]

/-- The permutation sum for a fixed choice of columns is a product of minors. -/
theorem sum_permutedIndexFunctions [Fintype m] [DecidableEq m]
    (A : Matrix m n R) (B : Matrix n m R) (e : m → n) :
    (∑ σ : Equiv.Perm m,
      (A.submatrix id (e ∘ σ)).det * ∏ i : m, B (e (σ i)) i) =
    (A.submatrix id e).det * (B.submatrix e id).det := by
  classical
  rw [Matrix.det_apply' (B.submatrix e id), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have h : (A.submatrix id (e ∘ σ)).det =
      (↑↑(Equiv.Perm.sign σ) : R) * (A.submatrix id e).det := by
    exact Matrix.det_permute' σ (A.submatrix id e)
  rw [h]
  change ((↑↑(Equiv.Perm.sign σ) : R) * (A.submatrix id e).det) *
      (∏ i : m, B (e (σ i)) i) =
    (A.submatrix id e).det * ((↑↑(Equiv.Perm.sign σ) : R) * ∏ i : m, B (e (σ i)) i)
  ring

/-- Rectangular Cauchy–Binet, indexed by subsets of the required cardinality. -/
theorem det_mul_eq_sum_indexSubsets [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ s : {s : Finset n // s.card = Fintype.card m},
      (A.submatrix id (subsetIndexMap (m := m) s)).det *
      (B.submatrix (subsetIndexMap (m := m) s) id).det := by
  classical
  rw [det_mul_eq_sum_injectiveIndexFunctions A B,
    sum_injectiveIndexFunctions_by_image]
  apply Finset.sum_congr rfl
  intro s _
  exact sum_permutedIndexFunctions A B (subsetIndexMap (m := m) s)

end Theorie.Reseaux
