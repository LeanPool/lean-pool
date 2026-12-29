/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Units
import Mathlib.Data.Fintype.Powerset
import LeanPool.CommutativeAlgebraToolkit.SemilocalStableRange
public import Mathlib.Data.Fintype.Option
public import Mathlib.RingTheory.Int.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Surjective

/-!
# Lifting matrices of determinant one

Let `φ : A → B` be a surjective homomorphism of commutative rings, `B` with finitely many maximal
ideals, for instance finite. For every finite index type `ι`, every matrix of determinant one over
`B` is the image of a matrix of determinant one over `A`. The case `ℤ → ℤ/N` is the surjectivity of
reduction `SL(ι, ℤ) → SL(ι, ℤ/N)`. The proof uses elementary row reduction from Tau Ceti,
lifting of the elementary subgroup along `φ`, and induction on the index type.

1. The pooled semilocal unit lemma establishes the bound `TauCeti.HasStableRangeLE B 1`.
2. The transposed elementary action sends any unimodular column to a standard basis vector.
3. A determinant-one matrix of block shape `[[C, 0], [r, 1]]` then lifts as the product
   `diag(C, 1) [[1, 0], [r, 1]]` once the smaller matrix `C` lifts.

## Main results

* `map_surjective_of_surjective`: `SL(ι, A) → SL(ι, B)` is surjective.
* `map_intCast_surjective`: `SL(ι, ℤ) → SL(ι, ℤ/N)` is surjective, for every `N`.
-/

@[expose] public section

namespace LeanPool.LinearGroupsZModN

open Matrix

/-! ### Two kinds of elementary matrices -/

section Elementary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The matrix `1 + u vᵀ`, of determinant `1 + v · u = 1` when `v · u = 0`. -/
def elementary (u v : ι → R) (h : v ⬝ᵥ u = 0) : SpecialLinearGroup ι R :=
  ⟨1 + vecMulVec u v, by
    rw [vecMulVec_eq (ι := Unit), det_one_add_replicateCol_mul_replicateRow, h, add_zero]⟩

theorem elementary_mulVec (u v : ι → R) (h : v ⬝ᵥ u = 0) (x : ι → R) :
    (elementary u v h : Matrix ι ι R) *ᵥ x = x + (v ⬝ᵥ x) • u := by
  simp [elementary, add_mulVec, vecMulVec_mulVec]

/-- Reduction of an elementary matrix applies the homomorphism to both vectors. -/
theorem map_elementary {S : Type*} [CommRing S] (φ : R →+* S) (u v : ι → R)
    (h : v ⬝ᵥ u = 0) :
    SpecialLinearGroup.map φ (elementary u v h) =
      elementary (φ ∘ u) (φ ∘ v) (by rw [← RingHom.map_dotProduct, h, map_zero]) := by
  ext i j
  change φ ((1 + vecMulVec u v) i j) = ((1 : Matrix ι ι S) + vecMulVec (φ ∘ u) (φ ∘ v)) i j
  by_cases hij : i = j <;> simp [vecMulVec_apply, hij]

end Elementary

/-! ### Reachability of vectors under reductions of matrices of determinant one -/

section Reach

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Type*} [CommRing A] [CommRing B]
  {φ : A →+* B}

/-- Along a surjective homomorphism, a vector lifts to a vector which vanishes wherever it does. -/
theorem exists_lift_vec {ι : Type*} (hφ : Function.Surjective φ) (u : ι → B) :
    ∃ u' : ι → A, φ ∘ u' = u ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose g hg using hφ
  refine ⟨fun i ↦ if u i = 0 then 0 else g (u i), ?_, fun i hi ↦ by simp [hi]⟩
  ext i
  by_cases hi : u i = 0 <;> simp [hi, hg]

/-- The images under `φ` of the matrices of determinant one. -/
abbrev reductionRange (ι : Type*) [Fintype ι] [DecidableEq ι] (φ : A →+* B) :
    Subgroup (SpecialLinearGroup ι B) :=
  (SpecialLinearGroup.map (n := ι) φ).range

/-- `x` is carried to `y` by the image under `φ` of a matrix of determinant one. -/
def Reach (φ : A →+* B) (x y : ι → B) : Prop :=
  ∃ g ∈ reductionRange ι φ, (g : Matrix ι ι B) *ᵥ x = y

theorem Reach.trans {x y z : ι → B} (hxy : Reach φ x y) (hyz : Reach φ y z) : Reach φ x z := by
  obtain ⟨g, hg, rfl⟩ := hxy
  obtain ⟨h, hh, rfl⟩ := hyz
  exact ⟨h * g, mul_mem hh hg, by simp [mulVec_mulVec]⟩

/-- **Row operation.** `x ↦ x + (v · x) e_s` for `v_s = 0`. -/
theorem reach_rowOp (hφ : Function.Surjective φ) (s : ι) {v : ι → B} (hv : v s = 0)
    (x : ι → B) : Reach φ x (x + (v ⬝ᵥ x) • Pi.single s 1) := by
  obtain ⟨v', hv', h0⟩ := exists_lift_vec hφ v
  refine ⟨elementary (Pi.single s 1) v (by simp [dotProduct_single, hv]),
    ⟨elementary (Pi.single s 1) v' (by simp [dotProduct_single, h0 s hv]), ?_⟩,
    elementary_mulVec _ _ _ _⟩
  rw [map_elementary]
  congr 1
  ext i
  by_cases hi : i = s
  · subst hi; simp
  · simp [hi]

/-- **Column operation.** `x ↦ x + x_s u` for `u_s = 0`. -/
theorem reach_colOp (hφ : Function.Surjective φ) (s : ι) {u : ι → B} (hu : u s = 0)
    (x : ι → B) : Reach φ x (x + x s • u) := by
  obtain ⟨u', hu', h0⟩ := exists_lift_vec hφ u
  refine ⟨elementary u (Pi.single s 1) (by simp [single_dotProduct, hu]),
    ⟨elementary u' (Pi.single s 1) (by simp [single_dotProduct, h0 s hu]), ?_⟩,
    by simp [elementary_mulVec, single_dotProduct]⟩
  rw [map_elementary]
  congr 1
  ext i
  by_cases hi : i = s
  · subst hi; simp
  · simp [hi]

private theorem stableRange_one [Finite (MaximalSpectrum B)] : TauCeti.HasStableRangeLE B 1 := by
  refine TauCeti.hasStableRangeLE_iff_exists_sum_eq_one.mpr fun a b hab ↦ ?_
  rw [Fin.sum_univ_two] at hab
  have coprime : IsCoprime (a 0) (a 1) := ⟨b 0, b 1, by simpa [mul_comm] using hab⟩
  obtain ⟨t, ht⟩ := coprime.exists_isUnit_add_mul
  obtain ⟨d, hd⟩ := ht.exists_right_inv
  refine ⟨fun _ ↦ t, fun _ ↦ d, ?_⟩
  rw [Fin.sum_univ_one]
  change (a 0 + a 1 * t) * d = 1
  simpa only [mul_comm (a 1) t] using hd

/-- **Unimodular vectors.** Let `φ : A → B` be surjective, `B` with finitely many maximal ideals.
For two distinct coordinates `s ≠ j`, every unimodular vector of `B^ι` is carried to `e_s` by the
image of a matrix of determinant one over `A`. -/
theorem reach_single [Finite (MaximalSpectrum B)] (hφ : Function.Surjective φ) {s j : ι}
    (hj : j ≠ s) {c w : ι → B} (hw : w ⬝ᵥ c = 1) : Reach φ c (Pi.single s 1) := by
  classical
  have hcard : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨j, s, hj⟩
  have hc : Module.IsUnimodular B c :=
    TauCeti.Module.isUnimodular_pi_iff.mpr ⟨w, by
      simpa only [dotProduct, mul_comm] using hw⟩
  obtain ⟨e, he, hrow⟩ :=
    (stableRange_one (B := B)).exists_vecMul_elementarySubgroup_eq_single hcard hc s
  obtain ⟨lift, hlift, hmap⟩ := φ.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq hφ he
  have hdet : (lift : Matrix ι ι A).det = 1 := by
    exact congrArg Units.val (MonoidHom.mem_ker.mp (TauCeti.elementarySubgroup_le_ker_det hlift))
  let g : SpecialLinearGroup ι A := ⟨(lift : Matrix ι ι A)ᵀ, by rw [det_transpose, hdet]⟩
  refine ⟨SpecialLinearGroup.map φ g, ⟨g, rfl⟩, ?_⟩
  have htranspose : (SpecialLinearGroup.map φ g : Matrix ι ι B) = (e : Matrix ι ι B)ᵀ :=
    congrArg (fun u : GL ι B ↦ (u : Matrix ι ι B)ᵀ) hmap
  rw [htranspose, mulVec_transpose]
  exact hrow

end Reach

/-! ### Blocks -/

section Blocks

variable {α : Type*} [Fintype α] [DecidableEq α] {R S : Type*} [CommRing R] [CommRing S]

/-- The block-diagonal matrix `diag(B, 1)`. -/
def blockDiag (B : SpecialLinearGroup α R) : SpecialLinearGroup (α ⊕ Unit) R :=
  ⟨fromBlocks (B : Matrix α α R) 0 0 1, by rw [det_fromBlocks_zero₂₁, B.property, det_one, one_mul]⟩

/-- The lower unipotent block matrix `[[1, 0], [r, 1]]`. -/
def lowerUnipotent (r : Matrix Unit α R) : SpecialLinearGroup (α ⊕ Unit) R :=
  ⟨fromBlocks 1 0 r 1, by rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]⟩

theorem map_blockDiag (φ : R →+* S) (B : SpecialLinearGroup α R) :
    SpecialLinearGroup.map φ (blockDiag B) = blockDiag (SpecialLinearGroup.map φ B) := by
  apply Subtype.ext
  change (fromBlocks (B : Matrix α α R) 0 0 1).map φ = fromBlocks ((B : Matrix α α R).map φ) 0 0 1
  simp [fromBlocks_map]

theorem map_lowerUnipotent (φ : R →+* S) (r : Matrix Unit α R) :
    SpecialLinearGroup.map φ (lowerUnipotent r) = lowerUnipotent (r.map φ) := by
  apply Subtype.ext
  change (fromBlocks (1 : Matrix α α R) 0 r 1).map φ = fromBlocks 1 0 (r.map φ) 1
  simp [fromBlocks_map]

variable {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}

/-- **The block step.** If every matrix of `SL(α, B)` lifts to `A`, then so does every matrix of
`SL(α ⊕ 1, B)` of the shape `[[C, 0], [r, 1]]`: it is `diag(C, 1) [[1, 0], [r, 1]]`. -/
theorem mem_reductionRange_of_toBlocks (hφ : Function.Surjective φ)
    (hP : Function.Surjective (SpecialLinearGroup.map (n := α) φ))
    (M : SpecialLinearGroup (α ⊕ Unit) B)
    (h₁₂ : (M : Matrix (α ⊕ Unit) (α ⊕ Unit) B).toBlocks₁₂ = 0)
    (h₂₂ : (M : Matrix (α ⊕ Unit) (α ⊕ Unit) B).toBlocks₂₂ = 1) :
    M ∈ reductionRange (α ⊕ Unit) φ := by
  set M' := (M : Matrix (α ⊕ Unit) (α ⊕ Unit) B)
  have hM : M' = fromBlocks M'.toBlocks₁₁ 0 M'.toBlocks₂₁ 1 := by
    rw [← h₁₂, ← h₂₂, fromBlocks_toBlocks]
  have hdet : M'.toBlocks₁₁.det = 1 := by
    have h := M.property
    rw [show (M : Matrix (α ⊕ Unit) (α ⊕ Unit) B) = M' from rfl, hM,
      det_fromBlocks_zero₁₂, det_one, mul_one] at h
    exact h
  have hdecomp : M = blockDiag ⟨M'.toBlocks₁₁, hdet⟩ * lowerUnipotent M'.toBlocks₂₁ := by
    apply Subtype.ext
    change M' = fromBlocks M'.toBlocks₁₁ 0 0 1 * fromBlocks 1 0 M'.toBlocks₂₁ 1
    rw [fromBlocks_multiply]
    simpa using hM
  rw [hdecomp]
  choose g hg using hφ
  refine mul_mem ?_ ⟨lowerUnipotent (M'.toBlocks₂₁.map g), ?_⟩
  · obtain ⟨C, hC⟩ := hP ⟨M'.toBlocks₁₁, hdet⟩
    exact ⟨blockDiag C, by rw [map_blockDiag, hC]⟩
  · rw [map_lowerUnipotent]
    congr 1
    ext i j
    simp [hg]

/-- **The inductive step.** If reduction is surjective on `SL(α, ·)`, it is surjective on
`SL(α ⊕ 1, ·)`. -/
theorem surjective_sum_unit [Finite (MaximalSpectrum B)] (hφ : Function.Surjective φ)
    (hP : Function.Surjective (SpecialLinearGroup.map (n := α) φ)) :
    Function.Surjective
      (SpecialLinearGroup.map (n := α ⊕ Unit) φ) := by
  intro M
  change M ∈ reductionRange (α ⊕ Unit) φ
  set M' := (M : Matrix (α ⊕ Unit) (α ⊕ Unit) B)
  rcases isEmpty_or_nonempty α with hα | hα
  · let _ : Subsingleton (α ⊕ Unit) := (Equiv.emptySum α Unit).injective.subsingleton
    exact ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨a⟩ := hα
    set s : α ⊕ Unit := Sum.inr ()
    have hw : (fun i ↦ ((M⁻¹ : SpecialLinearGroup (α ⊕ Unit) B) :
        Matrix (α ⊕ Unit) (α ⊕ Unit) B) s i) ⬝ᵥ (fun i ↦ M' i s) = 1 := by
      have h : ((M⁻¹ * M : SpecialLinearGroup (α ⊕ Unit) B) :
          Matrix (α ⊕ Unit) (α ⊕ Unit) B) s s = 1 := by simp
      rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply] at h
      exact h
    obtain ⟨g, hg, hgc⟩ := reach_single hφ (s := s) (j := Sum.inl a) Sum.inl_ne_inr hw
    have hcol : ∀ i, ((g * M : SpecialLinearGroup (α ⊕ Unit) B) :
        Matrix (α ⊕ Unit) (α ⊕ Unit) B) i s =
          (Pi.single s (1 : B) : α ⊕ Unit → B) i :=
      fun i ↦ by
        rw [← hgc]
        simp [Matrix.mul_apply, mulVec, dotProduct, M']
    have hgA : g * M ∈ reductionRange (α ⊕ Unit) φ := by
      refine mem_reductionRange_of_toBlocks hφ hP _ ?_ ?_
      · ext i ⟨⟩
        simpa [s, Matrix.toBlocks₁₂] using hcol (Sum.inl i)
      · ext ⟨⟩ ⟨⟩
        simpa [s, Matrix.toBlocks₂₂] using hcol s
    simpa using mul_mem (inv_mem hg) hgA

end Blocks

/-! ### The induction -/

section Induction

universe u

variable {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}

/-- Surjectivity of reduction is invariant under reindexing. -/
theorem surjective_of_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β)
    (h : Function.Surjective (SpecialLinearGroup.map (n := α) φ)) :
    Function.Surjective (SpecialLinearGroup.map (n := β) φ) := by
  intro M
  obtain ⟨L, hL⟩ := h (SpecialLinearGroup.reindex B e.symm M)
  refine ⟨SpecialLinearGroup.reindex A e L, ?_⟩
  rw [← SpecialLinearGroup.reindex_map, hL, ← SpecialLinearGroup.symm_reindex]
  exact (SpecialLinearGroup.reindex B e).apply_symm_apply M

/-- Over `ℤ/0 = ℤ`, reduction is the identity. -/
theorem map_intCast_zmod_zero_surjective (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Surjective (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod 0))) := fun A ↦
  ⟨A, by
    ext i j
    exact Int.cast_id⟩

/-- **Lifting matrices of determinant one.** Let `φ : A → B` be a surjective homomorphism of
commutative rings, `B` with finitely many maximal ideals, for instance finite. For every finite
index type `ι`, the homomorphism `SL(ι, A) → SL(ι, B)` is surjective. -/
theorem map_surjective_of_surjective {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}
    [Finite (MaximalSpectrum B)] (hφ : Function.Surjective φ) (ι : Type u) [Fintype ι]
    [DecidableEq ι] : Function.Surjective (SpecialLinearGroup.map (n := ι) φ) := by
  have key : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι],
      Function.Surjective (SpecialLinearGroup.map (n := ι) φ) := by
    refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ [DecidableEq ι],
      Function.Surjective (SpecialLinearGroup.map (n := ι) φ)) ?_ ?_ ?_
    · intro α β _ e h _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      classical
      exact surjective_of_equiv e h
    · intro _ M
      exact ⟨1, Subsingleton.elim _ _⟩
    · intro α _ h _
      classical
      exact surjective_of_equiv (Equiv.optionEquivSumPUnit α).symm (surjective_sum_unit hφ h)
  exact key ι

/-- **Strong approximation for `SL(n, ℤ)`.** For every finite index type `ι` and every `N`,
reduction `SL(ι, ℤ) → SL(ι, ℤ/N)` is surjective. -/
theorem map_intCast_surjective (N : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] :
    Function.Surjective (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod N))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact map_intCast_zmod_zero_surjective ι
  have : NeZero N := ⟨hN⟩
  exact map_surjective_of_surjective ZMod.intCast_surjective ι

end Induction

end LeanPool.LinearGroupsZModN
