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

/-!
# Lifting matrices of determinant one

Let `φ : A → B` be a surjective homomorphism of commutative rings, `B` with finitely many maximal
ideals, for instance finite. For every finite index type `ι`, every matrix of determinant one over
`B` is the image of a matrix of determinant one over `A`. The case `ℤ → ℤ/N` is the surjectivity of
reduction `SL(ι, ℤ) → SL(ι, ℤ/N)`. This is classical; the proof here is by induction on the size,
with only two kinds of matrices of determinant one:

* `1 + e_s vᵀ` with `v_s = 0`, which adds to the coordinate `s` of a vector the combination `v · x`
  of the other coordinates (`reach_rowOp`);
* `1 + u e_sᵀ` with `u_s = 0`, which adds `x_s u` to a vector `x` (`reach_colOp`).

Both have determinant `1` by the matrix determinant lemma, and both lift from `B` to `A` entry by
entry, if zero is lifted to zero. The steps are:

1. **Stable range one for `B`** is the pooled `IsCoprime.exists_isUnit_add_mul`: if `z x + y = 1`
   in `B`, then `x + t y` is a unit for some `t`.
2. **Columns** (`reach_single`): with at least two coordinates, the images of matrices of
   determinant one over `A` carry every unimodular vector of `Bⁿ` to the basis vector `e_s`; the
   last column of a matrix of determinant one is unimodular.
3. **Blocks** (`mem_reductionRange_of_toBlocks`): a matrix of determinant one of the block shape
   `[[C, 0], [r, 1]]` is `diag(C, 1) [[1, 0], [r, 1]]`, a product of images once `C` lifts.
4. **Induction** on the index type (`Fintype.induction_empty_option`).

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

/-- **Unimodular vectors.** Let `φ : A → B` be surjective, `B` with finitely many maximal ideals.
For two distinct coordinates `s ≠ j`, every unimodular vector of `B^ι` is carried to `e_s` by the
image of a matrix of determinant one over `A`. -/
theorem reach_single [Finite (MaximalSpectrum B)] (hφ : Function.Surjective φ) {s j : ι}
    (hj : j ≠ s) {c w : ι → B} (hw : w ⬝ᵥ c = 1) : Reach φ c (Pi.single s 1) := by
  classical
  -- Step 1: make the `s`-coordinate a unit.
  set w' := Function.update w s 0
  have hsplit : w s * c s + w' ⬝ᵥ c = 1 := by
    rw [← hw]
    conv_rhs => rw [show w = w' + Pi.single s (w s) by
      ext i; by_cases hi : i = s <;> simp [w', hi]]
    rw [add_dotProduct, single_dotProduct, add_comm]
  obtain ⟨t, ht⟩ := IsCoprime.exists_isUnit_add_mul ⟨w s, 1, by simpa using hsplit⟩
  have hv : (t • w') s = 0 := by simp [w']
  set a := c s + t * (w' ⬝ᵥ c)
  set x₁ := c + ((t • w') ⬝ᵥ c) • Pi.single s (1 : B)
  have hx₁s : x₁ s = a := by simp [x₁, a, smul_dotProduct]
  obtain ⟨b, hab⟩ : ∃ b, a * b = 1 := ht.exists_right_inv
  refine (reach_rowOp hφ s hv c).trans ?_
  -- Step 2: clear the other coordinates.
  set u₂ : ι → B := fun i ↦ if i = s then 0 else -(x₁ i * b)
  have hu₂s : u₂ s = 0 := by simp [u₂]
  have hx₂ : x₁ + x₁ s • u₂ = a • Pi.single s 1 := by
    ext i
    by_cases hi : i = s
    · subst hi; simp [u₂, hx₁s]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₂, hi, ↓reduceIte, hx₁s,
        Pi.single_apply, mul_zero]
      rw [mul_neg, mul_comm (x₁ i), ← mul_assoc, hab, one_mul,
        add_neg_cancel]
  refine (reach_colOp hφ s hu₂s x₁).trans ?_
  rw [hx₂]
  -- Step 3: turn `a e_s` into `e_s`, through the coordinate `j`.
  have hj' : ∀ {r : B}, (r • Pi.single j (1 : B)) s = 0 := by simp [hj.symm]
  refine (reach_colOp hφ s (hj' (r := (1 - a) * b)) _).trans ?_
  have hx₃ : a • Pi.single s (1 : B) + (a • Pi.single s (1 : B)) s •
      ((1 - a) * b) • Pi.single j (1 : B) =
      a • Pi.single s 1 + (1 - a) • Pi.single j 1 := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne hj]
      rw [mul_comm (1 - a), ← mul_assoc, hab, one_mul]
    · simp [hi]
  rw [hx₃]
  refine (reach_rowOp hφ s (v := Pi.single j 1) (by simp [hj.symm]) _).trans ?_
  have hx₄ : a • Pi.single s (1 : B) + (1 - a) • Pi.single j 1 +
      (Pi.single j (1 : B) ⬝ᵥ (a • Pi.single s (1 : B) + (1 - a) • Pi.single j 1)) •
        Pi.single s 1 = Pi.single s 1 + (1 - a) • Pi.single j 1 := by
    ext i
    by_cases hi : i = s
    · subst hi; simp [hj.symm]
    · simp [hj, hi]
  rw [hx₄]
  refine (reach_colOp hφ s (hj' (r := -(1 - a))) _).trans ⟨1, one_mem _, ?_⟩
  ext i
  by_cases hi : i = s
  · subst hi; simp [hj.symm]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hi, hij]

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
  · have h₁₂ : M'.toBlocks₁₂ = 0 := by
      ext i
      exact isEmptyElim i
    refine mem_reductionRange_of_toBlocks hφ hP M h₁₂ ?_
    have h := M.property
    rw [show (M : Matrix (α ⊕ Unit) (α ⊕ Unit) B) = M' from rfl, ← fromBlocks_toBlocks M',
      h₁₂, det_fromBlocks_zero₁₂, det_isEmpty, one_mul, det_unique] at h
    ext ⟨⟩ ⟨⟩
    exact h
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
