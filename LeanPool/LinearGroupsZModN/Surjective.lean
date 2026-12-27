/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.RingTheory.Int.Basic

/-!
# Reduction `SL(n, ℤ) → SL(n, ℤ/N)` is surjective

For every finite index type `ι` and every modulus `N`, every matrix of determinant one over
`ℤ/N` is the reduction of a matrix of determinant one over `ℤ`. This is classical; the proof
here is by induction on the size, with only two kinds of integral matrices of determinant one:

* `rowOp v = 1 + e_s vᵀ` with `v_s = 0`, which adds to the coordinate `s` of a vector the
  combination `v · x` of the other coordinates;
* `colOp u = 1 + u e_sᵀ` with `u_s = 0`, which adds `x_s u` to a vector `x`.

Both have determinant `1` by the matrix determinant lemma, and both lift from `ℤ/N` to `ℤ`
entry by entry. The steps are:

1. **Stable range one for `ℤ/N`** (`exists_isUnit_add_mul`): if `z x + y = 1` in `ℤ/N`, `N ≠ 0`,
   then `x + t y` is a unit for some `t`; take for `t` the product of the primes dividing `N`
   but not `x`.
2. **Columns** (`exists_mulVec_eq_single`): with at least two coordinates, the reductions of
   integral matrices carry every unimodular vector of `(ℤ/N)ⁿ` to the basis vector `e_s`; the
   last column of a matrix of determinant one is unimodular.
3. **Blocks** (`mem_range_of_toBlocks`): a matrix of determinant one of the block shape
   `[[B, 0], [r, 1]]` is `diag(B, 1) [[1, 0], [r, 1]]`, a product of reductions once `B` lifts.
4. **Induction** on the index type (`Fintype.induction_empty_option`).

## Main results

* `map_intCast_surjective`: `SL(ι, ℤ) → SL(ι, ℤ/N)` is surjective, for every `N`.
-/

@[expose] public section

namespace LeanPool.LinearGroupsZModN

open Matrix

/-! ### Stable range one for `ℤ/N` -/

/-- **Stable range one for `ℤ/N`.** For `N ≠ 0`, if `z x + y = 1` in `ℤ/N` then `x + t y` is a
unit for some `t`: take for `t` the product of the primes dividing `N` but not a lift of `x`. -/
theorem exists_isUnit_add_mul {N : ℕ} (hN : N ≠ 0) {x y z : ZMod N} (h : z * x + y = 1) :
    ∃ t : ZMod N, IsUnit (x + t * y) := by
  classical
  obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨Y, rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨Z, rfl⟩ := ZMod.intCast_surjective z
  have hdiv : (N : ℤ) ∣ Z * X + Y - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  set T : ℕ := ∏ p ∈ N.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ X), p with hT
  refine ⟨((T : ℤ) : ZMod N), ?_⟩
  rw [show ((X : ZMod N) + ((T : ℤ) : ZMod N) * (Y : ZMod N)) = ((X + T * Y : ℤ) : ZMod N) by
    push_cast; ring, ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast]
  refine Nat.coprime_of_dvd fun k hk hkN hkXY ↦ ?_
  have hkZ : Prime (k : ℤ) := Nat.prime_iff_prime_int.mp hk
  have hkN' : (k : ℤ) ∣ N := Int.natCast_dvd_natCast.mpr hkN
  have hkXY' : (k : ℤ) ∣ X + T * Y := Int.natCast_dvd.mpr hkXY
  have hk1 : ¬ (k : ℤ) ∣ 1 := hkZ.not_dvd_one
  by_cases hkX : (k : ℤ) ∣ X
  · have hTY : (k : ℤ) ∣ T * Y := by simpa using dvd_sub hkXY' hkX
    rcases hkZ.dvd_or_dvd hTY with hkT | hkY
    · obtain ⟨p, hp, hkp⟩ := Prime.dvd_finsetProd_iff (Nat.Prime.prime hk) _ |>.mp
        (Int.natCast_dvd_natCast.mp hkT)
      rw [Finset.mem_filter] at hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      rw [(Nat.prime_dvd_prime_iff_eq hk hp').mp hkp] at hkX
      exact hp.2 hkX
    · apply hk1
      have h1 := dvd_trans hkN' hdiv
      have h2 : (k : ℤ) ∣ Z * X + Y := dvd_add (dvd_mul_of_dvd_right hkX _) hkY
      simpa using dvd_sub h2 h1
  · apply hkX
    have hkT : (k : ℤ) ∣ T :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun p : ℕ ↦ p) (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hk, hkN, hN⟩, hkX⟩))
    simpa using dvd_sub hkXY' (dvd_mul_of_dvd_left hkT Y)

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

/-- Reduction of `1 + u vᵀ` is `1 + ū v̄ᵀ`. -/
theorem map_elementary {S : Type*} [CommRing S] (φ : R →+* S) (u v : ι → R)
    (h : v ⬝ᵥ u = 0) (h' : (φ ∘ v) ⬝ᵥ (φ ∘ u) = 0) :
    SpecialLinearGroup.map φ (elementary u v h) = elementary (φ ∘ u) (φ ∘ v) h' := by
  ext i j
  change φ ((1 + vecMulVec u v) i j) = ((1 : Matrix ι ι S) + vecMulVec (φ ∘ u) (φ ∘ v)) i j
  by_cases hij : i = j <;> simp [vecMulVec_apply, hij]

end Elementary

/-- The integral lift of a vector of `ℤ/N`. -/
def liftVec {ι : Type*} {N : ℕ} (u : ι → ZMod N) : ι → ℤ := fun i ↦ ((u i).cast : ℤ)

@[simp] theorem intCast_liftVec {ι : Type*} {N : ℕ} (u : ι → ZMod N) (i : ι) :
    ((liftVec u i : ℤ) : ZMod N) = u i := by
  simp [liftVec]

theorem liftVec_apply_eq_zero {ι : Type*} {N : ℕ} {u : ι → ZMod N} {s : ι} (hu : u s = 0) :
    liftVec u s = 0 := by
  simp [liftVec, hu]

/-! ### Reachability of vectors under reductions of integral matrices -/

section Reach

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The reductions modulo `N` of integral matrices of determinant one. -/
abbrev reductionRange (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Subgroup (SpecialLinearGroup ι (ZMod N)) :=
  (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod N))).range

/-- `x` is carried to `y` by the reduction of an integral matrix of determinant one. -/
def Reach (x y : ι → ZMod N) : Prop :=
  ∃ g ∈ reductionRange ι N, (g : Matrix ι ι (ZMod N)) *ᵥ x = y

theorem Reach.trans {x y z : ι → ZMod N} (hxy : Reach x y) (hyz : Reach y z) : Reach x z := by
  obtain ⟨g, hg, rfl⟩ := hxy
  obtain ⟨h, hh, rfl⟩ := hyz
  exact ⟨h * g, mul_mem hh hg, by simp [mulVec_mulVec]⟩

theorem elementary_mem_reductionRange (u v : ι → ZMod N) (h : v ⬝ᵥ u = 0)
    (h' : liftVec v ⬝ᵥ liftVec u = 0) : elementary u v h ∈ reductionRange ι N := by
  have hu : (Int.castRingHom (ZMod N)) ∘ liftVec u = u := funext fun i ↦ by simp
  have hv : (Int.castRingHom (ZMod N)) ∘ liftVec v = v := funext fun i ↦ by simp
  refine ⟨elementary _ _ h', ?_⟩
  rw [map_elementary _ _ _ _ (by rw [hu, hv]; exact h)]
  ext i j
  simp [elementary, vecMulVec_apply]

/-- **Row operation.** `x ↦ x + (v · x) e_s` for `v_s = 0`. -/
theorem reach_rowOp (s : ι) {v : ι → ZMod N} (hv : v s = 0) (x : ι → ZMod N) :
    Reach x (x + (v ⬝ᵥ x) • Pi.single s 1) := by
  refine ⟨elementary (Pi.single s 1) v (by simp [dotProduct_single, hv]),
    elementary_mem_reductionRange _ _ _ ?_, elementary_mulVec _ _ _ _⟩
  have : liftVec (N := N) (Pi.single s 1) = Pi.single s (((1 : ZMod N).cast : ℤ)) := by
    ext i
    by_cases hi : i = s
    · subst hi; simp [liftVec]
    · simp [liftVec, hi]
  rw [this, dotProduct_single, liftVec_apply_eq_zero hv, zero_mul]

/-- **Column operation.** `x ↦ x + x_s u` for `u_s = 0`. -/
theorem reach_colOp (s : ι) {u : ι → ZMod N} (hu : u s = 0) (x : ι → ZMod N) :
    Reach x (x + x s • u) := by
  refine ⟨elementary u (Pi.single s 1) (by simp [single_dotProduct, hu]),
    elementary_mem_reductionRange _ _ _ ?_, by simp [elementary_mulVec, single_dotProduct]⟩
  have : liftVec (N := N) (Pi.single s 1) = Pi.single s (((1 : ZMod N).cast : ℤ)) := by
    ext i
    by_cases hi : i = s
    · subst hi; simp [liftVec]
    · simp [liftVec, hi]
  rw [this, single_dotProduct, liftVec_apply_eq_zero hu, mul_zero]

/-- **Unimodular vectors.** For `N ≠ 0` and two distinct coordinates `s ≠ j`, every unimodular
vector of `(ℤ/N)^ι` is carried to `e_s` by the reduction of an integral matrix of determinant
one. -/
theorem reach_single (hN : N ≠ 0) {s j : ι} (hj : j ≠ s) {c w : ι → ZMod N}
    (hw : w ⬝ᵥ c = 1) : Reach c (Pi.single s 1) := by
  classical
  -- Step 1: make the `s`-coordinate a unit.
  set w' := Function.update w s 0 with hw'
  have hsplit : w s * c s + w' ⬝ᵥ c = 1 := by
    rw [← hw]
    conv_rhs => rw [show w = w' + Pi.single s (w s) by
      ext i; by_cases hi : i = s <;> simp [w', hi]]
    rw [add_dotProduct, single_dotProduct, add_comm]
  obtain ⟨t, ht⟩ := exists_isUnit_add_mul hN hsplit
  have hv : (t • w') s = 0 := by simp [w']
  set a := c s + t * (w' ⬝ᵥ c) with ha
  set x₁ := c + ((t • w') ⬝ᵥ c) • Pi.single s (1 : ZMod N) with hx₁
  have hx₁s : x₁ s = a := by simp [x₁, a, smul_dotProduct]
  have hx₁i : ∀ i, i ≠ s → x₁ i = c i := fun i hi ↦ by simp [x₁, hi]
  refine (reach_rowOp s hv c).trans ?_
  -- Step 2: clear the other coordinates.
  set u₂ : ι → ZMod N := fun i ↦ if i = s then 0 else -(x₁ i * a⁻¹) with hu₂
  have hu₂s : u₂ s = 0 := by simp [u₂]
  have hx₂ : x₁ + x₁ s • u₂ = a • Pi.single s 1 := by
    ext i
    by_cases hi : i = s
    · subst hi; simp [u₂, hx₁s]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₂, hi, ↓reduceIte, hx₁s,
        Pi.single_apply, mul_zero]
      rw [mul_neg, mul_comm (x₁ i), ← mul_assoc, ZMod.mul_inv_of_unit _ ht, one_mul,
        add_neg_cancel]
  refine (reach_colOp s hu₂s x₁).trans ?_
  rw [hx₂]
  -- Step 3: turn `a e_s` into `e_s`, through the coordinate `j`.
  have hj' : ∀ {b : ZMod N}, (b • Pi.single j (1 : ZMod N)) s = 0 := by simp [hj.symm]
  refine (reach_colOp s (hj' (b := (1 - a) * a⁻¹)) _).trans ?_
  have hx₃ : a • Pi.single s (1 : ZMod N) + (a • Pi.single s (1 : ZMod N)) s •
      ((1 - a) * a⁻¹) • Pi.single j (1 : ZMod N) =
      a • Pi.single s 1 + (1 - a) • Pi.single j 1 := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne hj]
      rw [mul_comm (1 - a), ← mul_assoc, ZMod.mul_inv_of_unit _ ht, one_mul]
    · simp [hi]
  rw [hx₃]
  refine (reach_rowOp s (v := Pi.single j 1) (by simp [hj.symm]) _).trans ?_
  have hx₄ : a • Pi.single s (1 : ZMod N) + (1 - a) • Pi.single j 1 +
      (Pi.single j (1 : ZMod N) ⬝ᵥ (a • Pi.single s (1 : ZMod N) + (1 - a) • Pi.single j 1)) •
        Pi.single s 1 = Pi.single s 1 + (1 - a) • Pi.single j 1 := by
    ext i
    by_cases hi : i = s
    · subst hi; simp [hj.symm]
    · simp [hj, hi]
  rw [hx₄]
  refine (reach_colOp s (hj' (b := -(1 - a))) _).trans ⟨1, one_mem _, ?_⟩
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

variable {N : ℕ}

/-- **The block step.** If every matrix of `SL(α, ℤ/N)` lifts, then so does every matrix of
`SL(α ⊕ 1, ℤ/N)` of the shape `[[B, 0], [r, 1]]`: it is `diag(B, 1) [[1, 0], [r, 1]]`. -/
theorem mem_reductionRange_of_toBlocks
    (hP : Function.Surjective (SpecialLinearGroup.map (n := α) (Int.castRingHom (ZMod N))))
    (M : SpecialLinearGroup (α ⊕ Unit) (ZMod N))
    (h₁₂ : (M : Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N)).toBlocks₁₂ = 0)
    (h₂₂ : (M : Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N)).toBlocks₂₂ = 1) :
    M ∈ reductionRange (α ⊕ Unit) N := by
  set M' := (M : Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N))
  have hM : M' = fromBlocks M'.toBlocks₁₁ 0 M'.toBlocks₂₁ 1 := by
    rw [← h₁₂, ← h₂₂, fromBlocks_toBlocks]
  have hB : M'.toBlocks₁₁.det = 1 := by
    have h := M.property
    rw [show (M : Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N)) = M' from rfl, hM,
      det_fromBlocks_zero₁₂, det_one, mul_one] at h
    exact h
  have hdecomp : M = blockDiag ⟨M'.toBlocks₁₁, hB⟩ * lowerUnipotent M'.toBlocks₂₁ := by
    apply Subtype.ext
    change M' = fromBlocks M'.toBlocks₁₁ 0 0 1 * fromBlocks 1 0 M'.toBlocks₂₁ 1
    rw [fromBlocks_multiply]
    simpa using hM
  rw [hdecomp]
  refine mul_mem ?_ ⟨lowerUnipotent (M'.toBlocks₂₁.map fun x ↦ ((x.cast : ℤ))), ?_⟩
  · obtain ⟨B, hB'⟩ := hP ⟨M'.toBlocks₁₁, hB⟩
    exact ⟨blockDiag B, by rw [map_blockDiag, hB']⟩
  · rw [map_lowerUnipotent]
    congr 1
    ext i j
    simp

/-- **The inductive step.** If reduction is surjective on `SL(α, ·)`, it is surjective on
`SL(α ⊕ 1, ·)`. -/
theorem surjective_sum_unit (hN : N ≠ 0)
    (hP : Function.Surjective (SpecialLinearGroup.map (n := α) (Int.castRingHom (ZMod N)))) :
    Function.Surjective
      (SpecialLinearGroup.map (n := α ⊕ Unit) (Int.castRingHom (ZMod N))) := by
  intro A
  change A ∈ reductionRange (α ⊕ Unit) N
  set A' := (A : Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N))
  rcases isEmpty_or_nonempty α with hα | hα
  · have h₁₂ : A'.toBlocks₁₂ = 0 := by
      ext i
      exact isEmptyElim i
    refine mem_reductionRange_of_toBlocks hP A h₁₂ ?_
    have h := A.property
    rw [show (A : Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N)) = A' from rfl, ← fromBlocks_toBlocks A',
      h₁₂, det_fromBlocks_zero₁₂, det_isEmpty, one_mul, det_unique] at h
    ext ⟨⟩ ⟨⟩
    exact h
  · obtain ⟨a⟩ := hα
    set s : α ⊕ Unit := Sum.inr ()
    have hw : (fun i ↦ ((A⁻¹ : SpecialLinearGroup (α ⊕ Unit) (ZMod N)) :
        Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N)) s i) ⬝ᵥ (fun i ↦ A' i s) = 1 := by
      have h : ((A⁻¹ * A : SpecialLinearGroup (α ⊕ Unit) (ZMod N)) :
          Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N)) s s = 1 := by simp
      rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply] at h
      exact h
    obtain ⟨g, hg, hgc⟩ := reach_single hN (s := s) (j := Sum.inl a) Sum.inl_ne_inr hw
    have hcol : ∀ i, ((g * A : SpecialLinearGroup (α ⊕ Unit) (ZMod N)) :
        Matrix (α ⊕ Unit) (α ⊕ Unit) (ZMod N)) i s =
          (Pi.single s (1 : ZMod N) : α ⊕ Unit → ZMod N) i :=
      fun i ↦ by
        rw [← hgc]
        simp [Matrix.mul_apply, mulVec, dotProduct, A']
    have hgA : g * A ∈ reductionRange (α ⊕ Unit) N := by
      refine mem_reductionRange_of_toBlocks hP _ ?_ ?_
      · ext i ⟨⟩
        simpa [s, Matrix.toBlocks₁₂] using hcol (Sum.inl i)
      · ext ⟨⟩ ⟨⟩
        simpa [s, Matrix.toBlocks₂₂] using hcol s
    simpa using mul_mem (inv_mem hg) hgA

end Blocks

/-! ### The induction -/

section Induction

universe u

variable {N : ℕ}

/-- Surjectivity of reduction is invariant under reindexing. -/
theorem surjective_of_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β)
    (h : Function.Surjective (SpecialLinearGroup.map (n := α) (Int.castRingHom (ZMod N)))) :
    Function.Surjective (SpecialLinearGroup.map (n := β) (Int.castRingHom (ZMod N))) := by
  intro B
  obtain ⟨A, hA⟩ := h (SpecialLinearGroup.reindex (ZMod N) e.symm B)
  refine ⟨SpecialLinearGroup.reindex ℤ e A, ?_⟩
  ext i j
  have h := congrArg (fun M : SpecialLinearGroup α (ZMod N) ↦
    (M : Matrix α α (ZMod N)) (e.symm i) (e.symm j)) hA
  change (((A : Matrix α α ℤ) (e.symm i) (e.symm j) : ℤ) : ZMod N) =
    (B : Matrix β β (ZMod N)) (e.symm.symm (e.symm i)) (e.symm.symm (e.symm j)) at h
  change (((A : Matrix α α ℤ) (e.symm i) (e.symm j) : ℤ) : ZMod N) = (B : Matrix β β (ZMod N)) i j
  simpa using h

/-- Over `ℤ/0 = ℤ`, reduction is the identity. -/
theorem map_intCast_zmod_zero_surjective (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Surjective (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod 0))) := fun A ↦
  ⟨A, by
    ext i j
    exact Int.cast_id⟩

/-- **Strong approximation for `SL(n, ℤ)`.** For every finite index type `ι` and every `N`,
reduction `SL(ι, ℤ) → SL(ι, ℤ/N)` is surjective. -/
theorem map_intCast_surjective (N : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] :
    Function.Surjective (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod N))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact map_intCast_zmod_zero_surjective ι
  have key : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι],
      Function.Surjective (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod N))) := by
    refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ [DecidableEq ι],
      Function.Surjective (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod N))))
      ?_ ?_ ?_
    · intro α β _ e h _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      classical
      exact surjective_of_equiv e h
    · intro _ B
      exact ⟨1, Subsingleton.elim _ _⟩
    · intro α _ h _
      classical
      exact surjective_of_equiv (Equiv.optionEquivSumPUnit α).symm (surjective_sum_unit hN h)
  exact key ι

end Induction

end LeanPool.LinearGroupsZModN
