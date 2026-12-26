/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic

/-! Nonnormal cosets with normalized representatives, subgroup-valued cocycle and the literal
monomial unitary representation. -/

@[expose] public section

noncomputable section
namespace C126NonnormalFiniteIndex
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- The catalyst index with a coset label and a coordinate within that coset. -/
abbrev Cat (Q D : Type) := Sigma (fun _ : Q => D)
/-- Complex square matrices on an index type. -/
abbrev Sq (A : Type) := Matrix A A ℂ

section Monomial
variable {Q D : Type} [Fintype Q] [Fintype D]

/-- Ordinary matrix, including all unequal-sector entries. -/
def monomial (e : Q ≃ Q) (W : Q → Sq D) : Sq (Cat Q D) :=
  fun x y => if x.1 = e y.1 then W y.1 x.2 y.2 else 0

theorem monomial_mul (e f : Q ≃ Q) (W Z : Q → Sq D) :
    monomial e W * monomial f Z =
      monomial (f.trans e) (fun q => W (f q) * Z q) := by
  classical
  ext x y
  rcases x with ⟨p,a⟩
  rcases y with ⟨q,b⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single (f q)]
  · by_cases hp : p = e (f q)
    · simp [monomial, hp, Matrix.mul_apply]
    · simp [monomial, hp]
  · intro r _ hr
    simp [monomial, hr]
  · simp

omit [Fintype Q] [Fintype D] in
theorem monomial_adj (e : Q ≃ Q) (W : Q → Sq D) :
    (monomial e W)ᴴ = monomial e.symm (fun p => (W (e.symm p))ᴴ) := by
  classical
  ext x y
  rcases x with ⟨p,a⟩
  rcases y with ⟨q,b⟩
  by_cases h : q = e p
  · subst q
    simp [monomial, Matrix.conjTranspose_apply]
  · have h' : p ≠ e.symm q := by
      intro hp
      apply h
      rw [hp]
      simp
    simp [monomial, Matrix.conjTranspose_apply, h, h']

omit [Fintype Q] [Fintype D] in
theorem monomial_one :
    monomial (Equiv.refl Q) (fun _ => (1 : Sq D)) = (1 : Sq (Cat Q D)) := by
  classical
  ext x y
  rcases x with ⟨p,a⟩
  rcases y with ⟨q,b⟩
  by_cases h : p = q
  · subst q
    simp [monomial, Matrix.one_apply]
  · have h' : (⟨p,a⟩ : Cat Q D) ≠ ⟨q,b⟩ := by
      intro he
      exact h (congrArg Sigma.fst he)
    simp [monomial, h, h']

/-- BOTH equations are proved before packaging a unitary subtype. -/
theorem monomial_unitary (e : Q ≃ Q)
    (W : Q → Matrix.unitaryGroup D ℂ) :
    (monomial e (fun q => (W q : Sq D)))ᴴ *
        monomial e (fun q => (W q : Sq D)) = 1 ∧
      monomial e (fun q => (W q : Sq D)) *
        (monomial e (fun q => (W q : Sq D)))ᴴ = 1 := by
  classical
  constructor
  · rw [monomial_adj, monomial_mul]
    have he : e.trans e.symm = Equiv.refl Q := by ext q; simp
    have hw : (fun q => ((W (e.symm (e q)) : Sq D))ᴴ * (W q : Sq D)) =
        (fun _ => (1 : Sq D)) := by
      funext q
      simpa only [Equiv.symm_apply_apply, Matrix.star_eq_conjTranspose] using (W q).property.1
    rw [he, hw]
    exact monomial_one
  · rw [monomial_adj, monomial_mul]
    have he : e.symm.trans e = Equiv.refl Q := by ext q; simp
    have hw : (fun q => (W (e.symm q) : Sq D) * ((W (e.symm q) : Sq D))ᴴ) =
        (fun _ => (1 : Sq D)) := by
      funext q
      exact (W (e.symm q)).property.2
    rw [he, hw]
    exact monomial_one

end Monomial

section Cosets
variable {G : Type} [Group G] (K : Subgroup G)

/-- The coset containing the identity element. -/
def identityCoset : G ⧸ K := QuotientGroup.mk (1 : G)

/-- Override the arbitrary quotient section at the identity coset. -/
def representative (q : G ⧸ K) : G :=
  if q = identityCoset K then 1 else q.out

@[simp] theorem representative_identity : representative K (identityCoset K) = 1 := by
  simp [representative]

@[simp] theorem mk_representative (q : G ⧸ K) :
    (QuotientGroup.mk (representative K q) : G ⧸ K) = q := by
  classical
  by_cases h : q = identityCoset K
  · subst q
    simp [representative, identityCoset]
  · simp [representative, h]

/-- The permutation of left cosets given by left multiplication by `g`. -/
def cosetPermutation (g : G) : (G ⧸ K) ≃ (G ⧸ K) where
  toFun q := g • q
  invFun q := g⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp

@[simp] theorem cosetPermutation_apply (g : G) (q : G ⧸ K) :
    cosetPermutation K g q = g • q := rfl

theorem cocycle_mem (g : G) (q : G ⧸ K) :
    (representative K (g • q))⁻¹ * g * representative K q ∈ K := by
  have he : (QuotientGroup.mk (representative K (g • q)) : G ⧸ K) =
      QuotientGroup.mk (g * representative K q) := by
    rw [mk_representative]
    calc
      g • q = g • (QuotientGroup.mk (representative K q) : G ⧸ K) := by rw [mk_representative]
      _ = QuotientGroup.mk (g * representative K q) := rfl
  simpa only [mul_assoc] using (QuotientGroup.eq.mp he)

/-- The subgroup element relating the translated representative to the chosen representative of the
translated coset. -/
def cocycle (g : G) (q : G ⧸ K) : K :=
  ⟨(representative K (g • q))⁻¹ * g * representative K q, cocycle_mem K g q⟩

theorem representative_cocycle (g : G) (q : G ⧸ K) :
    representative K (g • q) * (cocycle K g q : G) = g * representative K q := by
  change representative K (g • q) *
    ((representative K (g • q))⁻¹ * g * representative K q) = _
  group

@[simp] theorem cocycle_one (q : G ⧸ K) : cocycle K 1 q = 1 := by
  apply Subtype.ext
  change (representative K (1 • q))⁻¹ * 1 * representative K q = 1
  simp

theorem cocycle_mul (g h : G) (q : G ⧸ K) :
    cocycle K (g * h) q = cocycle K g (h • q) * cocycle K h q := by
  apply Subtype.ext
  change (representative K ((g * h) • q))⁻¹ * (g * h) * representative K q =
    ((representative K (g • (h • q)))⁻¹ * g * representative K (h • q)) *
      ((representative K (h • q))⁻¹ * h * representative K q)
  rw [mul_smul]
  group

theorem cocycle_inv (g : G) (q : G ⧸ K) :
    cocycle K g⁻¹ (g • q) = (cocycle K g q)⁻¹ := by
  have h := cocycle_mul K g⁻¹ g q
  simp only [inv_mul_cancel, cocycle_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

@[simp] theorem subgroup_identityCoset (k : K) :
    (k : G) • identityCoset K = identityCoset K := by
  change (QuotientGroup.mk ((k : G) * 1) : G ⧸ K) = QuotientGroup.mk 1
  apply QuotientGroup.eq.mpr
  simp

@[simp] theorem cocycle_subgroup_identity (k : K) :
    cocycle K (k : G) (identityCoset K) = k := by
  apply Subtype.ext
  simp [cocycle, subgroup_identityCoset, representative_identity]

section Finite
variable [K.FiniteIndex] {D : Type} [Fintype D]
/-- The finite coset index used by the induced matrix construction. -/
local instance pilotCosetFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex

/-- The induced representation matrix whose coset blocks are determined by the subgroup cocycle. -/
def inducedMatrix (VD : K →* Matrix.unitaryGroup D ℂ) (g : G) :
    Sq (Cat (G ⧸ K) D) :=
  monomial (cosetPermutation K g) (fun q => (VD (cocycle K g q) : Sq D))

theorem inducedMatrix_unitary (VD : K →* Matrix.unitaryGroup D ℂ) (g : G) :
    (inducedMatrix K VD g)ᴴ * inducedMatrix K VD g = 1 ∧
      inducedMatrix K VD g * (inducedMatrix K VD g)ᴴ = 1 := by
  have hm := monomial_unitary (cosetPermutation K g) (fun q => VD (cocycle K g q))
  constructor
  · ext x y
    by_cases hxy : x = y <;>
      simpa only [inducedMatrix, Matrix.one_apply, hxy] using
        congrFun (congrFun hm.1 x) y
  · ext x y
    by_cases hxy : x = y <;>
      simpa only [inducedMatrix, Matrix.one_apply, hxy] using
        congrFun (congrFun hm.2 x) y

omit [K.FiniteIndex] in
@[simp] theorem inducedMatrix_one (VD : K →* Matrix.unitaryGroup D ℂ) :
    inducedMatrix K VD 1 = 1 := by
  have hp : cosetPermutation K (1 : G) = Equiv.refl (G ⧸ K) := by ext q; simp
  simp only [inducedMatrix, hp, cocycle_one, map_one, Matrix.UnitaryGroup.one_val]
  have hm := monomial_one (Q := G ⧸ K) (D := D)
  ext x y
  by_cases hxy : x = y <;>
    simpa only [Matrix.one_apply, hxy] using
      congrFun (congrFun hm x) y

theorem inducedMatrix_mul (VD : K →* Matrix.unitaryGroup D ℂ) (g h : G) :
    inducedMatrix K VD (g * h) = inducedMatrix K VD g * inducedMatrix K VD h := by
  rw [inducedMatrix, inducedMatrix, inducedMatrix, monomial_mul]
  have hp : cosetPermutation K (g * h) =
      (cosetPermutation K h).trans (cosetPermutation K g) := by
    ext q
    exact mul_smul g h q
  rw [hp]
  congr 1
  funext q
  simp only [cosetPermutation_apply, cocycle_mul, map_mul, Matrix.UnitaryGroup.mul_val]

/-- A genuine ordinary unitary-valued homomorphism, constructed from VD. -/
def inducedRepresentation (VD : K →* Matrix.unitaryGroup D ℂ) :
    G →* Matrix.unitaryGroup (Cat (G ⧸ K) D) ℂ where
  toFun g := ⟨inducedMatrix K VD g, inducedMatrix_unitary K VD g⟩
  map_one' := by
    apply Subtype.ext
    exact inducedMatrix_one K VD
  map_mul' g h := by
    apply Subtype.ext
    exact inducedMatrix_mul K VD g h

end Finite
end Cosets
end C126NonnormalFiniteIndex

/- Ordinary exact rooted audits for every owned named declaration. -/
