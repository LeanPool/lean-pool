/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.CMHodgeStructures.ExteriorBaseChange
public import LeanPool.CMHodgeStructures.ExteriorBasisPermutation
public import LeanPool.CMHodgeStructures.GaloisEmbeddingBasis

/-!
# Exterior monomial bases and scalar Galois orbits

The exterior basis is built on the scalar extension of the actual rational
exterior power. Its coefficients embed into the complex exterior power,
and scalar Galois conjugation permutes its basis lines with nonzero
multipliers. Rational vectors therefore have Galois-stable monomial support.

Copied from openai/math, commit 0364b3e (Apache-2.0),
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/ExteriorGaloisBasis.lean`.
Modified for Lean Pool: see `LeanPool.CMHodgeStructures`.
-/

@[expose] public section

namespace LeanPool.CMHodgeStructures.CMDecomposition

noncomputable section

open scoped TensorProduct

/-- The basis of `K ⊗[ℚ] ⋀[ℚ]^n V` given by the wedges of the vectors of a basis of `K ⊗[ℚ] V`. -/
def baseChangedExteriorBasis {K V ι : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) K (K ⊗[ℚ] (⋀[ℚ]^n V)) :=
  (b.exteriorPower n).map (exteriorBaseChangeEquiv K V n).symm

theorem coefficientInclusion_exteriorProduct (K : IntermediateField ℚ ℂ)
    (V : Type*) [AddCommGroup V] [Module ℚ V] (n : ℕ) (v : Fin n → K ⊗[ℚ] V) :
    coefficientInclusion K (⋀[ℚ]^n V)
      ((exteriorBaseChangeEquiv K V n).symm (exteriorPower.ιMulti K n v)) =
    (exteriorBaseChangeEquiv ℂ V n).symm
      (exteriorPower.ιMulti ℂ n (fun i => coefficientInclusion K V (v i))) :=
  coefficientMap_exteriorProduct K V n K.val v

theorem baseChangedExteriorBasis_permuted {K V ι : Type*}
    [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (e : Equiv.Perm ι)
    (s : Set.powersetCard ι n) :
    (exteriorBaseChangeEquiv K V n).symm (permutedExteriorVector n b e s) =
      (b.exteriorPower n).repr (permutedExteriorVector n b e s)
        (exteriorIndexPermutation n e s) •
      baseChangedExteriorBasis b n (exteriorIndexPermutation n e s) := by
  have h := congrArg (exteriorBaseChangeEquiv K V n).symm
    (permutedExteriorVector_eq_smul n b e s)
  simpa only [map_smul, baseChangedExteriorBasis, Module.Basis.map_apply] using h

theorem scalarConjugate_baseChangedExteriorBasis {K V ι : Type*}
    [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (g : Gal(K/ℚ)) (e : Equiv.Perm ι)
    (hb : ∀ i, scalarConjugate ℚ K V g (b i) = b (e i)) (s : Set.powersetCard ι n) :
    scalarConjugate ℚ K (⋀[ℚ]^n V) g (baseChangedExteriorBasis b n s) =
      (b.exteriorPower n).repr (permutedExteriorVector n b e s)
        (exteriorIndexPermutation n e s) •
      baseChangedExteriorBasis b n (exteriorIndexPermutation n e s) := by
  have happly : baseChangedExteriorBasis b n s =
      (exteriorBaseChangeEquiv K V n).symm (exteriorPower.ιMulti K n
        (fun i => b (Set.powersetCard.ofFinEmbEquiv.symm s i))) := by
    simp only [baseChangedExteriorBasis, Module.Basis.map_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Function.comp_def]
  rw [happly, scalarConjugate_exteriorProduct]
  simp_rw [hb]
  exact baseChangedExteriorBasis_permuted b n e s

/-- Scalar multiplication on `K ⊗[ℚ] W`, for the instances carried by the field `K`. -/
def fieldSmul {K W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup W] [Module ℚ W]
    (a : K) (x : K ⊗[ℚ] W) : K ⊗[ℚ] W := a • x

/-- Scalar conjugation on `K ⊗[ℚ] W`, for the instances carried by the field `K`. -/
def fieldConjugate {K W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup W] [Module ℚ W]
    (g : Gal(K/ℚ)) (x : K ⊗[ℚ] W) : K ⊗[ℚ] W := scalarConjugate ℚ K W g x

theorem scalarConjugate_eq_smul_of_field (K : IntermediateField ℚ ℂ) (W : Type*)
    [AddCommGroup W] [Module ℚ W] {g : Gal(K/ℚ)} {x y : K ⊗[ℚ] W} {c : K}
    (h : fieldConjugate g x = fieldSmul c y) : scalarConjugate ℚ K W g x = c • y := h

/-- The multiplier contributed by reordering the permuted wedge factors. -/
def permutationFactor {K V ι : Type*}
    [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (e : Equiv.Perm ι) (s : Set.powersetCard ι n) : K :=
  (b.exteriorPower n).repr (permutedExteriorVector n b e s) (exteriorIndexPermutation n e s)

theorem permutationFactor_ne_zero {K V ι : Type*}
    [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (e : Equiv.Perm ι) (s : Set.powersetCard ι n) :
    permutationFactor b n e s ≠ 0 :=
  permutedExteriorVector_coordinate_ne_zero n b e s

theorem fieldConjugate_baseChangedExteriorBasis {K V ι : Type*}
    [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (g : Gal(K/ℚ)) (e : Equiv.Perm ι)
    (hb : ∀ i, scalarConjugate ℚ K V g (b i) = b (e i)) (s : Set.powersetCard ι n) :
    fieldConjugate g (baseChangedExteriorBasis b n s) = fieldSmul (permutationFactor b n e s)
      (baseChangedExteriorBasis b n (exteriorIndexPermutation n e s)) :=
  scalarConjugate_baseChangedExteriorBasis b n g e hb s

/-- The case of a subfield of `ℂ`, with the instances carried by an intermediate field. -/
theorem scalarConjugate_intermediateFieldExteriorBasis (K : IntermediateField ℚ ℂ) {V ι : Type*}
    [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (g : Gal(K/ℚ)) (e : Equiv.Perm ι)
    (hb : ∀ i, scalarConjugate ℚ K V g (b i) = b (e i)) (s : Set.powersetCard ι n) :
    scalarConjugate ℚ K (⋀[ℚ]^n V) g (baseChangedExteriorBasis b n s) =
      permutationFactor b n e s •
      baseChangedExteriorBasis b n (exteriorIndexPermutation n e s) :=
  scalarConjugate_eq_smul_of_field K (⋀[ℚ]^n V)
    (fieldConjugate_baseChangedExteriorBasis b n g e hb s)

variable {U : Type*} [AddCommGroup U] [Module ℚ U]
variable {H : WeightOneHodgeStructure U} (D : CMDecomposition H) (n : ℕ)

open Classical in
/-- A fixed total order on the embedding indices, used to list the factors of a monomial. -/
@[implicit_reducible] def embeddingIndexOrder : LinearOrder D.EmbeddingIndex :=
  linearOrderOfSTO WellOrderingRel

attribute [local instance] embeddingIndexOrder

/-- An exterior basis is indexed by subsets of distinct degree-one embedding indices. -/
abbrev ExteriorIndex := Set.powersetCard D.EmbeddingIndex n

instance exteriorIndexFintype : Fintype (D.ExteriorIndex n) :=
  inferInstanceAs (Fintype (Set.powersetCard D.EmbeddingIndex n))

open Classical in
/-- Exterior embedding basis over the finite common field, on the rational exterior power. -/
def exteriorEmbeddingBasis : Module.Basis (D.ExteriorIndex n) D.commonCoefficientField
    (D.commonCoefficientField ⊗[ℚ] (⋀[ℚ]^n U)) :=
  baseChangedExteriorBasis D.coefficientEmbeddingBasis n

/-- The corresponding exterior basis on the complexification of the rational exterior power. -/
def complexExteriorEmbeddingBasis : Module.Basis (D.ExteriorIndex n) ℂ
    (Complexification (⋀[ℚ]^n U)) :=
  (D.embeddingBasis.exteriorPower n).map (exteriorBaseChangeEquiv ℂ U n).symm

/-- A wedge monomial in any order, including zero monomials with repeated indices. -/
def exteriorMonomial (j : Fin n → D.EmbeddingIndex) :
    D.commonCoefficientField ⊗[ℚ] (⋀[ℚ]^n U) :=
  (exteriorBaseChangeEquiv D.commonCoefficientField U n).symm
    (exteriorPower.ιMulti D.commonCoefficientField n (fun i => D.coefficientEmbeddingBasis (j i)))

theorem exteriorEmbeddingBasis_apply (s : D.ExteriorIndex n) :
    D.exteriorEmbeddingBasis n s = D.exteriorMonomial n (Set.powersetCard.ofFinEmbEquiv.symm s) :=
    by
  unfold CMDecomposition.exteriorMonomial CMDecomposition.exteriorEmbeddingBasis
    baseChangedExteriorBasis
  simp only [Module.Basis.map_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, Function.comp_def]

/-- The coefficient-field basis maps to the corresponding complex exterior basis. -/
theorem coefficientInclusion_exteriorEmbeddingBasis (s : D.ExteriorIndex n) :
    coefficientInclusion D.commonCoefficientField (⋀[ℚ]^n U) (D.exteriorEmbeddingBasis n s) =
      D.complexExteriorEmbeddingBasis n s := by
  rw [D.exteriorEmbeddingBasis_apply]
  simp only [CMDecomposition.exteriorMonomial]
  rw [coefficientInclusion_exteriorProduct]
  simp_rw [D.coefficientInclusion_embeddingBasis]
  unfold CMDecomposition.complexExteriorEmbeddingBasis
  simp only [Module.Basis.map_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, Function.comp_def]

/-- Scalar Galois conjugation acts factor by factor on exterior monomials. -/
theorem scalarConjugate_exteriorMonomial (g : Gal(D.commonCoefficientField/ℚ))
    (j : Fin n → D.EmbeddingIndex) :
    scalarConjugate ℚ D.commonCoefficientField (⋀[ℚ]^n U) g (D.exteriorMonomial n j) =
      D.exteriorMonomial n (fun i => D.galoisIndex g (j i)) := by
  simp only [CMDecomposition.exteriorMonomial]
  rw [scalarConjugate_exteriorProduct]
  simp only [D.scalarConjugate_coefficientEmbeddingBasis]

/-- The induced permutation of exterior-basis index subsets. -/
def galoisExteriorIndex (g : Gal(D.commonCoefficientField/ℚ)) : Equiv.Perm (D.ExteriorIndex n) :=
  exteriorIndexPermutation n (D.galoisIndexEquiv g)

/-- The multiplier contributed by reordering the conjugated wedge factors. -/
def exteriorGaloisFactor (g : Gal(D.commonCoefficientField/ℚ)) (s : D.ExteriorIndex n) :
    D.commonCoefficientField :=
  permutationFactor D.coefficientEmbeddingBasis n (D.galoisIndexEquiv g) s

theorem exteriorGaloisFactor_ne_zero (g : Gal(D.commonCoefficientField/ℚ))
    (s : D.ExteriorIndex n) : D.exteriorGaloisFactor n g s ≠ 0 :=
  permutationFactor_ne_zero D.coefficientEmbeddingBasis n (D.galoisIndexEquiv g) s

theorem galoisIndexEquiv_apply_normalized (g : Gal(D.commonCoefficientField/ℚ))
    (i : D.EmbeddingIndex) : D.galoisIndexEquiv g i = D.galoisIndex g i := rfl

theorem coefficientBasis_action_normalized (g : Gal(D.commonCoefficientField/ℚ))
    (i : D.EmbeddingIndex) :
    scalarConjugate ℚ D.commonCoefficientField U g (D.coefficientEmbeddingBasis i) =
      D.coefficientEmbeddingBasis (D.galoisIndexEquiv g i) := by
  rw [galoisIndexEquiv_apply_normalized]
  exact D.scalarConjugate_coefficientEmbeddingBasis g i

/-- Each exterior-basis line is sent to its Galois-conjugate line with a nonzero multiplier. -/
theorem scalarConjugate_exteriorEmbeddingBasis (g : Gal(D.commonCoefficientField/ℚ))
    (s : D.ExteriorIndex n) :
    scalarConjugate ℚ D.commonCoefficientField (⋀[ℚ]^n U) g (D.exteriorEmbeddingBasis n s) =
      D.exteriorGaloisFactor n g s • D.exteriorEmbeddingBasis n (D.galoisExteriorIndex n g s) := by
  exact scalarConjugate_intermediateFieldExteriorBasis D.commonCoefficientField
    D.coefficientEmbeddingBasis n g (D.galoisIndexEquiv g)
    (D.coefficientBasis_action_normalized g) s

/-- Exterior coordinates transform by the field automorphism and the reordering multiplier. -/
theorem exteriorEmbeddingBasis_repr_scalarConjugate (g : Gal(D.commonCoefficientField/ℚ))
    (x : D.commonCoefficientField ⊗[ℚ] (⋀[ℚ]^n U)) (s : D.ExteriorIndex n) :
    (D.exteriorEmbeddingBasis n).repr
        (scalarConjugate ℚ D.commonCoefficientField (⋀[ℚ]^n U) g x) (D.galoisExteriorIndex n g s) =
      g ((D.exteriorEmbeddingBasis n).repr x s) * D.exteriorGaloisFactor n g s := by
  have hs : scalarConjugate ℚ D.commonCoefficientField (⋀[ℚ]^n U) g x =
      ∑ t, (g ((D.exteriorEmbeddingBasis n).repr x t) * D.exteriorGaloisFactor n g t) •
        D.exteriorEmbeddingBasis n (D.galoisExteriorIndex n g t) := by
    conv_lhs => rw [← (D.exteriorEmbeddingBasis n).sum_repr x]
    simp only [map_sum, scalarConjugate_smul, D.scalarConjugate_exteriorEmbeddingBasis,
      smul_smul]
  rw [hs]
  simp [Finsupp.single_apply, (D.galoisExteriorIndex n g).injective.eq_iff]

/-- Rational exterior classes have nonzero coefficients on entire Galois orbits. -/
theorem rational_exterior_coefficient_ne_zero_iff (g : Gal(D.commonCoefficientField/ℚ))
    (u : ⋀[ℚ]^n U) (s : D.ExteriorIndex n) :
    (D.exteriorEmbeddingBasis n).repr ((1 : D.commonCoefficientField) ⊗ₜ[ℚ] u)
        (D.galoisExteriorIndex n g s) ≠ 0 ↔
      (D.exteriorEmbeddingBasis n).repr ((1 : D.commonCoefficientField) ⊗ₜ[ℚ] u) s ≠ 0 := by
  have he := D.exteriorEmbeddingBasis_repr_scalarConjugate n g
    ((1 : D.commonCoefficientField) ⊗ₜ[ℚ] u) s
  simp only [scalarConjugate_tmul, map_one] at he
  rw [he]
  exact (mul_ne_zero_iff).trans
    ⟨fun hh => (map_ne_zero_iff g g.injective).mp hh.1,
      fun hh => ⟨(map_ne_zero_iff g g.injective).mpr hh, D.exteriorGaloisFactor_ne_zero n g s⟩⟩

end

end LeanPool.CMHodgeStructures.CMDecomposition
