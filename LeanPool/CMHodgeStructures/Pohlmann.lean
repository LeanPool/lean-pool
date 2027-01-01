/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.CMHodgeStructures.ExteriorHodgeType
public import LeanPool.CMHodgeStructures.ScalarDescent

/-!
# Pohlmann's criterion for a CM decomposition

`CMDecomposition.rational_exterior_hodge_mem_orbitBalanced` says that a rational vector of
type `(p, p)` in the `2p`-th exterior power is supported on the embedding monomials which are
balanced at every Galois conjugate. This file, which has no counterpart in openai/math, adds the
two converse statements.

* A rational vector supported on such monomials is of type `(p, p)`, so the condition is an
  equivalence.
* Every such monomial lies in the complex span of the rational vectors of type `(p, p)`, by
  Galois descent. Hence that span is exactly the span of the orbitwise balanced monomials.

The second statement is the linear algebra behind Pohlmann's description of the Hodge classes
of an abelian variety of CM type.
-/

@[expose] public section

namespace LeanPool.CMHodgeStructures

noncomputable section

open scoped TensorProduct

/-- If the index set `T` is stable under a permutation action describing scalar conjugation on a
basis `b`, every exterior basis vector indexed by `T` is a combination of rational vectors whose
own coordinates are supported on `T`. -/
theorem exists_rational_expansion {K V ι : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (e : Gal(K/ℚ) → Equiv.Perm ι)
    (hb : ∀ g i, scalarConjugate ℚ K V g (b i) = b (e g i)) (T : Set (Set.powersetCard ι n))
    (hT : ∀ g, ∀ s ∈ T, exteriorIndexPermutation n (e g) s ∈ T) {s : Set.powersetCard ι n}
    (hs : s ∈ T) :
    ∃ (m : ℕ) (c : Fin m → K) (u : Fin m → ⋀[ℚ]^n V),
      CMDecomposition.baseChangedExteriorBasis b n s = ∑ i, c i ⊗ₜ[ℚ] u i ∧
      ∀ i t, (CMDecomposition.baseChangedExteriorBasis b n).repr ((1 : K) ⊗ₜ[ℚ] u i) t ≠ 0 →
        t ∈ T := by
  classical
  let B := CMDecomposition.baseChangedExteriorBasis b n
  obtain ⟨m, c, u, hx, hu⟩ := exists_baseField_expansion_of_conjugates ℚ K (⋀[ℚ]^n V)
    (Submodule.span K (B '' T)) (x := B s) (fun g => by
      rw [CMDecomposition.scalarConjugate_baseChangedExteriorBasis b n g (e g) (hb g) s]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hT g s hs, rfl⟩))
  exact ⟨m, c, u, hx, fun i t ht =>
    B.mem_span_image.mp (hu i) (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ht))⟩

/-- The case of a subfield of `ℂ`, with the instances carried by an intermediate field. -/
theorem exists_rational_expansion_intermediateField (K : IntermediateField ℚ ℂ) {V ι : Type*}
    [NumberField K] [IsGalois ℚ K] [AddCommGroup V] [Module ℚ V] [LinearOrder ι]
    (b : Module.Basis ι K (K ⊗[ℚ] V)) (n : ℕ) (e : Gal(K/ℚ) → Equiv.Perm ι)
    (hb : ∀ g i, scalarConjugate ℚ K V g (b i) = b (e g i)) (T : Set (Set.powersetCard ι n))
    (hT : ∀ g, ∀ s ∈ T, exteriorIndexPermutation n (e g) s ∈ T) {s : Set.powersetCard ι n}
    (hs : s ∈ T) :
    ∃ (m : ℕ) (c : Fin m → K) (u : Fin m → ⋀[ℚ]^n V),
      CMDecomposition.baseChangedExteriorBasis b n s = ∑ i, c i ⊗ₜ[ℚ] u i ∧
      ∀ i t, (CMDecomposition.baseChangedExteriorBasis b n).repr ((1 : K) ⊗ₜ[ℚ] u i) t ≠ 0 →
        t ∈ T :=
  exists_rational_expansion b n e hb T hT hs

namespace CMDecomposition

variable {U : Type*} [AddCommGroup U] [Module ℚ U]
variable {H : WeightOneHodgeStructure U} (D : CMDecomposition H) (n : ℕ)

/-- An orbitwise balanced monomial is in particular balanced. -/
theorem orbitBalancedExteriorSubspace_le_balanced :
    D.orbitBalancedExteriorSubspace n ≤ D.balancedExteriorSubspace n :=
  Submodule.span_mono (Set.image_mono fun _ hs => hs 1)

/-- The signed degrees of a conjugated monomial are the translated signed degrees. -/
theorem exteriorSignSum_galoisExteriorIndex (s : D.ExteriorIndex n)
    (g h : Gal(D.commonCoefficientField/ℚ)) :
    D.exteriorSignSum n (D.galoisExteriorIndex n g s) h = D.exteriorSignSum n s (h * g) := by
  change (∑ j ∈ s.val.map (D.galoisIndexEquiv g).toEmbedding,
    signValue (D.galoisSign j h)) = ∑ j ∈ s.val, signValue (D.galoisSign j (h * g))
  simp only [Finset.sum_map, CMDecomposition.galoisSign, D.galoisIndex_mul]
  rfl

/-- A rational vector of an exterior power is balanced exactly when it is supported on the
monomials balanced at every Galois conjugate. -/
theorem rational_mem_balanced_iff (u : ⋀[ℚ]^n U) :
    (1 : ℂ) ⊗ₜ[ℚ] u ∈ D.balancedExteriorSubspace n ↔
      (1 : ℂ) ⊗ₜ[ℚ] u ∈ D.orbitBalancedExteriorSubspace n :=
  ⟨D.rational_balanced_mem_orbitBalanced n u,
    fun h => D.orbitBalancedExteriorSubspace_le_balanced n h⟩

/-- **Pohlmann's criterion**, for one rational vector: it is of type `(p, p)` if and only if it is
supported on the embedding monomials balanced at every Galois conjugate. -/
theorem rational_mem_exteriorPureSubspace_iff (p : ℕ) (u : ⋀[ℚ]^(p + p) U) :
    (1 : ℂ) ⊗ₜ[ℚ] u ∈ H.exteriorPureSubspace p p ↔
      (1 : ℂ) ⊗ₜ[ℚ] u ∈ D.orbitBalancedExteriorSubspace (p + p) := by
  rw [D.exteriorPureSubspace_self_eq_balanced]
  exact D.rational_mem_balanced_iff (p + p) u

attribute [local instance] embeddingIndexOrder

private theorem coefficientInclusion_mem_of_mem_span (K : IntermediateField ℚ ℂ)
    {W : Type*} [AddCommGroup W] [Module ℚ W] {T : Set (K ⊗[ℚ] W)}
    {P : Submodule ℂ (Complexification W)} {x : K ⊗[ℚ] W} (hx : x ∈ Submodule.span K T)
    (hT : ∀ y ∈ T, coefficientInclusion K W y ∈ P) : coefficientInclusion K W x ∈ P := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT y hy
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using P.add_mem hx hy
  | smul a y _ hy =>
    rw [coefficientInclusion_smul]
    exact P.smul_mem (a : ℂ) hy

open Classical in
/-- Each orbitwise balanced monomial is a complex combination of balanced rational vectors. -/
theorem complexExteriorEmbeddingBasis_mem_span_rational (s : D.ExteriorIndex n)
    (hs : ∀ g, D.exteriorSignSum n s g = 0) :
    D.complexExteriorEmbeddingBasis n s ∈ Submodule.span ℂ
      {x | ∃ u : ⋀[ℚ]^n U, x = (1 : ℂ) ⊗ₜ[ℚ] u ∧ x ∈ D.balancedExteriorSubspace n} := by
  let K := D.commonCoefficientField
  let P := Submodule.span K ((D.exteriorEmbeddingBasis n) ''
    {t | D.exteriorSignSum n t 1 = 0})
  have hdescent := mem_span_baseField_of_conjugates ℚ K (⋀[ℚ]^n U) P
    (x := D.exteriorEmbeddingBasis n s) (fun g => by
      rw [D.scalarConjugate_exteriorEmbeddingBasis]
      exact P.smul_mem _
        (Submodule.subset_span ⟨_, (D.exteriorSignSum_galoisIndex n s g).trans (hs g), rfl⟩))
  rw [← D.coefficientInclusion_exteriorEmbeddingBasis]
  exact coefficientInclusion_mem_of_mem_span K hdescent (by
    rintro _ ⟨u, rfl, hu⟩
    refine Submodule.subset_span ⟨u, rfl, ?_⟩
    have h := coefficientInclusion_mem_of_mem_span K hu (P := D.balancedExteriorSubspace n) (by
      rintro _ ⟨t, ht, rfl⟩
      rw [D.coefficientInclusion_exteriorEmbeddingBasis]
      exact Submodule.subset_span ⟨t, ht, rfl⟩)
    simpa only [coefficientInclusion_tmul, IntermediateField.coe_one] using h)

/-- **Pohlmann's criterion**: the complex span of the rational vectors of type `(p, p)` is the
span of the embedding monomials balanced at every Galois conjugate. -/
theorem span_rational_exteriorPureSubspace (p : ℕ) :
    Submodule.span ℂ {x | ∃ u : ⋀[ℚ]^(p + p) U,
        x = (1 : ℂ) ⊗ₜ[ℚ] u ∧ x ∈ H.exteriorPureSubspace p p} =
      D.orbitBalancedExteriorSubspace (p + p) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, rfl, hu⟩
    exact D.rational_exterior_hodge_mem_orbitBalanced p u hu
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [D.exteriorPureSubspace_self_eq_balanced]
    exact D.complexExteriorEmbeddingBasis_mem_span_rational (p + p) s hs

end CMDecomposition

end

end LeanPool.CMHodgeStructures
