/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.CyclicNiltestApproximation
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.RealifiedBCHProductEquiv
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.RefilteredPolynomialProjection

/-! # Graded refiltration maps and injectivity of marked diagrams -/

@[expose] public section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (f : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

theorem symbolPointwiseSubalgebra_mono {U V : LieSubalgebra ℚ F.AssociatedGraded} (hUV : U ≤ V) :
    F.symbolPointwiseSubalgebra e ω hF w U ≤ F.symbolPointwiseSubalgebra e ω hF w V := by
  intro x hx
  exact fun α => hUV ((F.mem_symbolPointwiseSubalgebra_iff e ω hF w U x).mp hx α)

theorem symbolPointwiseSubalgebra_map_le (U : LieSubalgebra ℚ F.AssociatedGraded) :
    (F.symbolPointwiseSubalgebra e ω hF w U).map (F.filteredPolynomialSymbolMap G φ hφ w) ≤
      G.symbolPointwiseSubalgebra f ν hG w (U.map (F.associatedGradedMap G φ hφ)) := by
  rintro _ ⟨x, hx, rfl⟩
  apply (G.mem_symbolPointwiseSubalgebra_iff f ν hG w _ _).mpr
  intro α
  simp only [LieHom.coe_toLinearMap]
  have hm : F.associatedGradedMap G φ hφ (coefficients (F.gradedSymbolPolynomial e ω hF w x) α) ∈
      U.map (F.associatedGradedMap G φ hφ) :=
    ⟨_, (F.mem_symbolPointwiseSubalgebra_iff e ω hF w U x).mp hx α, rfl⟩
  rw [F.gradedSymbolPolynomial_filteredMap_coefficient G e ω hF f ν hG φ hφ w x α]
  exact hm

theorem symbolPointwiseSubalgebra_comap (U : LieSubalgebra ℚ G.AssociatedGraded) :
    (G.symbolPointwiseSubalgebra f ν hG w U).comap (F.filteredPolynomialSymbolMap G φ hφ w) =
      F.symbolPointwiseSubalgebra e ω hF w (U.comap (F.associatedGradedMap G φ hφ)) := by
  ext x
  rw [LieSubalgebra.mem_comap, G.mem_symbolPointwiseSubalgebra_iff f ν hG w,
    F.mem_symbolPointwiseSubalgebra_iff e ω hF w]
  apply forall_congr'
  intro α
  rw [F.gradedSymbolPolynomial_filteredMap_coefficient G e ω hF f ν hG φ hφ w x α,
    LieSubalgebra.mem_comap]

theorem symbolPointwiseSubalgebra_map [Finite (SymbolBasisIndex w ν)]
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule) :
    (F.symbolPointwiseSubalgebra e ω hF w U).map (F.filteredPolynomialSymbolMap G φ hφ w) =
      G.symbolPointwiseSubalgebra f ν hG w (U.map (F.associatedGradedMap G φ hφ)) := by
  let _ := Fintype.ofFinite (SymbolBasisIndex w ν)
  classical
  apply le_antisymm (F.symbolPointwiseSubalgebra_map_le G e ω hF f ν hG φ hφ w U)
  intro x hx
  change x ∈ ((F.symbolPointwiseSubalgebra e ω hF w U).map
    (F.filteredPolynomialSymbolMap G φ hφ w)).toSubmodule
  rw [← sum_basisBlockProjection (G.polynomialSymbolBasis f ν hG w) (fun z => z.val.1) x]
  apply Submodule.sum_mem
  intro α _
  obtain ⟨v, hv, he⟩ := (G.mem_symbolPointwiseSubalgebra_iff f ν hG w _ x).mp hx α
  refine ⟨F.homogeneousSymbolLift e ω hF w α v,
    F.homogeneousSymbolLift_mem_pointwise e ω hF w U hU α v hv, ?_⟩
  change F.filteredPolynomialSymbolMap G φ hφ w (F.homogeneousSymbolLift e ω hF w α v) = _
  change F.associatedGradedMap G φ hφ v = _ at he
  rw [F.homogeneousSymbolLift_filteredMap G e ω hF f ν hG φ hφ w, he,
    G.homogeneousSymbolLift_coefficient]

theorem associatedGradedMap_image_graded (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule) :
    BasisGradedSubmodule (G.associatedGradedBasis f ν hG) ν
      (U.map (F.associatedGradedMap G φ hφ)).toSubmodule := by
  rintro j _ ⟨x, hx, rfl⟩
  exact ⟨basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x, hU j x hx,
    F.associatedGradedMap_gradeProjection G e ω hF f ν hG φ hφ j x⟩

theorem associatedGradedMap_comap_graded (U : LieSubalgebra ℚ G.AssociatedGraded)
    (hU : BasisGradedSubmodule (G.associatedGradedBasis f ν hG) ν U.toSubmodule) :
    BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω
      (U.comap (F.associatedGradedMap G φ hφ)).toSubmodule := by
  intro j x hx
  change F.associatedGradedMap G φ hφ
    (basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x) ∈ U
  rw [F.associatedGradedMap_gradeProjection G e ω hF f ν hG φ hφ]
  exact hU j _ hx

end Erdos3.NilpotentLieFiltration

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

variable {ι : Type v} {H : Type u} {L : ι → Type u}
  [LieRing H] [LieAlgebra ℚ H] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]

theorem quotient_markedDiagram_injective {s : ℕ}
    (E : NilpotentLieFiltration H (s + 1)) (ψ : ∀ i, H →ₗ⁅ℚ⁆ L i)
    (hker : ∀ x : H, x ∈ E.layer (s + 1) → (∀ i, ψ i x = 0) → x = 0) :
    Function.Injective (optionProductMap (lieQuotientMap (E.layerIdeal (s + 1))) ψ) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker (x - y)
  · have hq : lieQuotientMap (E.layerIdeal (s + 1)) x =
        lieQuotientMap (E.layerIdeal (s + 1)) y := congrFun hxy none
    apply (E.mem_layerIdeal (s + 1) (x - y)).mp
    apply (lieQuotientMap_eq_zero (E.layerIdeal (s + 1)) (x - y)).mp
    rw [map_sub, hq, sub_self]
  · intro i
    have hi : ψ i x = ψ i y := congrFun hxy (some i)
    rw [map_sub, hi, sub_self]

theorem refiltered_markedDiagram_injective
    {A : Type u} [LieRing A] [LieAlgebra ℚ A] {s d e : ℕ}
    (D : RationalFilteredNilmanifold A (s + 1) d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W)
      (s + 1) e)
    (hEF : E.filtration = D.filtration.gradedRefiltration W)
    (χ : ∀ i, A →ₗ⁅ℚ⁆ L i)
    (hker : ∀ x : A, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) →
      (∀ i, χ i x = 0) → x = 0) :
    Function.Injective (optionProductMap
      (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
      (fun i => (χ i).comp (D.filtration.gradedRefiltrationSubalgebra W).incl)) := by
  apply quotient_markedDiagram_injective
  intro x hx hχ
  apply Subtype.ext
  apply hker (x : A)
  · rw [hEF] at hx
    exact (D.filtration.mem_gradedRefiltration_layer W (s + 1) x).mp hx
  · exact hχ

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration
open Module
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

theorem real_symbolPointwiseSubalgebra_map_mem
    (U : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U)) :
    realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x ∈
      realificationLieSubalgebra
        (G.symbolPointwiseSubalgebra c ν hG w (U.map (F.associatedGradedMap G φ hφ))) := by
  have hmap : realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w) x ∈
      realificationLieSubalgebra ((F.symbolPointwiseSubalgebra b ω hF w U).map
        (F.filteredPolynomialSymbolMap G φ hφ w)) := by
    rw [realificationLieSubalgebra_map]
    exact ⟨x, hx, rfl⟩
  exact Submodule.baseChange_mono ℝ
    (F.symbolPointwiseSubalgebra_map_le G b ω hF c ν hG φ hφ w U) hmap

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (b : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (b '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

include b ν hG in
theorem gradedRefiltrationLayer_map (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) (j : ℕ) :
    (F.gradedRefiltrationLayer U j).map φ.toLinearMap =
      G.gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) j := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxF, hxU⟩ := (F.mem_gradedRefiltrationLayer U j x).mp hx
    apply (G.mem_gradedRefiltrationLayer _ j (φ x)).mpr
    refine ⟨hφ j x hxF, F.associatedGradedPieceMap j ⟨x, hxF⟩, hxU, ?_⟩
    exact F.associatedGradedMap_piece G φ hφ j ⟨x, hxF⟩
  · intro y hy
    obtain ⟨hyG, hyU⟩ := (G.mem_gradedRefiltrationLayer _ j y).mp hy
    obtain ⟨a, ha, haeq⟩ := hyU
    change F.associatedGradedMap G φ hφ a = G.associatedGradedPieceMap j ⟨y, hyG⟩ at haeq
    let a' := basisGradeProjection (F.associatedGradedBasis e ω hF) ω j a
    have ha'U : a' ∈ U := hU j a ha
    have ha'pure : basisGradeProjection (F.associatedGradedBasis e ω hF) ω j a' = a' := by
      apply (F.associatedGradedBasis e ω hF).repr.injective
      ext i
      simp only [a', basisGradeProjection_repr]
      split_ifs <;> rfl
    obtain ⟨x, hx⟩ := F.exists_associatedGradedPieceMap_of_pure e ω hF j a' ha'pure
    have hgraded : F.associatedGradedMap G φ hφ (F.associatedGradedPieceMap j x) =
        G.associatedGradedPieceMap j ⟨y, hyG⟩ := by
      rw [hx]
      change F.associatedGradedMap G φ hφ
        (basisGradeProjection (F.associatedGradedBasis e ω hF) ω j a) = _
      rw [F.associatedGradedMap_gradeProjection G e ω hF b ν hG φ hφ, haeq]
      exact G.associatedGradedPieceMap_grade_fixed b ν hG j ⟨y, hyG⟩
    have hδ : y - φ x ∈ G.layer (j + 1) := by
      apply (G.associatedGradedPieceMap_eq_zero_iff j
        ⟨y - φ x, (G.layer j).sub_mem hyG (hφ j x x.property)⟩).mp
      change G.associatedGradedPieceMap j
        (⟨y, hyG⟩ - ⟨φ x, hφ j x x.property⟩) = 0
      rw [map_sub, ← F.associatedGradedMap_piece G φ hφ j x, hgraded, sub_self]
    obtain ⟨z, hz, hzeq⟩ := hsurj (j + 1) (y - φ x) hδ
    refine ⟨(x : L) + z, (F.gradedRefiltrationLayer U j).add_mem ?_
      (F.layer_succ_le_gradedRefiltrationLayer U j hz), ?_⟩
    · exact (F.mem_gradedRefiltrationLayer U j x).mpr ⟨x.property, hx.symm ▸ ha'U⟩
    · change φ ((x : L) + z) = y
      rw [map_add, hzeq]
      abel

theorem gradedRefiltrationLayer_top_kernel_eq_zero
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (htop : ∀ a ∈ U,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω s a = a →
      F.associatedGradedMap G φ hφ a = 0 → a = 0)
    (x : L) (hx : x ∈ F.gradedRefiltrationLayer U s) (hzero : φ x = 0) : x = 0 := by
  obtain ⟨hxF, hxU⟩ := (F.mem_gradedRefiltrationLayer U s x).mp hx
  have hpiece : F.associatedGradedPieceMap s ⟨x, hxF⟩ = 0 := by
    apply htop _ hxU (F.associatedGradedPieceMap_grade_fixed e ω hF s ⟨x, hxF⟩)
    rw [F.associatedGradedMap_piece]
    have he : (⟨φ x, hφ s x hxF⟩ : G.layer s) = 0 := Subtype.ext hzero
    rw [he, map_zero]
  have hmem := (F.associatedGradedPieceMap_eq_zero_iff s ⟨x, hxF⟩).mp hpiece
  rw [F.terminal] at hmem
  exact hmem

theorem gradedRefiltrationLayer_map_mem (U : LieSubalgebra ℚ F.AssociatedGraded)
    (j : ℕ) (x : L) (hx : x ∈ F.gradedRefiltrationLayer U j) :
    φ x ∈ G.gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) j := by
  obtain ⟨hxF, hxU⟩ := (F.mem_gradedRefiltrationLayer U j x).mp hx
  apply (G.mem_gradedRefiltrationLayer _ j (φ x)).mpr
  exact ⟨hφ j x hxF, F.associatedGradedPieceMap j ⟨x, hxF⟩, hxU,
    F.associatedGradedMap_piece G φ hφ j ⟨x, hxF⟩⟩

/-- Lie map on refiltered algebras induced by a filtration-preserving morphism. -/
noncomputable def gradedRefiltrationMap (U : LieSubalgebra ℚ F.AssociatedGraded) :
    F.gradedRefiltrationSubalgebra U →ₗ⁅ℚ⁆
      G.gradedRefiltrationSubalgebra (U.map (F.associatedGradedMap G φ hφ)) where
  toLinearMap :=
    { toFun x := ⟨φ x, F.gradedRefiltrationLayer_map_mem G φ hφ U 1 x x.property⟩
      map_add' x y := Subtype.ext (map_add φ (x : L) (y : L))
      map_smul' a x := Subtype.ext (map_smul φ a (x : L)) }
  map_lie' {x y} := Subtype.ext (LieHom.map_lie φ x y)

@[simp] theorem gradedRefiltrationMap_apply (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : F.gradedRefiltrationSubalgebra U) :
    (F.gradedRefiltrationMap G φ hφ U x : M) = φ x := rfl

theorem gradedRefiltrationMap_mem_layer (U : LieSubalgebra ℚ F.AssociatedGraded)
    (j : ℕ) (x : F.gradedRefiltrationSubalgebra U)
    (hx : x ∈ (F.gradedRefiltration U).layer j) :
    F.gradedRefiltrationMap G φ hφ U x ∈
      (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layer j :=
  F.gradedRefiltrationLayer_map_mem G φ hφ U j x hx

include e ω hF b ν hG in
theorem gradedRefiltrationMap_layer_surjective (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (j : ℕ) (y : G.gradedRefiltrationSubalgebra (U.map (F.associatedGradedMap G φ hφ)))
    (hy : y ∈ (G.gradedRefiltration (U.map (F.associatedGradedMap G φ hφ))).layer j) :
    ∃ x ∈ (F.gradedRefiltration U).layer j, F.gradedRefiltrationMap G φ hφ U x = y := by
  have lift (i : ℕ) (hi : 1 ≤ i)
      (hy' : (y : M) ∈ G.gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) i) :
      ∃ x ∈ (F.gradedRefiltration U).layer i, F.gradedRefiltrationMap G φ hφ U x = y := by
    rw [← F.gradedRefiltrationLayer_map G e ω hF b ν hG φ hφ U hU hsurj] at hy'
    obtain ⟨x, hx, hxy⟩ := hy'
    let x' : F.gradedRefiltrationSubalgebra U :=
      ⟨x, F.gradedRefiltrationLayer_antitone U hi hx⟩
    exact ⟨x', hx, Subtype.ext hxy⟩
  by_cases hj : 1 ≤ j
  · exact lift j hj hy
  · have hj0 : j = 0 := by omega
    subst j
    obtain ⟨x, hx, hxy⟩ := lift 1 le_rfl y.property
    exact ⟨x, (F.gradedRefiltration U).antitone (by omega : 0 ≤ 1) hx, hxy⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

universe u

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)

theorem allocatedMarkedDiagram_injective_of_top_kernel
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (hker : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) →
      φ x = 0 → x = 0) :
    Function.Injective (optionProductMap
      (lieQuotientMap (Dref.filtration.layerIdeal (s + 1)))
      (fun _ : Unit => D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)) := by
  apply quotient_markedDiagram_injective
  intro x hx hzero
  apply Subtype.ext
  apply hker (x : L)
  · rw [hDref] at hx
    exact (D.filtration.mem_gradedRefiltration_layer W (s + 1) x).mp hx
  · exact congrArg Subtype.val (hzero ())

theorem allocatedMarkedDiagram_injective_of_graded_top
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    {ι : Type*} (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (htop : ∀ a ∈ W,
      basisGradeProjection (D.filtration.associatedGradedBasis b ω hD) ω (s + 1) a = a →
      D.filtration.associatedGradedMap Fmark.filtration φ hφ a = 0 → a = 0) :
    Function.Injective (optionProductMap
      (lieQuotientMap (Dref.filtration.layerIdeal (s + 1)))
      (fun _ : Unit => D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)) :=
  D.allocatedMarkedDiagram_injective_of_top_kernel Fmark φ hφ W Dref hDref
    (D.filtration.gradedRefiltrationLayer_top_kernel_eq_zero
      Fmark.filtration b ω hD φ hφ W htop)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
