/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.ClopenDiagonalOperator
public import LeanPool.AtiyahSinger.Analysis.ClopenPseudodifferential
public import LeanPool.AtiyahSinger.Analysis.IndexFiniteSum
public import LeanPool.AtiyahSinger.Analysis.SymbolIndexInvariance
public import LeanPool.AtiyahSinger.Geometry.ClopenSmoothSections

/-!
# Additivity of the smooth index over a finite clopen decomposition

Public module ID: M0330.

The actual diagonal restrictions of a supplied elliptic PDO have its original
restricted homogeneous symbols. Their smooth indices sum to the original
index: clopen diagonalization preserves the principal symbol, and actual
restriction identifies the new section map with the finite product of those
same blocks. This is the finite-component step of SG III.13, p.247.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory TopologicalSpace
open scoped Manifold ContDiff


variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
  (E F : SmoothFiniteComplexBundle (n := n) M)

attribute [local instance] isSmoothPositiveMeasure_comap_opens

/-- The order-zero operator between the original restricted bundle models. -/
abbrev clopenBlockOperator (U : Opens M) [CompactSpace U] :=
  let EU := E.restrictOpen U
  let FU := F.restrictOpen U
  @PseudodifferentialOperator n EU.rank FU.rank U _ _ EU.Fiber FU.Fiber
    EU.normedAddCommGroup EU.normedSpace EU.totalTopology EU.fiberBundle EU.vectorBundle
    FU.normedAddCommGroup FU.normedSpace FU.totalTopology FU.fiberBundle FU.vectorBundle
    _ _ FU.isSmooth _ _ _ _ (μ.comap (Subtype.val : U → M)) _ 0

/-- The actual clopen diagonal blocks have the restricted symbol and sum to the original index. -/
theorem PseudodifferentialOperator.exists_clopen_index_decomposition {ι : Type*} [Fintype ι]
    (P : PseudodifferentialOperator (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber μ 0)
    (R : QuantizationPresentation (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber)
    (a : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber 0)
    (hp : P.principalSymbol = globalPrincipalSymbolClass E.Fiber F.Fiber 0
      (R.regularizedSymbol 0 a.val a.property.1 a.property.2)) (hi : P.IsElliptic)
    (U : ι → Opens M) (hclosed : ∀ i, IsClosed (U i : Set M)) [∀ i, CompactSpace (U i)]
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (U i : Set M) (U j : Set M)))
    (hcover : (⋃ i, (U i : Set M)) = Set.univ) :
    letI (i : ι) : IsSmoothComplexBundle (M := U i) (n := n) (r := E.rank)
        (E.restrictOpen (U i)).Fiber := (E.restrictOpen (U i)).isSmooth
    letI (i : ι) : IsSmoothComplexBundle (M := U i) (n := n) (r := F.rank)
        (F.restrictOpen (U i)).Fiber := (F.restrictOpen (U i)).isSmooth
    ∃ PU : ∀ i, clopenBlockOperator μ E F (U i),
      ∃ RU : ∀ i, QuantizationPresentation (M := U i) (n := n) (r := E.rank) (q := F.rank)
          (E.restrictOpen (U i)).Fiber (F.restrictOpen (U i)).Fiber,
        ∃ aU : ∀ i, homogeneousGlobalSymbolSpace (M := U i) (n := n)
            (r := E.rank) (q := F.rank) (E.restrictOpen (U i)).Fiber
              (F.restrictOpen (U i)).Fiber 0,
          (∀ i,
            letI := (E.restrictOpen (U i)).isSmooth
            letI := (F.restrictOpen (U i)).isSmooth
            (PU i).principalSymbol = globalPrincipalSymbolClass
            (E.restrictOpen (U i)).Fiber (F.restrictOpen (U i)).Fiber 0
              ((RU i).regularizedSymbol 0 (aU i).val (aU i).property.1 (aU i).property.2)) ∧
          (∀ i, (PU i).IsElliptic (hE := (E.restrictOpen (U i)).isSmooth)
            (hF := (F.restrictOpen (U i)).isSmooth)) ∧
          (∀ i x ξ, (aU i).val x ξ = a.val x.val ξ) ∧
          P.toLinearMap.index =
            ∑ i, ((PU i).toLinearMap (smoothF := (F.restrictOpen (U i)).isSmooth)).index := by
  classical
  let (i : ι) : IsSmoothComplexBundle (M := U i) (n := n) (r := E.rank)
      (E.restrictOpen (U i)).Fiber := (E.restrictOpen (U i)).isSmooth
  let (i : ι) : IsSmoothComplexBundle (M := U i) (n := n) (r := F.rank)
      (F.restrictOpen (U i)).Fiber := (F.restrictOpen (U i)).isSmooth
  -- The same restriction witnesses supply both the principal symbols and the section actions.
  choose PU RU aU hpU hiU haU haction using fun i ↦
    PseudodifferentialOperator.exists_clopen_restriction μ E F P R a hp hi (U i) (hclosed i)
  refine ⟨PU, RU, aU, hpU, hiU, haU, ?_⟩
  obtain ⟨Q, hQ, hdiag⟩ := P.exists_clopen_diagonal μ E F R a hp U hclosed hdisjoint hcover
  have hpQ := hQ.trans hp
  have hiQ : Q.IsElliptic := (Q.isElliptic_iff_of_principalSymbol_eq_operator P hQ).mpr hi
  have hindex : P.toLinearMap.index = Q.toLinearMap.index :=
    P.index_eq_of_symbolKClass_eq R a hp hi Q R a hpQ hiQ rfl
  -- Actual restrictions identify the diagonalized map with the product of these same blocks.
  obtain ⟨S, hS, _⟩ := exists_smoothSectionClopenEquiv
    (n := n) (r := E.rank) E.Fiber U hclosed hdisjoint hcover
  obtain ⟨T, hT, _⟩ := exists_smoothSectionClopenEquiv
    (n := n) (r := F.rank) F.Fiber U hclosed hdisjoint hcover
  let block (i : ι) := (PU i).toLinearMap (smoothF := (F.restrictOpen (U i)).isSmooth)
  let L := LinearMap.piMap block
  have hinter (u : smoothSections (n := n) (r := E.rank) E.Fiber) :
      L (S u) = T (Q.toLinearMap u) := by
    funext i
    apply Subtype.ext
    funext x
    change (block i (S u i)).val x = (T (Q.toLinearMap u) i).val x
    rw [hT, hdiag, haction]
    have hsection : S u i = smoothSectionRestriction E.Fiber (U i) u := by
      apply Subtype.ext
      funext y
      exact hS u i y
    rw [hsection]
  -- Intertwining identifies the kernel and the genuine algebraic quotient cokernel.
  let kerEquiv : Q.toLinearMap.ker ≃ₗ[ℂ] L.ker := {
    toFun u := ⟨S u.val, LinearMap.mem_ker.mpr ((hinter u.val).trans
      ((congrArg T (LinearMap.mem_ker.mp u.property)).trans (map_zero T)))⟩
    invFun u := ⟨S.symm u.val, by
      apply LinearMap.mem_ker.mpr
      apply T.injective
      exact (hinter (S.symm u.val)).symm.trans
        ((congrArg L (S.apply_symm_apply u.val)).trans
          ((LinearMap.mem_ker.mp u.property).trans (map_zero T).symm))⟩
    left_inv u := Subtype.ext (S.symm_apply_apply u.val)
    right_inv u := Subtype.ext (S.apply_symm_apply u.val)
    map_add' u v := Subtype.ext (S.map_add u.val v.val)
    map_smul' t u := Subtype.ext (S.map_smul t u.val) }
  have hrange : Q.toLinearMap.range.map T.toLinearMap = L.range := by
    ext v
    constructor
    · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
      exact ⟨S u, hinter u⟩
    · rintro ⟨u, rfl⟩
      exact ⟨Q.toLinearMap (S.symm u), ⟨S.symm u, rfl⟩,
        (hinter (S.symm u)).symm.trans (congrArg L (S.apply_symm_apply u))⟩
  let cokerEquiv := Submodule.Quotient.equiv Q.toLinearMap.range L.range T hrange
  have hindexQ : Q.toLinearMap.index = L.index := by
    rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
      kerEquiv.finrank_eq, cokerEquiv.finrank_eq]
  -- Elliptic regularity supplies finite defects for every original diagonal block.
  have hfinite (i : ι) : FiniteDimensional ℂ (block i).ker ∧
      FiniteDimensional ℂ
        (smoothSections (n := n) (r := F.rank) (F.restrictOpen (U i)).Fiber ⧸
          (block i).range) := by
    let : IsSmoothComplexBundle (M := U i) (n := n) (r := E.rank)
        (E.restrictOpen (U i)).Fiber := (E.restrictOpen (U i)).isSmooth
    let : IsSmoothComplexBundle (M := U i) (n := n) (r := F.rank)
        (F.restrictOpen (U i)).Fiber := (F.restrictOpen (U i)).isSmooth
    obtain ⟨A⟩ := nonempty_smoothBundlePresentation
      (n := n) (r := E.rank) (E.restrictOpen (U i)).Fiber
    obtain ⟨B⟩ := nonempty_smoothBundlePresentation
      (n := n) (r := F.rank) (F.restrictOpen (U i)).Fiber
    exact ⟨(PU i).finiteDimensional_ker_of_isElliptic
        (hE := (E.restrictOpen (U i)).isSmooth) (hF := (F.restrictOpen (U i)).isSmooth)
        A B (hiU i),
      (PU i).finiteDimensional_coker_of_isElliptic
        (hE := (E.restrictOpen (U i)).isSmooth) (hF := (F.restrictOpen (U i)).isSmooth)
        A B (hiU i)⟩
  let : ∀ i, FiniteDimensional ℂ (block i).ker := fun i ↦ (hfinite i).1
  let : ∀ i, FiniteDimensional ℂ
      (smoothSections (n := n) (r := F.rank) (F.restrictOpen (U i)).Fiber ⧸
        (block i).range) := fun i ↦ (hfinite i).2
  exact hindex.trans (hindexQ.trans (index_piMap block))

end AtiyahSinger
