/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalOperator
public import LeanPool.AtiyahSinger.Analysis.NativePresentationChartCutoff
public import LeanPool.AtiyahSinger.Geometry.AtlasSectionMaps

/-!
# Exact global vertical decomposition with the original local remainders

Public module ID: M0211.

A native base partition and its specified principal charts combine actual
local smooth operators. Their support and normalized return formulas identify
the literal difference from the full original equivariant sphere operator.
The residuals are actual smooth maps supported over the original base weights,
and their sum restores the whole vertical operator exactly.

If the supplied sphere pieces form PDO representations, their literal sphere
differences are the original smoothing remainders. This theorem proves the
exact gluing and value identities; boundedness of these residuals is separate.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z


local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


variable
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)] [∀ y, Module ℂ (F' y)]
  [TopologicalSpace (TotalSpace Unit F')] [IsFiniteRank F']
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')

local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)


private theorem tensorSectionOperator_smul_map_sub_sum
    {U M V ι : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V]
    {E F : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [Fintype ι]
    (sourceSections : Submodule ℂ (∀ x, E x))
    (targetSections : Submodule ℂ (∀ x, F x))
    (Q : sourceSections →ₗ[ℂ] targetSections) (L : ι → sourceSections →ₗ[ℂ] targetSections)
    (w : dualTensorSections U sourceSections)
    (evaluate : dualTensorSections U targetSections →ₗ[ℂ] V) (c : ℂ) :
    c • evaluate (tensorSectionOperator U sourceSections targetSections Q w) -
        ∑ j, c • evaluate (tensorSectionOperator U sourceSections targetSections (L j) w) =
      c • evaluate (tensorSectionOperator U sourceSections targetSections (Q - ∑ j, L j) w) := by
  have hsum : (∑ j, L j).lTensor U = ∑ j, (L j).lTensor U :=
    map_sum (LinearMap.lTensorHom U) L Finset.univ
  have hsplit : tensorSectionOperator U sourceSections targetSections (Q - ∑ j, L j) w =
      tensorSectionOperator U sourceSections targetSections Q w -
        ∑ j, tensorSectionOperator U sourceSections targetSections (L j) w := by
    simp only [tensorSectionOperator, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.lTensor_sub, hsum, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum]
  refine Eq.trans ?_ (congrArg (fun x ↦ c • evaluate x) hsplit).symm
  simp only [map_sub, map_sum, smul_sub, Finset.smul_sum]

/-- Local vertical pieces and their literal supported residuals recover the full original map. -/
theorem exists_associatedSphereTensorVertical_remainders
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (Q : AtlasPseudodifferentialOperator A A' 1)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (N : Fin J.size → ℕ) (L : ∀ k : Fin J.size,
      Fin (N k) → AtlasPseudodifferentialPiece A A' 1) :
    letI := modelTopology V₀ E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI (x : B) : FiniteDimensional ℂ (E x) :=
      VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ
    ∀ Tj : ∀ k : Fin J.size, Fin (N k) → AT.smoothSections →ₗ[ℂ] AT'.smoothSections,
      (∀ k j (w : AT.smoothSections) z,
        πS z ∉ tsupport (J.cutoff k) → (Tj k j w).val z = 0) →
      (∀ k j (w : AT.smoothSections) x, x ∈ (J.chart k).source →
        x ∈ (S.trivialization (b k)).baseSet → x ∈ (J.frame k).baseSet →
        ∀ y : OrthogonalSphere r,
          let q := (S.trivialization (b k)).toOpenPartialHomeomorph.symm (x, 1)
          (Tj k j w).val (associatedBundleMk G P (OrthogonalSphere r) q y) =
            (J.cutoff k x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
              ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections
                (L k j).toLinearMap (associatedSphereTensorFiberRestriction (a := a)
                  S E A σ hσ q w)).val y)) →
      ∃ W : Fin J.size → AT.smoothSections →ₗ[ℂ] AT'.smoothSections,
        V = (∑ k, ∑ j, Tj k j) + ∑ k, W k ∧
        (∀ k (w : AT.smoothSections) z,
          πS z ∉ tsupport (J.cutoff k) → (W k w).val z = 0) ∧
        ∀ k (w : AT.smoothSections) x, x ∈ (J.chart k).source →
          x ∈ (S.trivialization (b k)).baseSet → x ∈ (J.frame k).baseSet →
          ∀ y : OrthogonalSphere r,
            let q := (S.trivialization (b k)).toOpenPartialHomeomorph.symm (x, 1)
            (W k w).val (associatedBundleMk G P (OrthogonalSphere r) q y) =
              (J.cutoff k x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
                ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections
                  (Q.toLinearMap - ∑ j, (L k j).toLinearMap)
                  (associatedSphereTensorFiberRestriction (a := a)
                    S E A σ hσ q w)).val y) := by
  classical
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let dm := linearModelDiffeomorph ef.symm Z
  let := linearModelChartedSpace ef.symm Z
  let := isManifold_linearModelChartedSpace ef.symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
  let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ
  dsimp only
  intro Tj hTzero hTreturn
  have hπ : ContMDiff (𝓡 (n + r)) (𝓡 n) ∞ πS :=
    (smoothAssociatedSphereProjection S).contMDiff.comp dm.symm.contMDiff
  let M (k : Fin J.size) : AT'.smoothSections →ₗ[ℂ] AT'.smoothSections :=
    atlasSectionMul AT' (fun z ↦ (J.cutoff k (πS z) : ℂ))
      (Complex.ofRealCLM.contMDiff.comp ((J.smooth_cutoff k).comp hπ))
  let W (k : Fin J.size) : AT.smoothSections →ₗ[ℂ] AT'.smoothSections :=
    (M k).comp V - ∑ j, Tj k j
  have hW (k : Fin J.size) (w : AT.smoothSections) (z : Z) :
      (W k w).val z = (J.cutoff k (πS z) : ℂ) • (V w).val z - ∑ j, (Tj k j w).val z := by
    simp only [W, M, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      Submodule.coe_sub, Submodule.coe_sum, Finset.sum_apply, Pi.sub_apply, atlasSectionMul]
    rfl
  refine ⟨W, ?_, ?_, ?_⟩
  · -- The very same native partition restores the full vertical action at every point.
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    funext z
    have hsum (v : T' z) : (∑ k : Fin J.size, (J.cutoff k (πS z) : ℂ) • v) = v := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, J.sum_cutoff, Complex.ofReal_one]
      exact one_smul ℂ v
    change (V w).val z = _
    simp only [LinearMap.add_apply, LinearMap.sum_apply, Submodule.coe_add,
      Submodule.coe_sum, Finset.sum_apply, Pi.add_apply, hW, Finset.sum_sub_distrib, hsum]
    abel
  · intro k w z hz
    have hreal : J.cutoff k (πS z) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := J.cutoff k) hz
    have hcutoff : (J.cutoff k (πS z) : ℂ) = 0 :=
      (congrArg Complex.ofReal hreal).trans Complex.ofReal_zero
    have hzero : (∑ j, (Tj k j w).val z) = 0 :=
      Finset.sum_eq_zero (fun j _ ↦ hTzero k j w z hz)
    let output : T' z := (V w).val z
    let total : T' z := ∑ j, (Tj k j w).val z
    have hzscale : (J.cutoff k (πS z) : ℂ) • output = 0 :=
      (congrArg (fun c : ℂ ↦ c • output) hcutoff).trans (zero_smul ℂ output)
    have hdifference : (J.cutoff k (πS z) : ℂ) • output - total = 0 :=
      sub_eq_zero.mpr (hzscale.trans hzero.symm)
    exact (hW k w z).trans hdifference
  · intro k w x hx hxb hxe y
    let q := (S.trivialization (b k)).toOpenPartialHomeomorph.symm (x, 1)
    let z := associatedBundleMk G P (OrthogonalSphere r) q y
    have hprojection : πS z = x :=
      (S.trivialization (b k)).proj_symm_apply' hxb
    have hwhole : (V w).val z = associatedSphereTensorFiberEquiv S E σ' q y
        ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections
          Q.toLinearMap (associatedSphereTensorFiberRestriction (a := a)
            S E A σ hσ q w)).val y) :=
      associatedSphereTensorVerticalOperator_apply (a := a) S E A σ hσ A' σ' hσ' Q hQ w q y
    -- Tensor extension is linear in the same whole sphere operator, before evaluation.
    let u := associatedSphereTensorFiberRestriction (a := a) S E A σ hσ q w
    let U := E (projection q)
    let evaluate : dualTensorSections U A'.smoothSections →ₗ[ℂ] T' z :=
      (associatedSphereTensorFiberEquiv S E σ' q y).toLinearMap.comp
        ((LinearMap.proj y).comp (dualTensorSections U A'.smoothSections).subtype)
    let c : ℂ := J.cutoff k x
    let whole := tensorSectionOperator U A.smoothSections A'.smoothSections Q.toLinearMap u
    let piece j := tensorSectionOperator U A.smoothSections A'.smoothSections (L k j).toLinearMap u
    have hweight : (J.cutoff k (πS z) : ℂ) = c :=
      congrArg (fun x ↦ (J.cutoff k x : ℂ)) hprojection
    have hwhole' : (V w).val z = evaluate whole := hwhole
    have hpieces : (∑ j, (Tj k j w).val z) = ∑ j, c • evaluate (piece j) :=
      Finset.sum_congr rfl (fun j _ ↦ hTreturn k j w x hx hxb hxe y)
    have hvalue : (W k w).val z = c • evaluate whole - ∑ j, c • evaluate (piece j) :=
      (hW k w z).trans (congrArg₂ (· - ·)
        (congrArg₂ (fun c (v : T' z) ↦ c • v) hweight hwhole') hpieces)
    exact hvalue.trans (tensorSectionOperator_smul_map_sub_sum A.smoothSections A'.smoothSections
      Q.toLinearMap (fun j ↦ (L k j).toLinearMap) u evaluate c)

end AtiyahSinger
