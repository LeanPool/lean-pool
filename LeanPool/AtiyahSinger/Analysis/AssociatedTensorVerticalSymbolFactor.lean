/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartCutoff
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffRecovery
public import LeanPool.AtiyahSinger.Analysis.AtlasPseudodifferentialOperator
public import LeanPool.AtiyahSinger.Analysis.RightTensorCoefficient

/-!
# The actual vertical cutoff symbol as a finite tensor factor

Public module ID: M0215.

The original finite family of sphere pieces determines one associated-fiber
factor at every actual cotangent vector. The common base frame cancels from
identity amplification, while the supplied spatial plateaus disappear on
the original supports. Both coordinate swaps and every frequency cutoff are
retained. With common charts, scalar partition and original sphere pieces,
this factor is independent of the base coefficient bundle.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] tensorTopology associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere


private theorem rightProductCutoffSymbol_zeroExtended_univ_of_coordinates
    {n m a k l : ℕ} (α : SymbolFunction m k l) (χ : EuclideanSpace ℝ (Fin m) → ℝ)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin (n + m)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hx : EuclideanSpace.finAddEquivProd x = y) :
    let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
    rightProductCutoffSymbol
      (fun y η ↦ tensorIdentitySymbolMap k l a (zeroExtendedSymbol Set.univ χ α y η)) γ ε x ξ =
      identityTensorSymbolMap a k l
        ((productFrequencyCutoff ε ‖(split ξ).2‖ ‖(split ξ).1‖ : ℂ) •
          ((γ y.1 : ℂ) • ((χ y.2 : ℂ) • α y.2 (split ξ).2))) := by
  intro split
  have hpos : x = split.symm y := (split.symm_apply_apply x).symm.trans (congrArg split.symm hx)
  have hfreq : ξ = split.symm ((split ξ).1, (split ξ).2) := (split.symm_apply_apply ξ).symm
  calc
    _ = rightProductCutoffSymbol
        (fun y η ↦ tensorIdentitySymbolMap k l a (zeroExtendedSymbol Set.univ χ α y η)) γ ε
          (split.symm y) (split.symm ((split ξ).1, (split ξ).2)) :=
      congrArg₂ (rightProductCutoffSymbol
        (fun y η ↦ tensorIdentitySymbolMap k l a (zeroExtendedSymbol Set.univ χ α y η)) γ ε)
        hpos hfreq
    _ = _ := by
      rw [rightProductCutoffSymbol_eq]
      simp only [zeroExtendedSymbol_apply_of_mem Set.univ χ α _ _ (Set.mem_univ _), map_smul]

private theorem tensor_conj_right
    {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {r s t : ℕ}
    (eK : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r))
    (eA : U ≃ₗ[ℂ] EuclideanSpace ℂ (Fin s))
    (eB : W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin t))
    (eAT : V ⊗[ℂ] U ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (r * s)))
    (eBT : V ⊗[ℂ] W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (r * t)))
    (a : EuclideanSpace ℂ (Fin s) →L[ℂ] EuclideanSpace ℂ (Fin t))
    (hA : ∀ v w i j, eAT (v ⊗ₜ[ℂ] w) (finProdFinEquiv (i, j)) = eK v i * eA w j)
    (hB : ∀ v w i j, eBT (v ⊗ₜ[ℂ] w) (finProdFinEquiv (i, j)) = eK v i * eB w j) :
    eBT.symm.toLinearMap.comp ((identityTensorSymbolMap r s t a).toLinearMap.comp eAT.toLinearMap) =
      TensorProduct.map (LinearMap.id : Module.End ℂ V)
        (eB.symm.toLinearMap.comp (a.toLinearMap.comp eA.toLinearMap)) := by
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply]
  apply eBT.injective
  rw [eBT.apply_symm_apply]
  apply PiLp.ext
  intro j
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [identityTensorSymbolMap_apply a (eK v) (eA w) _ (hA v w), hB, eB.apply_symm_apply]

private theorem tensorMap_smul_right_conjugate
    {U V W A B : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (i : U →ₗ[ℂ] A) (o : B →ₗ[ℂ] W) (t : A →L[ℂ] B) (a b c d e : ℂ)
    (h : a * (b * (c * d)) = e) :
    a • TensorProduct.map (LinearMap.id : Module.End ℂ V)
      (o.comp ((b • (c • (d • t))).toLinearMap.comp i)) =
      TensorProduct.map (LinearMap.id : Module.End ℂ V) (e • (o.comp (t.toLinearMap.comp i))) := by
  apply TensorProduct.ext'
  intro v w
  simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe, smul_apply, map_smul, TensorProduct.tmul_smul, smul_smul]
  simp only [h]

private theorem tensorMap_smul_right_of_frames
    {U V W A B : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (i : U →ₗ[ℂ] A) (o : B →ₗ[ℂ] W) (t : A →L[ℂ] B)
    (raw : V ⊗[ℂ] U →ₗ[ℂ] V ⊗[ℂ] W)
    (weight resolved frequency plateau output result : ℂ)
    (hweight : weight = resolved)
    (hraw : raw = TensorProduct.map LinearMap.id
      (o.comp ((frequency • (plateau • (output • t))).toLinearMap.comp i)))
    (hscalar : resolved * (frequency * (plateau * output)) = result) :
    weight • raw = TensorProduct.map LinearMap.id (result • (o.comp (t.toLinearMap.comp i))) := by
  rw [hweight, hraw]
  exact tensorMap_smul_right_conjugate i o t resolved frequency plateau output result hscalar

private theorem vertical_cutoff_weights
    (base input output basePlateau spherePlateau frequency : ℝ)
    (hbase : base ≠ 0 → basePlateau = 1) (hsphere : output ≠ 0 → spherePlateau = 1) :
    (basePlateau * spherePlateau * (base * input)) * (frequency * basePlateau * output) =
      base * input * output * frequency := by
  by_cases hb : base = 0
  · simp only [hb, zero_mul, mul_zero]
  by_cases ho : output = 0
  · simp only [ho, zero_mul, mul_zero]
  rw [hbase hb, hsphere ho]
  ring

private theorem sum_tensorMap_right {I U V W : Type*} [Fintype I]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (g : I → (V ⊗[ℂ] U) →ₗ[ℂ] (V ⊗[ℂ] W)) (f : I → U →ₗ[ℂ] W)
    (h : ∀ i, g i = TensorProduct.map (LinearMap.id : Module.End ℂ V) (f i)) :
    (∑ i, g i) = TensorProduct.map (LinearMap.id : Module.End ℂ V) (∑ i, f i) := by
  rw [Finset.sum_congr rfl (fun i _ ↦ h i)]
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.tmul_sum]

private theorem tensor_atlas_conj_right
    {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {U V W : M → Type*}
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℂ (U x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace Unit U)] [TopologicalSpace (TotalSpace Unit V)]
    [TopologicalSpace (TotalSpace Unit W)]
    (K : SmoothComplexBundleAtlas (n := d) V)
    (A : SmoothComplexBundleAtlas (n := d) U)
    (B' : SmoothComplexBundleAtlas (n := d) W)
    (k : K.Index) (i : A.Index) (j : B'.Index) (x : M)
    (hxK : x ∈ (K.chart k).baseSet) (hxA : x ∈ (A.chart i).baseSet)
    (hxB : x ∈ (B'.chart j).baseSet)
    (a : EuclideanSpace ℂ (Fin (A.rank i)) →L[ℂ] EuclideanSpace ℂ (Fin (B'.rank j))) :
    let AT := tensorSmoothAtlas K A
    let BT := tensorSmoothAtlas K B'
    ∀ (hxAT : x ∈ (AT.chart (k, i)).baseSet) (hxBT : x ∈ (BT.chart (k, j)).baseSet),
    let eA := A.euclideanFrameLinearEquiv i x hxA
    let eB := B'.euclideanFrameLinearEquiv j x hxB
    let eAT : V x ⊗[ℂ] U x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (K.rank k * A.rank i)) :=
      AT.euclideanFrameLinearEquiv (k, i) x hxAT
    let eBT : V x ⊗[ℂ] W x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (K.rank k * B'.rank j)) :=
      BT.euclideanFrameLinearEquiv (k, j) x hxBT
    eBT.symm.toLinearMap.comp
      ((identityTensorSymbolMap (K.rank k) _ _ a).toLinearMap.comp eAT.toLinearMap) =
      TensorProduct.map (LinearMap.id : Module.End ℂ (V x))
        (eB.symm.toLinearMap.comp (a.toLinearMap.comp eA.toLinearMap)) := by
  classical
  let AT := tensorSmoothAtlas K A
  let BT := tensorSmoothAtlas K B'
  dsimp only
  intro hxAT hxBT
  let eK := K.euclideanFrameLinearEquiv k x hxK
  let eA := A.euclideanFrameLinearEquiv i x hxA
  let eB := B'.euclideanFrameLinearEquiv j x hxB
  let eAT : V x ⊗[ℂ] U x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (K.rank k * A.rank i)) :=
      AT.euclideanFrameLinearEquiv (k, i) x hxAT
  let eBT : V x ⊗[ℂ] W x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (K.rank k * B'.rank j)) :=
      BT.euclideanFrameLinearEquiv (k, j) x hxBT
  have hA (v : V x) (w : U x) (s : Fin (K.rank k)) (t : Fin (A.rank i)) :
      eAT (v ⊗ₜ[ℂ] w) (finProdFinEquiv (s, t)) = eK v s * eA w t :=
    tensorSmoothAtlas_euclideanFrameLinearEquiv_tmul K A k i x hxK hxA
      hxAT v w s t
  have hB (v : V x) (w : W x) (s : Fin (K.rank k)) (t : Fin (B'.rank j)) :
      eBT (v ⊗ₜ[ℂ] w) (finProdFinEquiv (s, t)) = eK v s * eB w t :=
    tensorSmoothAtlas_euclideanFrameLinearEquiv_tmul K B' k j x hxK hxB
      hxBT v w s t
  exact @tensor_conj_right (U x) (V x) (W x) _ _ _ _ _ _
    (K.rank k) (A.rank i) (B'.rank j) eK eA eB eAT eBT a hA hB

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



open scoped Classical in
/-- Finite vertical cutoff assembly using the original bundle charts. -/
def HasAssociatedSphereTensorVerticalSymbolFactor
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X) (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (N : ℕ) (L : Fin N → AtlasPseudodifferentialPiece A A' 1)
    (γ : Fin N → X → ℝ) (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
    (hcγ : ∀ j, HasCompactSupport (γ j))
    (hsγ : ∀ j, tsupport (γ j) ⊆ c.target ∩ c.symm ⁻¹' C.frame.baseSet)
    (hbγ : ∀ j, c.symm '' tsupport (γ j) ⊆ (S.trivialization b).baseSet)
    (κ : Fin N → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hcκ : ∀ j, HasCompactSupport (κ j))
    (hsκ : ∀ j, tsupport (κ j) ⊆ (L j).chart.target ∩ (L j).chart.symm ⁻¹'
      (A'.chart (L j).output.frameIndex).baseSet)
    (ε : ℝ) : Prop :=
    let := modelTopology V₀ E
    let (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    let (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    let (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    let (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    let := associatedSphereChartedSpace S
    let := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AD := associatedSphereSmoothBundleAtlas S A σ hσ
    let AD' := associatedSphereSmoothBundleAtlas S A' σ' hσ'
    let Co (j : Fin N) : BundleChartCutoff E c :=
      { C with
        cutoff := γ j
        smooth_cutoff := hγ j
        compact_support := hcγ j
        support_subset := hsγ j }
    let Ko (j : Fin N) : AtlasChartCutoff A' (L j).chart :=
      { (L j).output with
        cutoff := κ j
        smooth_cutoff := hκ j
        compact_support := hcκ j
        support_subset := hsκ j }
    let CP (j : Fin N) := associatedSphereProductChart S b c (L j).chart
    let Din (j : Fin N) := associatedSphereTensorChartCutoff S E A σ hσ
      b c C hC (L j).chart (L j).input
    let Dout (j : Fin N) := associatedSphereTensorChartCutoff S E A' σ' hσ'
      b c (Co j) (hbγ j) (L j).chart (Ko j)
    let α (j : Fin N) := zeroExtendedSymbol Set.univ (L j).output.cutoff (L j).symbol
    let β (j : Fin N) : SymbolFunction r (A.rank (L j).input.frameIndex * a)
        (A'.rank (L j).output.frameIndex * a) :=
      fun y η ↦ tensorIdentitySymbolMap (A.rank (L j).input.frameIndex)
        (A'.rank (L j).output.frameIndex) a (α j y η)
    ∀ (g : Fin N → AtlasSymbolFunction (n := n + r) T T'),
      (∀ j z ξ, g j z ξ = (Din j).extendedCoordinateOperator (Dout j) z
          (rightProductCutoffSymbol (β j) (γ j) ε (CP j z) (covectorInChart (CP j) z ξ))) →
      ∀ (z : Z) (ξ : TangentSpace (𝓡 (n + r)) z →L[ℝ] ℝ),
        let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
        let y := (associatedSphereTrivialization S b z).2
        let cov (j : Fin N) := split (covectorInChart (CP j) z ξ)
        let factor (j : Fin N) : D z →ₗ[ℂ] D' z :=
          atlasAssociatedVerticalCutoffFactor AD AD'
            (b, (L j).input.frameIndex) (b, (L j).output.frameIndex) (CP j) z
            ((L j).symbol ((L j).chart y) (cov j).2) (C.cutoff (c (πS z)))
            ((L j).input.cutoff ((L j).chart y)) ((L j).output.cutoff ((L j).chart y))
            (productFrequencyCutoff ε ‖(cov j).2‖ ‖(cov j).1‖)
        (∑ j, g j z ξ) =
          TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z))) (∑ j, factor j)

open scoped Classical in
/-- The actual finite vertical cutoff symbol has one explicit coefficient-independent factor. -/
theorem associatedSphereTensorVerticalSymbol_eq_finiteTensorFactor
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X) (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (N : ℕ) (L : Fin N → AtlasPseudodifferentialPiece A A' 1)
    (γ : Fin N → X → ℝ) (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
    (hcγ : ∀ j, HasCompactSupport (γ j))
    (hsγ : ∀ j, tsupport (γ j) ⊆ c.target ∩ c.symm ⁻¹' C.frame.baseSet)
    (hbγ : ∀ j, c.symm '' tsupport (γ j) ⊆ (S.trivialization b).baseSet)
    (hγone : ∀ j x, x ∈ tsupport C.cutoff → γ j x = 1)
    (κ : Fin N → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hcκ : ∀ j, HasCompactSupport (κ j))
    (hsκ : ∀ j, tsupport (κ j) ⊆ (L j).chart.target ∩ (L j).chart.symm ⁻¹'
      (A'.chart (L j).output.frameIndex).baseSet)
    (hκone : ∀ j y, y ∈ tsupport (L j).output.cutoff → κ j y = 1)
    (ε : ℝ) :
    HasAssociatedSphereTensorVerticalSymbolFactor
      S E A σ A' σ' hσ hσ' b c C hC N L γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ ε := by
  classical
  unfold HasAssociatedSphereTensorVerticalSymbolFactor
  intro _ _ _ _ _ _ _ _ _ AD AD' Co Ko CP Din Dout α β
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
  let := C.frame_mem_atlas
  intro g hg z ξ split y cov factor
  let dm := linearModelDiffeomorph split.symm Z
  have hq : ContMDiff (𝓡 (n + r)) (𝓡 n) ∞ πS :=
    (smoothAssociatedSphereProjection S).contMDiff.comp dm.symm.contMDiff
  let AE := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
  let AC := AE.pullback πS hq
  let t := associatedSphereTrivialization S b
  let frequency (j : Fin N) := productFrequencyCutoff ε ‖(cov j).2‖ ‖(cov j).1‖
  -- The actual supports remove only the auxiliary plateaus, including in zero branches.
  have hpoint (j : Fin N) : g j z ξ =
      TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z))) (factor j) := by
    let d := (L j).chart
    let ix : AC.Index := ⟨C.frame, C.frame_mem_atlas⟩
    let fi : AD.Index := (b, (L j).input.frameIndex)
    let fo : AD'.Index := (b, (L j).output.frameIndex)
    have hAC : (AC.chart ix).baseSet = πS ⁻¹' C.frame.baseSet :=
      (AE.exists_pullbackChart πS ⟨C.frame, C.frame_mem_atlas⟩).choose_spec.1
    have hTI : (AT.chart (Din j).frameIndex).baseSet =
        (AC.chart ix).baseSet ∩ (AD.chart fi).baseSet :=
      (exists_tensor_trivialization (AC.chart ix) (AD.chart fi)
        (AC.linear ix) (AD.linear fi)).choose_spec.1
    have hTO : (AT'.chart (Dout j).frameIndex).baseSet =
        (AC.chart ix).baseSet ∩ (AD'.chart fo).baseSet :=
      (exists_tensor_trivialization (AC.chart ix) (AD'.chart fo)
        (AC.linear ix) (AD'.linear fo)).choose_spec.1
    have hcoord (hz : z ∈ (CP j).source) : split (CP j z) = (c (πS z), d y) := by
      have ht : z ∈ t.source := hz.1.1
      change split (split.symm ((c.prod d) (t z))) = _
      rw [split.apply_symm_apply]
      change (c (t z).1, d (t z).2) = _
      rw [t.coe_fst ht]
    refine (hg j z ξ).trans ?_
    let inChart := (CP j).source ∩ (AT.chart (Din j).frameIndex).baseSet ∩
      (AT'.chart (Dout j).frameIndex).baseSet
    by_cases hz : z ∈ inChart
    · refine (AtlasChartCutoff.extendedCoordinateOperator_of_mem (Din j) (Dout j) z _ hz).trans ?_
      have hx : z ∈ (AC.chart ix).baseSet := (hTI ▸ hz.1.2).1
      have hi : z ∈ (AD.chart fi).baseSet := (hTI ▸ hz.1.2).2
      have ho : z ∈ (AD'.chart fo).baseSet := (hTO ▸ hz.2).2
      have hred : z ∈ (CP j).source ∩ (AD.chart fi).baseSet ∩
          (AD'.chart fo).baseSet := ⟨⟨hz.1.1, hi⟩, ho⟩
      refine Eq.trans ?_ (congrArg (TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z))))
        (dite_eq_left hred).symm)
      let aScaled := (frequency j : ℂ) • ((γ j (c (πS z)) : ℂ) •
        (((L j).output.cutoff (d y) : ℂ) • (L j).symbol (d y) (cov j).2))
      let x : EuclideanSpace ℝ (Fin (n + r)) := CP j z
      let η : EuclideanSpace ℝ (Fin (n + r)) := covectorInChart (CP j) z ξ
      have hxcoord : split x = (c (πS z), d y) := hcoord hz.1.1
      let coordinateSymbol : EuclideanSpace ℂ (Fin (AT.rank (Din j).frameIndex)) →L[ℂ]
          EuclideanSpace ℂ (Fin (AT'.rank (Dout j).frameIndex)) :=
        identityTensorSymbolMap a (A.rank (L j).input.frameIndex)
          (A'.rank (L j).output.frameIndex) aScaled
      have hprod : rightProductCutoffSymbol (β j) (γ j) ε x η = coordinateSymbol :=
        rightProductCutoffSymbol_zeroExtended_univ_of_coordinates (n := n) (m := r) (a := a)
          (k := A.rank (L j).input.frameIndex) (l := A'.rank (L j).output.frameIndex)
          (L j).symbol (L j).output.cutoff (γ j) ε x η (c (πS z), d y) hxcoord
      let eIn := AD.euclideanFrameLinearEquiv fi z hi
      let eOut := AD'.euclideanFrameLinearEquiv fo z ho
      let eTin := (tensorSmoothAtlas AC AD).euclideanFrameLinearEquiv (ix, fi) z hz.1.2
      let eTout := (tensorSmoothAtlas AC AD').euclideanFrameLinearEquiv (ix, fo) z hz.2
      let raw := eTout.symm.toLinearMap.comp (coordinateSymbol.toLinearMap.comp eTin.toLinearMap)
      have htf :=
        tensor_atlas_conj_right AC AD AD' ix fi fo z hx hi ho aScaled hz.1.2 hz.2
      let originalIn := AT.euclideanFrameLinearEquiv (Din j).frameIndex z hz.1.2
      let originalOut := AT'.euclideanFrameLinearEquiv (Dout j).frameIndex z hz.2
      have hsourceFrame : originalIn = eTin := rfl
      have htargetFrame : originalOut = eTout := rfl
      let sWeight := (((Dout j).cutoff (CP j z) * (Din j).cutoff (CP j z) : ℝ) : ℂ)
      have hcutI : (Din j).cutoff (CP j z) =
          C.cutoff (c (πS z)) * (L j).input.cutoff (d y) := by
        change C.cutoff (split (CP j z)).1 * (L j).input.cutoff (split (CP j z)).2 = _
        rw [hcoord hz.1.1]
      have hcutO : (Dout j).cutoff (CP j z) = γ j (c (πS z)) * κ j (d y) := by
        change γ j (split (CP j z)).1 * κ j (split (CP j z)).2 = _
        rw [hcoord hz.1.1]
      have hscalar := vertical_cutoff_weights
        (C.cutoff (c (πS z))) ((L j).input.cutoff (d y)) ((L j).output.cutoff (d y))
        (γ j (c (πS z))) (κ j (d y)) (frequency j)
        (fun h ↦ hγone j _ (subset_tsupport _ h)) (fun h ↦ hκone j _ (subset_tsupport _ h))
      let resolved : ℂ := ((γ j (c (πS z)) * κ j (d y) *
          (C.cutoff (c (πS z)) * (L j).input.cutoff (d y)) : ℝ) : ℂ)
      have hWeight : sWeight = resolved :=
        congrArg (fun x : ℝ ↦ (x : ℂ)) (congrArg₂ (· * ·) hcutO hcutI)
      let freq : ℂ := frequency j
      let plateau : ℂ := γ j (c (πS z))
      let outputWeight : ℂ := (L j).output.cutoff (d y)
      let totalWeight : ℂ := (C.cutoff (c (πS z)) * (L j).input.cutoff (d y) *
        (L j).output.cutoff (d y) * frequency j : ℝ)
      have hweights : resolved * (freq * (plateau * outputWeight)) = totalWeight := by
        have castWeights := congrArg (fun x : ℝ ↦ (x : ℂ)) hscalar
        simpa only [resolved, freq, plateau, outputWeight, totalWeight, Complex.ofReal_mul,
          mul_assoc] using castWeights
      let input := eIn.toLinearMap
      let output := eOut.symm.toLinearMap
      let symbol := (L j).symbol (d y) (cov j).2
      let sourceModel := EuclideanSpace ℂ (Fin (A.rank (L j).input.frameIndex))
      let targetModel := EuclideanSpace ℂ (Fin (A'.rank (L j).output.frameIndex))
      have hmap := @tensorMap_smul_right_of_frames (D z) (E (πS z)) (D' z) sourceModel targetModel
        _ _ _ _ _ _ _ _ _ _ input output symbol raw sWeight resolved
        freq plateau outputWeight totalWeight hWeight htf hweights
      let conjugate := fun symbol ↦ (Din j).conjugateCoordinateOperator (Dout j) z symbol hz
      have hweightsOnFrames := (Din j).conjugateCoordinateOperator_eq_of_transport (Dout j) z
        coordinateSymbol hz eTin eTout hsourceFrame htargetFrame raw rfl
      exact (congrArg conjugate hprod).trans (hweightsOnFrames.trans hmap)
    · refine (AtlasChartCutoff.extendedCoordinateOperator_eq_zero (Din j) (Dout j) z _ hz).trans ?_
      have hzero : factor j = 0 := by
        apply atlasAssociatedVerticalCutoffFactor_eq_zero
        intro hred
        by_contra hC0
        have hxs : πS z ∈ c.source := by
          have h : (t z).1 ∈ c.source := hred.1.1.1.2.1
          rwa [t.coe_fst hred.1.1.1.1] at h
        have hxC : πS z ∈ C.frame.baseSet := by
          have h := (C.support_subset (subset_tsupport _ hC0)).2
          change c.symm (c (πS z)) ∈ C.frame.baseSet at h
          rwa [c.left_inv hxs] at h
        have hx : z ∈ (AC.chart ix).baseSet := hAC.symm ▸ hxC
        exact hz ⟨⟨hred.1.1, hTI.symm ▸ ⟨hx, hred.1.2⟩⟩,
          hTO.symm ▸ ⟨hx, hred.2⟩⟩
      exact ((congrArg (TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z)))) hzero).trans
        (TensorProduct.map_zero_right _)).symm
  -- The unchanged finite family assembles by linearity in the sphere factor.
  change (∑ j, g j z ξ) =
    TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z))) (∑ j, factor j)
  exact sum_tensorMap_right (fun j ↦ g j z ξ) factor hpoint

end AtiyahSinger
