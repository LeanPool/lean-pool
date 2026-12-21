/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartCutoff
public import LeanPool.AtiyahSinger.Analysis.AtlasTensorCoefficientSymbol
public import LeanPool.AtiyahSinger.Analysis.FiniteAtlasProductCutoff
public import LeanPool.AtiyahSinger.Geometry.AtlasPresentationChartCutoff

/-!
# The actual horizontal cutoff symbol as a finite tensor factor

Public module ID: M0174.

The full finite symbol in the original associated product charts is the
identity amplification of one explicit base-fiber map. The original output
and sphere plateaus disappear only where the actual symbol and partition
supports require them to equal one. Every chart covector and frequency
cutoff remains in the finite factor, including at general cotangent vectors.

With common original charts and partition weights this factor is independent
of the sphere coefficient bundle. No equality of separately selected factors,
homogeneous replacement or discarded lower-order term is assumed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Filter IsManifold MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] tensorTopology associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere


private theorem productCutoffSymbol_zeroExtended_univ_of_coordinates
    {n m r q : ℕ} (α : SymbolFunction n r q) (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (κ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin (n + m)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hx : EuclideanSpace.finAddEquivProd x = y) :
    productCutoffSymbol (zeroExtendedSymbol Set.univ χ α) κ ε x ξ =
      (productFrequencyCutoff ε ‖(EuclideanSpace.finAddEquivProd (n := n) (m := m) ξ).1‖
        ‖(EuclideanSpace.finAddEquivProd (n := n) (m := m) ξ).2‖ : ℂ) •
          ((κ y.2 : ℂ) • ((χ y.1 : ℂ) • α y.1 (EuclideanSpace.finAddEquivProd ξ).1)) := by
  simp only [productCutoffSymbol, liftedProductSymbol, hx,
    zeroExtendedSymbol_apply_of_mem Set.univ χ α _ _ (Set.mem_univ _)]

private theorem tensor_atlas_conj_left
    {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {U V W : M → Type*}
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℂ (U x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace Unit U)] [TopologicalSpace (TotalSpace Unit V)]
    [TopologicalSpace (TotalSpace Unit W)]
    (A : SmoothComplexBundleAtlas (n := d) U)
    (B' : SmoothComplexBundleAtlas (n := d) W)
    (K : SmoothComplexBundleAtlas (n := d) V)
    (i : A.Index) (j : B'.Index) (k : K.Index) (x : M)
    (hxA : x ∈ (A.chart i).baseSet) (hxB : x ∈ (B'.chart j).baseSet)
    (hxK : x ∈ (K.chart k).baseSet)
    (a : EuclideanSpace ℂ (Fin (A.rank i)) →L[ℂ] EuclideanSpace ℂ (Fin (B'.rank j))) :
    let AT := tensorSmoothAtlas A K
    let BT := tensorSmoothAtlas B' K
    ∀ (hxAT : x ∈ (AT.chart (i, k)).baseSet) (hxBT : x ∈ (BT.chart (j, k)).baseSet),
    let eA := A.euclideanFrameLinearEquiv i x hxA
    let eB := B'.euclideanFrameLinearEquiv j x hxB
    let eAT : U x ⊗[ℂ] V x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (A.rank i * K.rank k)) :=
      AT.euclideanFrameLinearEquiv (i, k) x hxAT
    let eBT : W x ⊗[ℂ] V x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (B'.rank j * K.rank k)) :=
      BT.euclideanFrameLinearEquiv (j, k) x hxBT
    eBT.symm.toLinearMap.comp
      ((tensorIdentitySymbolMap _ _ (K.rank k) a).toLinearMap.comp eAT.toLinearMap) =
      TensorProduct.map
        (eB.symm.toLinearMap.comp (a.toLinearMap.comp eA.toLinearMap))
        (LinearMap.id : Module.End ℂ (V x)) := by
  classical
  let AT := tensorSmoothAtlas A K
  let BT := tensorSmoothAtlas B' K
  dsimp only
  intro hxAT hxBT
  let eA := A.euclideanFrameLinearEquiv i x hxA
  let eB := B'.euclideanFrameLinearEquiv j x hxB
  let eK := K.euclideanFrameLinearEquiv k x hxK
  let eAT : U x ⊗[ℂ] V x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (A.rank i * K.rank k)) :=
      AT.euclideanFrameLinearEquiv (i, k) x hxAT
  let eBT : W x ⊗[ℂ] V x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (B'.rank j * K.rank k)) :=
      BT.euclideanFrameLinearEquiv (j, k) x hxBT
  have hA (v : U x) (w : V x) (s : Fin (A.rank i)) (t : Fin (K.rank k)) :
      eAT (v ⊗ₜ[ℂ] w) (finProdFinEquiv (s, t)) = eA v s * eK w t :=
    tensorSmoothAtlas_euclideanFrameLinearEquiv_tmul A K i k x hxA hxK
      hxAT v w s t
  have hB (v : W x) (w : V x) (s : Fin (B'.rank j)) (t : Fin (K.rank k)) :
      eBT (v ⊗ₜ[ℂ] w) (finProdFinEquiv (s, t)) = eB v s * eK w t :=
    tensorSmoothAtlas_euclideanFrameLinearEquiv_tmul B' K j k x hxB hxK
      hxBT v w s t
  apply TensorProduct.ext'
  intro v w
  change eBT.symm (tensorIdentitySymbolMap _ _ (K.rank k) a (eAT (v ⊗ₜ[ℂ] w))) =
    eB.symm (a (eA v)) ⊗ₜ[ℂ] w
  apply eBT.injective
  rw [eBT.apply_symm_apply]
  apply PiLp.ext
  intro t
  obtain ⟨⟨s, b⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [tensorIdentitySymbolMap_apply _ (eA v) (eK w) _ (hA v w), hB,
    eB.apply_symm_apply]


private theorem native_pullback_euclideanFrame {d k a : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    (E : M → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin a)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
    [IsSmoothComplexBundle (n := d) (r := a) E]
    (q : C(N, M)) (hq : ContMDiff (𝓡 k) (𝓡 d) ∞ q)
    (frame original : Trivialization (EuclideanSpace ℂ (Fin a))
      (π (EuclideanSpace ℂ (Fin a)) E))
    (hframe : MemTrivializationAtlas frame) (hOriginal : frame = original) (z : N) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : MemTrivializationAtlas original := hOriginal ▸ hframe
    let A := nativeSmoothComplexBundleAtlas (n := d) (r := a) E
    let B := A.pullback q hq
    let index : A.Index := ⟨frame, hframe⟩
    ∀ (hz : z ∈ (B.chart index).baseSet) (hx : q z ∈ original.baseSet),
      B.euclideanFrameLinearEquiv index z hz =
        (original.continuousLinearEquivAt ℂ (q z) hx).toLinearEquiv := by
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  intro A B index hz hx
  apply LinearEquiv.ext
  intro v
  have h := (A.exists_pullbackChart q index).choose_spec.2
    (⟨z, v⟩ : TotalSpace Unit ((q : N → M) *ᵖ E))
  change (B.chart index ⟨z, v⟩).2 =
    (EuclideanSpace.equiv (Fin a) ℂ) (frame ⟨q z, v⟩).2 at h
  rw [hOriginal] at h
  apply PiLp.ext
  intro i
  exact congrArg (fun c : Fin a → ℂ ↦ c i) h


private theorem tensorMap_smul_left_conjugate
    {U V W A B : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (i : U →ₗ[ℂ] A) (o : B →ₗ[ℂ] W) (t : A →L[ℂ] B) (a b c d e f : ℂ)
    (h : a * (b * (c * d)) = e * f) :
    a • TensorProduct.map (o.comp ((b • (c • (d • t))).toLinearMap.comp i))
      (LinearMap.id : Module.End ℂ V) =
      e • TensorProduct.map (f • (o.comp (t.toLinearMap.comp i)))
        (LinearMap.id : Module.End ℂ V) := by
  apply TensorProduct.ext'
  intro u v
  simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe, smul_apply, map_smul, TensorProduct.smul_tmul', smul_smul, h]

private theorem tensorMap_smul_left_of_frames
    {U V W A B : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (i : U →ₗ[ℂ] A) (o : B →ₗ[ℂ] W) (t : A →L[ℂ] B)
    (raw : U ⊗[ℂ] V →ₗ[ℂ] W ⊗[ℂ] V) (base : U →ₗ[ℂ] W)
    (weight resolved frequency plateau output result baseWeight : ℂ)
    (hweight : weight = resolved)
    (hraw : raw = TensorProduct.map
      (o.comp ((frequency • (plateau • (output • t))).toLinearMap.comp i)) LinearMap.id)
    (hbase : base = baseWeight • (o.comp (t.toLinearMap.comp i)))
    (hscalar : resolved * (frequency * (plateau * output)) = result * baseWeight) :
    weight • raw = result • TensorProduct.map base LinearMap.id := by
  rw [hweight, hraw, hbase]
  exact tensorMap_smul_left_conjugate i o t resolved frequency plateau output
    result baseWeight hscalar

private theorem sum_tensorMap_left_smul {Index U V W : Type*} [Fintype Index]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (g : Index → U ⊗[ℂ] V →ₗ[ℂ] W ⊗[ℂ] V)
    (base : Index → U →ₗ[ℂ] W) (weights : Index → ℂ)
    (h : ∀ j, g j = weights j • TensorProduct.map (base j) LinearMap.id) :
    (∑ j, g j) = TensorProduct.map (∑ j, weights j • base j) LinearMap.id := by
  rw [Finset.sum_congr rfl (fun j _ ↦ h j)]
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.sum_tmul, TensorProduct.smul_tmul']

private theorem horizontal_cutoff_weights
    (input output otherOutput sphere plateau frequency : ℝ)
    (hother : output ≠ 0 → otherOutput = 1) (hplateau : sphere ≠ 0 → plateau = 1) :
    (otherOutput * plateau * (input * sphere)) * (frequency * plateau * output) =
      (sphere * frequency) * (output * input) := by
  by_cases houtput : output = 0
  · simp only [houtput, mul_zero, zero_mul]
  by_cases hsphere : sphere = 0
  · simp only [hsphere, mul_zero, zero_mul]
  rw [hother houtput, hplateau hsphere]
  ring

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


variable {a' : ℕ}
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)
local notation "V₁" => EuclideanSpace ℂ (Fin a')

local notation "T'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z

omit [IsManifold (𝓡 n) ∞ B] [IsSmoothComplexBundle (n := n) (r := a) E] [IsFiniteRank F]
  [IsSmoothComplexBundle (n := n) (r := a') E'] in
private theorem horizontal_globalSymbol_eq_zero_of_missing_chart
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (b : B) (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (J : AtlasBundlePresentation A) (Co : BundleChartCutoff (r := a') E' L.chart)
    (hCoFrame : Co.frame = L.output.frame) (z : Z) (j : Fin J.size)
    (ξ : TangentSpace (𝓡 n) (πS z) →L[ℝ] ℝ)
    (hweight : J.cutoff j (associatedSphereTrivialization S b z).2 ≠ 0)
    (hmissing : z ∈ (associatedSphereProductChart S b L.chart (J.chart j)).source →
      πS z ∈ L.input.frame.baseSet → πS z ∈ Co.frame.baseSet →
      z ∈ (associatedSphereTrivialization S b).source →
      (associatedSphereTrivialization S b z).2 ∈ (A.chart (J.frameIndex j)).baseSet → False) :
    L.globalSymbolFunction (πS z) ξ = 0 := by
  apply L.globalSymbolFunction_eq_zero
  rintro ⟨x, hx, hxe⟩
  have hxs : πS z ∈ L.chart.source := hxe ▸ L.chart.map_target (L.output.support_subset hx.1).1
  have hxI : πS z ∈ L.input.frame.baseSet := hxe ▸ (L.input.support_subset hx.2).2
  have hxO : πS z ∈ L.output.frame.baseSet := hxe ▸ (L.output.support_subset hx.1).2
  have hxb : πS z ∈ (S.trivialization b).baseSet := houtput ⟨x, hx.1, hxe⟩
  let t := associatedSphereTrivialization S b
  have htbase : t.baseSet = (S.trivialization b).baseSet :=
    (exists_associatedBundleTrivialization S.toIsPrincipalBundle
      (S.trivialization b) (S.equivariant b)).choose_spec.1
  have ht : z ∈ t.source := t.mem_source.mpr (htbase.symm ▸ hxb)
  have hys := J.support_subset j (subset_tsupport _ hweight)
  have hcp : z ∈ (associatedSphereProductChart S b L.chart (J.chart j)).source := by
    refine ⟨⟨ht, ?_⟩, Set.mem_univ _⟩
    change (t z).1 ∈ L.chart.source ∧ (t z).2 ∈ (J.chart j).source
    rw [t.coe_fst ht]
    exact ⟨hxs, hys.1⟩
  exact hmissing hcp hxI (hCoFrame.symm ▸ hxO) ht hys.2



open scoped Classical in
/-- Finite horizontal cutoff assembly using the original bundle charts. -/
def HasAssociatedSphereTensorHorizontalSymbolFactor
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (J : AtlasBundlePresentation A)
    (Co : BundleChartCutoff (r := a') E' L.chart)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκK : ∀ j, HasCompactSupport (κ j))
    (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (ε : ℝ) : Prop :=
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let Kout (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
      ⟨J.frameIndex j, κ j, hκ j, hκK j, hκsupport j⟩
    let CP (j : Fin J.size) := associatedSphereProductChart S b L.chart (J.chart j)
    let Din (j : Fin J.size) := associatedSphereTensorChartCutoff S E A σ hσ b
      L.chart L.input hinput (J.chart j) (J.chartCutoff j)
    let Dout (j : Fin J.size) := associatedSphereTensorChartCutoff S E' A σ hσ b
      L.chart Co hCo (J.chart j) (Kout j)
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    ∀ (g : Fin J.size → AtlasSymbolFunction (n := n + r) T T'),
      (∀ j z ξ, g j z ξ = (Din j).extendedCoordinateOperator (Dout j) z
          (tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
            (productCutoffSymbol α (κ j) ε (CP j z) (covectorInChart (CP j) z ξ)))) →
      ∀ (z : Z) (ξ : TangentSpace (𝓡 (n + r)) z →L[ℝ] ℝ),
        let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
        let cov (j : Fin J.size) := split (covectorInChart (CP j) z ξ)
        let weight (j : Fin J.size) :=
          J.cutoff j (associatedSphereTrivialization S b z).2 *
            productFrequencyCutoff ε ‖(cov j).1‖ ‖(cov j).2‖
        (∑ j, g j z ξ) = TensorProduct.map
          (∑ j, (weight j : ℂ) •
            (L.globalSymbolFunction (πS z)
              (covectorFromChart L.chart (πS z) (cov j).1)).toLinearMap)
          (LinearMap.id : Module.End ℂ (D z))

private def HasHorizontalCommonChartSymbolFactor
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (J : AtlasBundlePresentation A)
    (Co : BundleChartCutoff (r := a') E' L.chart)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκK : ∀ j, HasCompactSupport (κ j))
    (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (ε : ℝ) : Prop :=
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let Kout (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
      ⟨J.frameIndex j, κ j, hκ j, hκK j, hκsupport j⟩
    let CP (j : Fin J.size) := associatedSphereProductChart S b L.chart (J.chart j)
    let Din (j : Fin J.size) := associatedSphereTensorChartCutoff S E A σ hσ b
      L.chart L.input hinput (J.chart j) (J.chartCutoff j)
    let Dout (j : Fin J.size) := associatedSphereTensorChartCutoff S E' A σ hσ b
      L.chart Co hCo (J.chart j) (Kout j)
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    ∀ (z : Z) (ξ : TangentSpace (𝓡 (n + r)) z →L[ℝ] ℝ),
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      let cov (j : Fin J.size) := split (covectorInChart (CP j) z ξ)
      ∀ (j : Fin J.size) (hz : z ∈ (CP j).source ∩
          ((associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).chart
            (Din j).frameIndex).baseSet ∩
          ((associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ).chart
            (Dout j).frameIndex).baseSet),
        (Din j).conjugateCoordinateOperator (Dout j) z
          (tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
            (productCutoffSymbol α (κ j) ε (CP j z) (covectorInChart (CP j) z ξ))) hz =
        ((J.cutoff j (associatedSphereTrivialization S b z).2 *
          productFrequencyCutoff ε ‖(cov j).1‖ ‖(cov j).2‖ : ℝ) : ℂ) •
          TensorProduct.map
            (L.globalSymbolFunction (πS z) (covectorFromChart L.chart (πS z) (cov j).1)).toLinearMap
            (LinearMap.id : Module.End ℂ (D z))

private theorem horizontalCommonChartSymbolFactor
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (J : AtlasBundlePresentation A)
    (Co : BundleChartCutoff (r := a') E' L.chart) (hCoFrame : Co.frame = L.output.frame)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (hCoOne : ∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1)
    (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκK : ∀ j, HasCompactSupport (κ j))
    (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (hκone : ∀ j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ j y = 1)
    (ε : ℝ) :
    HasHorizontalCommonChartSymbolFactor
      S E A σ E' L hσ b hinput J Co hCo κ hκ hκK hκsupport ε := by
  classical
  unfold HasHorizontalCommonChartSymbolFactor
  let := L.input.frame_mem_atlas
  let := L.output.frame_mem_atlas
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let AT' := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
  intro Kout CP Din Dout α z ξ split cov j hz
  let dm := linearModelDiffeomorph split.symm Z
  have hq : ContMDiff (𝓡 (n + r)) (𝓡 n) ∞ πS :=
    (smoothAssociatedSphereProjection S).contMDiff.comp dm.symm.contMDiff
  let AE := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
  let AE' := nativeSmoothComplexBundleAtlas (n := n) (r := a') E'
  let AC := AE.pullback πS hq
  let AC' := AE'.pullback πS hq
  let AD := associatedSphereSmoothBundleAtlas S A σ hσ
  let t := associatedSphereTrivialization S b
  let y := (t z).2
  let frequency (j : Fin J.size) : ℝ :=
    productFrequencyCutoff ε ‖(cov j).1‖ ‖(cov j).2‖
  let baseCov (j : Fin J.size) := covectorFromChart L.chart (πS z) (cov j).1
  let baseMap (j : Fin J.size) := (L.globalSymbolFunction (πS z) (baseCov j)).toLinearMap
  let d := J.chart j
  let ix : AC.Index := ⟨L.input.frame, L.input.frame_mem_atlas⟩
  let ox : AC'.Index := ⟨Co.frame, Co.frame_mem_atlas⟩
  let fx : AD.Index := (b, J.frameIndex j)
  have hAI := (AE.exists_pullbackChart πS ⟨L.input.frame, L.input.frame_mem_atlas⟩).choose_spec.1
  have hAO := (AE'.exists_pullbackChart πS ⟨Co.frame, Co.frame_mem_atlas⟩).choose_spec.1
  have hTI := (exists_tensor_trivialization (AC.chart ix) (AD.chart fx)
    (AC.linear ix) (AD.linear fx)).choose_spec.1
  have hTO := (exists_tensor_trivialization (AC'.chart ox) (AD.chart fx)
    (AC'.linear ox) (AD.linear fx)).choose_spec.1
  have hcoord (hz : z ∈ (CP j).source) :
      split (CP j z) = (L.chart (πS z), d y) := by
    have ht : z ∈ t.source := hz.1.1
    change split (split.symm ((L.chart.prod d) (t z))) = _
    rw [split.apply_symm_apply]
    change (L.chart (t z).1, d (t z).2) = _
    rw [t.coe_fst ht]
  have hi : z ∈ (AC.chart ix).baseSet := (hTI ▸ hz.1.2).1
  have ho : z ∈ (AC'.chart ox).baseSet := (hTO ▸ hz.2).1
  have hf : z ∈ (AD.chart fx).baseSet := (hTI ▸ hz.1.2).2
  have hxs : πS z ∈ L.chart.source := by
    have h : (t z).1 ∈ L.chart.source := hz.1.1.1.2.1
    rwa [t.coe_fst hz.1.1.1.1] at h
  have hxI : πS z ∈ L.input.frame.baseSet := by
    change z ∈ πS ⁻¹' L.input.frame.baseSet
    exact hAI ▸ hi
  have hxO : πS z ∈ L.output.frame.baseSet := by
    have h : πS z ∈ Co.frame.baseSet := by
      change z ∈ πS ⁻¹' Co.frame.baseSet
      exact hAO ▸ ho
    rwa [hCoFrame] at h
  have hys : y ∈ d.source := hz.1.1.1.2.2
  have hcut : (J.chartCutoff j).cutoff (d y) = J.cutoff j y := by
    have h := J.chartCutoff_pullback j y
    change (if y ∈ d.source then (J.chartCutoff j).cutoff (d y) else 0) = _ at h
    rwa [ite_eq_left hys] at h
  have hbaseCov : covectorInChart L.chart (πS z) (baseCov j) = (cov j).1 :=
    covectorInChart_covectorFromChart L.chart L.chart_mem_atlas (πS z) hxs (cov j).1
  have hprod : productCutoffSymbol α (κ j) ε (CP j z)
      (covectorInChart (CP j) z ξ) =
      (frequency j : ℂ) • ((κ j (d y) : ℂ) •
        ((L.output.cutoff (L.chart (πS z)) : ℂ) •
          L.symbol (L.chart (πS z)) (cov j).1)) :=
    productCutoffSymbol_zeroExtended_univ_of_coordinates L.symbol L.output.cutoff
      (κ j) ε (CP j z) (covectorInChart (CP j) z ξ) _ (hcoord hz.1.1)
  let eIn := AC.euclideanFrameLinearEquiv ix z hi
  let eOut := AC'.euclideanFrameLinearEquiv ox z ho
  have hTin : z ∈ ((tensorSmoothAtlas AC AD).chart (ix, fx)).baseSet := hz.1.2
  have hTout : z ∈ ((tensorSmoothAtlas AC' AD).chart (ox, fx)).baseSet := hz.2
  let aScaled : V₀ →L[ℂ] V₁ := (frequency j : ℂ) • ((κ j (d y) : ℂ) •
    ((L.output.cutoff (L.chart (πS z)) : ℂ) •
      L.symbol (L.chart (πS z)) (cov j).1))
  refine (congrArg (fun symbol : V₀ →L[ℂ] V₁ ↦
    (Din j).conjugateCoordinateOperator (Dout j) z
      (tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j)) symbol) hz) hprod).trans ?_
  have hei : eIn =
      (L.input.frame.continuousLinearEquivAt ℂ (πS z) hxI).toLinearEquiv :=
    native_pullback_euclideanFrame E πS hq L.input.frame L.input.frame
      L.input.frame_mem_atlas rfl z hi hxI
  have heo : eOut =
      (L.output.frame.continuousLinearEquivAt ℂ (πS z) hxO).toLinearEquiv :=
    native_pullback_euclideanFrame E' πS hq Co.frame L.output.frame
      Co.frame_mem_atlas hCoFrame z ho hxO
  let transport (input : E (πS z) ≃ₗ[ℂ] V₀) (output : E' (πS z) ≃ₗ[ℂ] V₁) :=
    TensorProduct.map
      (output.symm.toLinearMap.comp (aScaled.toLinearMap.comp input.toLinearMap))
      (LinearMap.id : Module.End ℂ (D z))
  have htf := @tensor_atlas_conj_left (n + r) Z _ _
    ((πS : Z → B) *ᵖ E) D ((πS : Z → B) *ᵖ E') _ _ _ _ _ _ _ _ _
    AC AC' AD ix ox fx z hi ho hf aScaled hTin hTout
  have hcutI : (Din j).cutoff (CP j z) =
      L.input.cutoff (L.chart (πS z)) * J.cutoff j y := by
    change L.input.cutoff (split (CP j z)).1 *
      (J.chartCutoff j).cutoff (split (CP j z)).2 = _
    rw [hcoord hz.1.1, hcut]
  have hcutO : (Dout j).cutoff (CP j z) =
      Co.cutoff (L.chart (πS z)) * κ j (d y) := by
    change Co.cutoff (split (CP j z)).1 * κ j (split (CP j z)).2 = _
    rw [hcoord hz.1.1]
  have hκplateau (h : J.cutoff j y ≠ 0) : κ j (d y) = 1 :=
    hκone j _ (subset_tsupport _ (by
      change (J.chartCutoff j).cutoff (d y) ≠ 0
      rw [hcut]
      exact h))
  have hscalar := horizontal_cutoff_weights
    (L.input.cutoff (L.chart (πS z))) (L.output.cutoff (L.chart (πS z)))
    (Co.cutoff (L.chart (πS z))) (J.cutoff j y) (κ j (d y)) (frequency j)
    (fun h ↦ hCoOne _ (subset_tsupport _ h)) hκplateau
  have hsourceFrame : AT.euclideanFrameLinearEquiv (Din j).frameIndex z hz.1.2 =
      (tensorSmoothAtlas AC AD).euclideanFrameLinearEquiv (ix, fx) z hTin := rfl
  have htargetFrame : AT'.euclideanFrameLinearEquiv (Dout j).frameIndex z hz.2 =
      (tensorSmoothAtlas AC' AD).euclideanFrameLinearEquiv (ox, fx) z hTout := rfl
  let sWeight := (((Dout j).cutoff (CP j z) * (Din j).cutoff (CP j z) : ℝ) : ℂ)
  let input := (L.input.frame.continuousLinearEquivAt ℂ (πS z) hxI).toLinearEquiv.toLinearMap
  let output := (L.output.frame.continuousLinearEquivAt ℂ (πS z) hxO).toLinearEquiv.symm.toLinearMap
  let symbol := L.symbol (L.chart (πS z)) (cov j).1
  let idD : Module.End ℂ (D z) := LinearMap.id
  let A₀ := output.comp (symbol.toLinearMap.comp input)
  let A₁ := output.comp (aScaled.toLinearMap.comp input)
  let resultWeight : ℂ := ((J.cutoff j y * frequency j : ℝ) : ℂ)
  let baseWeight : ℂ := ((L.output.cutoff (L.chart (πS z)) * L.input.cutoff (L.chart (πS z)) :
    ℝ) : ℂ)
  let resolved : ℂ := ((Co.cutoff (L.chart (πS z)) * κ j (d y) *
    (L.input.cutoff (L.chart (πS z)) * J.cutoff j y) : ℝ) : ℂ)
  have hWeight : sWeight = resolved :=
    congrArg (fun x : ℝ ↦ (x : ℂ)) (congrArg₂ (· * ·) hcutO hcutI)
  have hx : πS z ∈ L.chart.source ∩ L.input.frame.baseSet ∩
      L.output.frame.baseSet := ⟨⟨hxs, hxI⟩, hxO⟩
  have hOut : output = (L.output.frame.symmL ℂ (πS z)).toLinearMap := by
    exact congrArg ContinuousLinearMap.toLinearMap
      (L.output.frame.symm_continuousLinearEquivAt_eq' (R := ℂ) hxO)
  have hIn : input = (L.input.frame.continuousLinearMapAt ℂ (πS z)).toLinearMap := by
    exact congrArg ContinuousLinearMap.toLinearMap
      (L.input.frame.coe_continuousLinearEquivAt_eq' (R := ℂ) hxI)
  have hbase : baseMap j = baseWeight • A₀ := by
    change (L.globalSymbolFunction (πS z) (baseCov j)).toLinearMap = _
    rw [L.globalSymbolFunction_eq_ite, ite_eq_left hx, hbaseCov]
    change baseWeight • ((L.output.frame.symmL ℂ (πS z)).toLinearMap.comp
      (symbol.toLinearMap.comp (L.input.frame.continuousLinearMapAt ℂ (πS z)).toLinearMap)) = _
    rw [← hOut, ← hIn]
  have hweights := congrArg (fun x : ℝ ↦ (x : ℂ)) hscalar
  let frameInput := (tensorSmoothAtlas AC AD).euclideanFrameLinearEquiv (ix, fx) z hTin
  let frameOutput := (tensorSmoothAtlas AC' AD).euclideanFrameLinearEquiv (ox, fx) z hTout
  let value := tensorIdentitySymbolMap (AC.rank ix) (AC'.rank ox) (AD.rank fx) aScaled
  let raw := frameOutput.symm.toLinearMap.comp (value.toLinearMap.comp frameInput.toLinearMap)
  have hraw : raw = transport eIn eOut := htf
  have htransport : transport eIn eOut = TensorProduct.map A₁ idD :=
    congrArg₂ transport hei heo
  have hscale : resolved * ((frequency j : ℂ) * ((κ j (d y) : ℂ) *
      (L.output.cutoff (L.chart (πS z)) : ℂ))) = resultWeight * baseWeight := by
    simpa only [resolved, resultWeight, baseWeight, Complex.ofReal_mul, mul_assoc]
      using hweights
  have hmap := @tensorMap_smul_left_of_frames (E (πS z)) (D z) (E' (πS z)) V₀ V₁
    _ _ _ _ _ _ _ _ _ _ input output symbol raw (baseMap j)
    sWeight resolved (frequency j : ℂ) (κ j (d y) : ℂ)
    (L.output.cutoff (L.chart (πS z)) : ℂ) resultWeight baseWeight hWeight
    (hraw.trans htransport) hbase hscale
  have hweightsOnFrames := (Din j).conjugateCoordinateOperator_eq_of_transport (Dout j) z
    (tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j)) aScaled) hz
    frameInput frameOutput hsourceFrame htargetFrame raw rfl
  exact hweightsOnFrames.trans hmap

open scoped Classical in
/-- The actual finite horizontal cutoff symbol has one explicit coefficient-independent factor. -/
theorem associatedSphereTensorHorizontalSymbol_eq_finiteTensorFactor
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (J : AtlasBundlePresentation A)
    (Co : BundleChartCutoff (r := a') E' L.chart) (hCoFrame : Co.frame = L.output.frame)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (hCoOne : ∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1)
    (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκK : ∀ j, HasCompactSupport (κ j))
    (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (hκone : ∀ j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ j y = 1)
    (ε : ℝ) :
    HasAssociatedSphereTensorHorizontalSymbolFactor
      S E A σ E' L hσ b hinput J Co hCo κ hκ hκK hκsupport ε := by
  classical
  unfold HasAssociatedSphereTensorHorizontalSymbolFactor
  let := L.input.frame_mem_atlas
  let := L.output.frame_mem_atlas
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let AT' := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
  intro Kout CP Din Dout α g hg z ξ split cov weight
  let dm := linearModelDiffeomorph split.symm Z
  have hq : ContMDiff (𝓡 (n + r)) (𝓡 n) ∞ πS :=
    (smoothAssociatedSphereProjection S).contMDiff.comp dm.symm.contMDiff
  let AE := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
  let AE' := nativeSmoothComplexBundleAtlas (n := n) (r := a') E'
  let AC := AE.pullback πS hq
  let AC' := AE'.pullback πS hq
  let AD := associatedSphereSmoothBundleAtlas S A σ hσ
  let t := associatedSphereTrivialization S b
  let y := (t z).2
  let frequency (j : Fin J.size) : ℝ :=
    productFrequencyCutoff ε ‖(cov j).1‖ ‖(cov j).2‖
  let baseCov (j : Fin J.size) := covectorFromChart L.chart (πS z) (cov j).1
  let baseMap (j : Fin J.size) := (L.globalSymbolFunction (πS z) (baseCov j)).toLinearMap
  let tensorMap (j : Fin J.size) :=
    TensorProduct.map (baseMap j) (LinearMap.id : Module.End ℂ (D z))
  have hpoint (j : Fin J.size) :
      g j z ξ =
        ((J.cutoff j y * frequency j : ℝ) : ℂ) • tensorMap j := by
    let d := J.chart j
    let ix : AC.Index := ⟨L.input.frame, L.input.frame_mem_atlas⟩
    let ox : AC'.Index := ⟨Co.frame, Co.frame_mem_atlas⟩
    let fx : AD.Index := (b, J.frameIndex j)
    have hAD : (AD.chart fx).baseSet =
        t.source ∩ t ⁻¹' (Set.univ ×ˢ (A.chart (J.frameIndex j)).baseSet) :=
      (exists_associatedEquivariant_chart S.toIsPrincipalBundle σ
        (S.trivialization b) (S.equivariant b) (A.chart (J.frameIndex j))
        (A.linear (J.frameIndex j))).choose_spec.1
    have fiberMem (ht : z ∈ t.source) (hy : y ∈ (A.chart (J.frameIndex j)).baseSet) :
        z ∈ (AD.chart fx).baseSet := hAD.symm ▸ ⟨ht, Set.mem_univ _, hy⟩
    have hAI := (AE.exists_pullbackChart πS ⟨L.input.frame, L.input.frame_mem_atlas⟩).choose_spec.1
    have hAO := (AE'.exists_pullbackChart πS ⟨Co.frame, Co.frame_mem_atlas⟩).choose_spec.1
    have hTI := (exists_tensor_trivialization (AC.chart ix) (AD.chart fx)
      (AC.linear ix) (AD.linear fx)).choose_spec.1
    have hTO := (exists_tensor_trivialization (AC'.chart ox) (AD.chart fx)
      (AC'.linear ox) (AD.linear fx)).choose_spec.1
    refine (hg j z ξ).trans ?_
    by_cases hz : z ∈ (CP j).source ∩ (AT.chart (Din j).frameIndex).baseSet ∩
        (AT'.chart (Dout j).frameIndex).baseSet
    · refine (AtlasChartCutoff.extendedCoordinateOperator_of_mem (Din j) (Dout j) z _ hz).trans ?_
      exact horizontalCommonChartSymbolFactor S E A σ E' L hσ b hinput J Co hCoFrame
        hCo hCoOne κ hκ hκK hκsupport hκone ε z ξ j hz
    · refine (AtlasChartCutoff.extendedCoordinateOperator_eq_zero (Din j) (Dout j) z _ hz).trans ?_
      by_cases hj0 : J.cutoff j y = 0
      · simp only [hj0, zero_mul, Complex.ofReal_zero, zero_smul]
      have hG := horizontal_globalSymbol_eq_zero_of_missing_chart S E A E' L b houtput
        J Co hCoFrame z j (baseCov j) hj0 (fun hcp hxI hxC ht hy ↦ by
          have hf := fiberMem ht hy
          exact hz ⟨⟨hcp, hTI.symm ▸ ⟨hAI.symm ▸ hxI, hf⟩⟩,
            hTO.symm ▸ ⟨hAO.symm ▸ hxC, hf⟩⟩)
      simp only [tensorMap, baseMap, hG, ContinuousLinearMap.toLinearMap_zero,
        TensorProduct.map_zero_left, smul_zero]
  exact sum_tensorMap_left_smul (fun j ↦ g j z ξ) baseMap
    (fun j ↦ ((J.cutoff j y * frequency j : ℝ) : ℂ)) hpoint

end AtiyahSinger
