/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasBundleIsoSobolev
public import LeanPool.AtiyahSinger.Analysis.GradedLeftColumnEllipticBound
public import LeanPool.AtiyahSinger.Analysis.HorizontalReverseGlobalMetricLowCone
public import LeanPool.AtiyahSinger.Analysis.VerticalRegularizationGlobalMetric

/-!
# The original forward joint graph controls H1 through its specified elliptic graded column

Public module ID: M0091.

Both original O/U/I regularizations enter the actual supplied native K through
full smooth conjugation identities. The fixed-Q vertical graph bounds for the
vertical regularization and the full horizontal error are used directly.
The resulting native first-column elliptic estimate is transported through the
same fiber isomorphisms and the original metric inclusions. Ellipticity of K
is an explicit hypothesis.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

private theorem norm_linearMap_le_of_subtraction {Source Target : Type*}
    [AddCommGroup Source] [Module ℂ Source] [NormedAddCommGroup Target] [Module ℂ Target]
    (f : Source →ₗ[ℂ] Target) (x y : Source) :
    ‖f x‖ ≤ ‖f y‖ + ‖f (y - x)‖ := by
  have h : x = y - (y - x) := by abel
  have hmap := (congrArg f h).trans (f.map_sub y (y - x))
  exact (congrArg norm hmap).trans_le (norm_sub_le (f y) (f (y - x)))

private theorem forward_graph_norm_arithmetic
    {x y z high low horiz vert atlasHigh atlasLow atlasHoriz atlasVert actualHoriz
      errorHoriz : ℝ}
    (a₁ a₀ b₀ d₀ mi mh cH cV cK : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hd₀ : 0 ≤ d₀)
    (hmi : 0 ≤ mi) (hmh : 0 ≤ mh) (hcH : 0 ≤ cH) (hcV : 0 ≤ cV) (hcK : 0 ≤ cK)
    (hhigh : atlasHigh ≤ a₁ * high) (hcolumn : high ≤ cK * (low + horiz + vert))
    (hlow : low ≤ a₀ * atlasLow) (hlowChart : atlasLow ≤ mi * x)
    (hhoriz : horiz ≤ b₀ * atlasHoriz) (hvert : vert ≤ d₀ * atlasVert)
    (htriangle : atlasHoriz ≤ actualHoriz + errorHoriz) (hhorizChart : actualHoriz ≤ mh * y)
    (hhorizError : errorHoriz ≤ cH * (x + z)) (hvertError : atlasVert ≤ cV * (x + z)) :
    atlasHigh ≤ a₁ * cK * (a₀ * mi + b₀ * (mh + cH) + d₀ * cV) * (x + y + z) := by
  let g := x + y + z
  have hxg : x ≤ g := by dsimp [g]; linarith
  have hyg : y ≤ g := by dsimp [g]; linarith
  have hxzg : x + z ≤ g := by dsimp [g]; linarith
  have lowBound : low ≤ (a₀ * mi) * g :=
    (hlow.trans (mul_le_mul_of_nonneg_left
      (hlowChart.trans (mul_le_mul_of_nonneg_left hxg hmi)) ha₀)).trans_eq (by ring)
  have horizChartBound : atlasHoriz ≤ (mh + cH) * g :=
    (htriangle.trans (add_le_add (hhorizChart.trans (mul_le_mul_of_nonneg_left hyg hmh))
      (hhorizError.trans (mul_le_mul_of_nonneg_left hxzg hcH)))).trans_eq (by ring)
  have horizBound : horiz ≤ (b₀ * (mh + cH)) * g :=
    (hhoriz.trans (mul_le_mul_of_nonneg_left horizChartBound hb₀)).trans_eq (by ring)
  have vertBound : vert ≤ (d₀ * cV) * g :=
    (hvert.trans (mul_le_mul_of_nonneg_left
      (hvertError.trans (mul_le_mul_of_nonneg_left hxzg hcV)) hd₀)).trans_eq (by ring)
  have sumBound := add_le_add (add_le_add lowBound horizBound) vertBound
  exact (hhigh.trans (mul_le_mul_of_nonneg_left (hcolumn.trans
    (mul_le_mul_of_nonneg_left sumBound hcK)) ha₁)).trans_eq (by ring)

private theorem exists_atlasNativeSection_sobolev_comparison
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (N : SmoothFiniteComplexBundle (n := m) M)
    (e : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber; Iso E N.Fiber)
    (he : IsSmoothAtlasToNative A N e) (hi : IsSmoothAtlasFromNative A N e)
    (L : AtlasBundlePresentation A)
    (J : SmoothBundlePresentation (n := m) (r := N.rank) N.Fiber) (s : ℝ) :
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    let native := nativeSmoothComplexBundleAtlas (n := m) (r := N.rank) N.Fiber
    let sectionEquiv := (atlasSmoothSectionEquiv A native e he hi).trans
      (nativeSmoothSectionLinearEquiv N.Fiber)
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w : A.smoothSections,
      ‖J.smoothToSobolev s (sectionEquiv w)‖ ≤ c * ‖L.smoothToSobolev s w‖ ∧
      ‖L.smoothToSobolev s w‖ ≤ c * ‖J.smoothToSobolev s (sectionEquiv w)‖ := by
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  intro native sectionEquiv
  let comparison := atlasSmoothSectionEquiv A native e he hi
  obtain ⟨c, hc, h⟩ := exists_atlasSmoothSectionEquiv_sobolev_comparison
    A native e he hi L J.toAtlasBundlePresentation s
  refine ⟨c, hc, fun w ↦ ?_⟩
  have hJ := J.nativeAtlasSobolevEquiv_smoothToSobolev s
    (nativeSmoothSectionLinearEquiv N.Fiber (comparison w))
  have hnorm : ‖J.toAtlasBundlePresentation.smoothToSobolev s (comparison w)‖ =
      ‖J.smoothToSobolev s (sectionEquiv w)‖ := by
    simpa only [sectionEquiv, comparison, LinearEquiv.trans_apply,
      LinearIsometryEquiv.norm_map, LinearEquiv.symm_apply_apply]
      using (congrArg (fun u ↦ ‖u‖) hJ).symm
  exact ⟨hnorm.symm.trans_le (h w).1,
    (h w).2.trans_eq (congrArg (fun x : ℝ ↦ c * x) hnorm)⟩

private structure ZeroOrderNormBounds {S : Type*} (native atlas integral : S → ℝ) where
  atlasFactor : ℝ
  integralFactor : ℝ
  atlasFactor_nonneg : 0 ≤ atlasFactor
  integralFactor_pos : 0 < integralFactor
  native_le_atlas : ∀ w, native w ≤ atlasFactor * atlas w
  atlas_le_integral : ∀ w, atlas w ≤ integralFactor * integral w

private theorem exists_atlasNativeSection_zeroNorm_comparison
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (N : SmoothFiniteComplexBundle (n := m) M)
    (e : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber; Iso E N.Fiber)
    (he : IsSmoothAtlasToNative A N e) (hi : IsSmoothAtlasFromNative A N e)
    (L : AtlasBundlePresentation A) (J : SmoothBundlePresentation (n := m) (r := N.rank) N.Fiber)
    (l : ContinuousHermitianMetric E) (hl : A.IsSmoothHermitianMetric l)
    (k : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (μ : Measure M) [IsSmoothPositiveMeasure (n := m) μ]
    (pairing : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
      ∀ x v w, k.pairing x (e.linearEquiv x v) (e.linearEquiv x w) = (l.toCore x).inner v w) :
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    let native := nativeSmoothComplexBundleAtlas (n := m) (r := N.rank) N.Fiber
    let sectionEquiv := (atlasSmoothSectionEquiv A native e he hi).trans
      (nativeSmoothSectionLinearEquiv N.Fiber)
    Nonempty (ZeroOrderNormBounds (fun w ↦ ‖J.smoothToSobolev 0 (sectionEquiv w)‖)
      (fun w ↦ ‖L.smoothToSobolev 0 w‖) (fun w ↦ ‖k.smoothToL2 μ (sectionEquiv w)‖)) := by
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  intro native sectionEquiv
  obtain ⟨a, ha, hAtlas⟩ := exists_atlasNativeSection_sobolev_comparison A N e he hi L J 0
  obtain ⟨b, _, hb, _, hIntegral⟩ := A.exists_sobolevZero_l2_comparison L l hl N k μ e he hi pairing
  exact ⟨⟨a, b, ha, hb, fun w ↦ (hAtlas w).1, fun w ↦ (hIntegral w).1⟩⟩

private theorem exists_forward_graph_bound_of_chart_norms {S H V : Type*} [Sub H]
    (horizontal horizontalApproximation : S → H) (vertical verticalApproximation : S → V)
    (atlasHigh nativeHigh nativeLow atlasLow integral : S → ℝ)
    (nativeHorizontal atlasHorizontal integralHorizontal : H → ℝ)
    (nativeVertical atlasVertical integralVertical : V → ℝ)
    (columnHorizontal columnVertical : S → ℝ)
    (cH cV cK : ℝ) (hcH : 0 ≤ cH) (hcV : 0 ≤ cV) (hcK : 0 ≤ cK)
    (zeroInput : ZeroOrderNormBounds nativeLow atlasLow integral)
    (zeroHorizontal : ZeroOrderNormBounds nativeHorizontal atlasHorizontal integralHorizontal)
    (highComparison : ∃ a, 0 ≤ a ∧ ∀ w, atlasHigh w ≤ a * nativeHigh w)
    (verticalComparison : ∃ a, 0 ≤ a ∧ ∀ w, nativeVertical w ≤ a * atlasVertical w)
    (graphNonneg : ∀ w, 0 ≤ integral w ∧ 0 ≤ integralHorizontal (horizontal w) ∧
      0 ≤ integralVertical (vertical w))
    (hcolumn : ∀ w, nativeHigh w ≤ cK * (nativeLow w + columnHorizontal w + columnVertical w))
    (hh : ∀ w, columnHorizontal w = nativeHorizontal (horizontalApproximation w))
    (hv : ∀ w, columnVertical w = nativeVertical (verticalApproximation w))
    (htriangle : ∀ w, atlasHorizontal (horizontalApproximation w) ≤
      atlasHorizontal (horizontal w) + atlasHorizontal (horizontal w - horizontalApproximation w))
    (hHorizontalError : ∀ w, atlasHorizontal (horizontal w - horizontalApproximation w) ≤
      cH * (integral w + integralVertical (vertical w)))
    (hVerticalError : ∀ w, atlasVertical (verticalApproximation w) ≤
      cV * (integral w + integralVertical (vertical w))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, atlasHigh w ≤
      C * (integral w + integralHorizontal (horizontal w) + integralVertical (vertical w)) := by
  obtain ⟨a₁, ha₁, hhigh⟩ := highComparison
  obtain ⟨d₀, hd₀, hvert⟩ := verticalComparison
  let a₀ := zeroInput.atlasFactor
  let mi := zeroInput.integralFactor
  let b₀ := zeroHorizontal.atlasFactor
  let mh := zeroHorizontal.integralFactor
  have ha₀ := zeroInput.atlasFactor_nonneg
  have hmi := zeroInput.integralFactor_pos.le
  have hb₀ := zeroHorizontal.atlasFactor_nonneg
  have hmh := zeroHorizontal.integralFactor_pos.le
  have htotal : 0 ≤ a₀ * mi + b₀ * (mh + cH) + d₀ * cV := add_nonneg
    (add_nonneg (mul_nonneg ha₀ hmi) (mul_nonneg hb₀ (add_nonneg hmh hcH))) (mul_nonneg hd₀ hcV)
  refine ⟨a₁ * cK * (a₀ * mi + b₀ * (mh + cH) + d₀ * cV),
    mul_nonneg (mul_nonneg ha₁ hcK) htotal, fun w ↦ ?_⟩
  obtain ⟨hx, hy, hz⟩ := graphNonneg w
  exact forward_graph_norm_arithmetic a₁ a₀ b₀ d₀ mi mh cH cV cK hx hy hz
    ha₁ ha₀ hb₀ hd₀ hmi hmh hcH hcV hcK (hhigh w) (hcolumn w)
    (zeroInput.native_le_atlas w) (zeroInput.atlas_le_integral w)
    ((hh w).trans_le (zeroHorizontal.native_le_atlas (horizontalApproximation w)))
    ((hv w).trans_le (hvert (verticalApproximation w))) (htriangle w)
    (zeroHorizontal.atlas_le_integral (horizontal w)) (hHorizontalError w) (hVerticalError w)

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
  (F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
  [T2Space B]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))

local notation "D" => AssociatedEquivariantFiber (E := F.Fiber) S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable (F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F'.Fiber)
  (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) 𝓘(ℝ, OrthogonalGroupModel r))

local notation "D'" => AssociatedEquivariantFiber (E := F'.Fiber) S.toIsPrincipalBundle σ'
local notation "Tv" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "Yc" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))

variable [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable {a' : ℕ}
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "T'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z

variable [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

/-- The chart realizations and native models entering the forward graph norm estimate. -/
def HasForwardJointReverseBoundOfCharts {m inputRank horizontalRank verticalRank : ℕ}
    {Base HOuter HInner VOuter VInner : Type*}
    [Fintype HOuter] [Fintype HInner] [Fintype VOuter] [Fintype VInner]
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Base]
    [IsManifold (𝓡 m) ∞ Base] [T2Space Base] [SecondCountableTopology Base]
    [CompactSpace Base] [MeasurableSpace Base] [BorelSpace Base]
    {Source Target Vertical : Base → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [∀ z, AddCommGroup (Vertical z)] [∀ z, Module ℂ (Vertical z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    [TopologicalSpace (TotalSpace Unit Vertical)]
    (AT : SmoothComplexBundleAtlas (n := m) Source)
    (ATv : SmoothComplexBundleAtlas (n := m) Vertical)
    (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (H : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (V : AT.smoothSections →ₗ[ℂ] ATv.smoothSections)
    (localizeH : HOuter → HInner → AT.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin inputRank))
    (extendH : HOuter → HInner →
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin horizontalRank)) → ∀ z, Target z)
    (localizeV : VOuter → VInner → AT.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin inputRank))
    (extendV : VOuter → VInner → 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin verticalRank)) →
      ∀ z, Vertical z)
    (symbolH : HOuter → HInner → ℝ → SymbolFunction m inputRank horizontalRank)
    (symbolV : VOuter → VInner → ℝ → SymbolFunction m inputRank verticalRank) : Prop :=
  ∀ (I : HOuter → HInner → AT.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin inputRank)))
    (O : HOuter → HInner →
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin horizontalRank)) →ₗ[ℂ] AT'.smoothSections),
    (∀ k j w z, I k j w z = localizeH k j w z) →
    (∀ k j v z, (O k j v).val z = extendH k j v z) →
    ∀ (Iv : VOuter → VInner → AT.smoothSections →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin inputRank)))
      (Ov : VOuter → VInner →
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin verticalRank)) →ₗ[ℂ] ATv.smoothSections),
      (∀ k j w z, Iv k j w z = localizeV k j w z) →
      (∀ k j u z, (Ov k j u).val z = extendV k j u z) →
      ∀ (Li : AtlasBundlePresentation AT) (_Lv : AtlasBundlePresentation ATv)
        (_Lh : AtlasBundlePresentation AT')
        (l : ContinuousHermitianMetric Source) (_hl : AT.IsSmoothHermitianMetric l)
        (lv : ContinuousHermitianMetric Vertical) (_hlv : ATv.IsSmoothHermitianMetric lv)
        (lh : ContinuousHermitianMetric Target) (_hlh : AT'.IsSmoothHermitianMetric lh)
        (AS BS : Fin 2 → SmoothFiniteComplexBundle (n := m) Base)
        (kI : SmoothHermitianMetric (n := m) (r := (AS 0).rank) (AS 0).Fiber)
        (kV : SmoothHermitianMetric (n := m) (r := (BS 1).rank) (BS 1).Fiber)
        (kH : SmoothHermitianMetric (n := m) (r := (BS 0).rank) (BS 0).Fiber)
        (η : Measure Base) [IsSmoothPositiveMeasure (n := m) η],
        letI := modelTopology (EuclideanSpace ℂ (Fin (AS 0).rank)) (AS 0).Fiber
        letI := modelTopology (EuclideanSpace ℂ (Fin (BS 1).rank)) (BS 1).Fiber
        letI := modelTopology (EuclideanSpace ℂ (Fin (BS 0).rank)) (BS 0).Fiber
        ∀ (eI : Iso Source (AS 0).Fiber)
          (heI : IsSmoothAtlasToNative AT (AS 0) eI)
          (hiI : IsSmoothAtlasFromNative AT (AS 0) eI)
          (eV : Iso Vertical (BS 1).Fiber)
          (heV : IsSmoothAtlasToNative ATv (BS 1) eV)
          (hiV : IsSmoothAtlasFromNative ATv (BS 1) eV)
          (eH : Iso Target (BS 0).Fiber)
          (heH : IsSmoothAtlasToNative AT' (BS 0) eH)
          (hiH : IsSmoothAtlasFromNative AT' (BS 0) eH),
          (∀ z v w, kI.pairing z (eI.linearEquiv z v) (eI.linearEquiv z w) =
            (l.toCore z).inner v w) →
          (∀ z v w, kV.pairing z (eV.linearEquiv z v) (eV.linearEquiv z w) =
            (lv.toCore z).inner v w) →
          (∀ z v w, kH.pairing z (eH.linearEquiv z v) (eH.linearEquiv z w) =
            (lh.toCore z).inner v w) →
          let SI := (atlasSmoothSectionEquiv AT
            (nativeSmoothComplexBundleAtlas (n := m) (r := (AS 0).rank) (AS 0).Fiber)
            eI heI hiI).trans (nativeSmoothSectionLinearEquiv (AS 0).Fiber)
          let SV := (atlasSmoothSectionEquiv ATv
            (nativeSmoothComplexBundleAtlas (n := m) (r := (BS 1).rank) (BS 1).Fiber)
            eV heV hiV).trans (nativeSmoothSectionLinearEquiv (BS 1).Fiber)
          let SH := (atlasSmoothSectionEquiv AT'
            (nativeSmoothComplexBundleAtlas (n := m) (r := (BS 0).rank) (BS 0).Fiber)
            eH heH hiH).trans (nativeSmoothSectionLinearEquiv (BS 0).Fiber)
          let i := (kI.smoothToL2 η).comp SI.toLinearMap
          let iv := (kV.smoothToL2 η).comp SV.toLinearMap
          let ih := (kH.smoothToL2 η).comp SH.toLinearMap
          ∀ (ε : ℝ), 0 < ε →
            ∀ (Uh : HOuter → HInner →
                𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin inputRank)) →L[ℂ]
                  𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin horizontalRank)))
              (Uv : VOuter → VInner →
                𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin inputRank)) →L[ℂ]
                  𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin verticalRank))),
              (∀ k j u z, Uh k j u z = quantize
                (symbolH k j ε) u z) →
              (∀ k j u z, Uv k j u z = quantize
                (symbolV k j ε) u z) →
              ∀ (NE NO : SmoothFiniteComplexBundle (n := m) Base)
                (es : ∀ x, ((AS 0).Fiber x × (AS 1).Fiber x) ≃ₗ[ℂ] NE.Fiber x)
                (fs : ∀ x, ((BS 0).Fiber x × (BS 1).Fiber x) ≃ₗ[ℂ] NO.Fiber x)
                (hes₀ : IsSmoothBundleMap (n := m) (r := (AS 0).rank) (q := NE.rank)
                  (fun x ↦ (es x).toLinearMap.comp
                    (LinearMap.inl ℂ ((AS 0).Fiber x) ((AS 1).Fiber x))))
                (hes₁ : IsSmoothBundleMap (n := m) (r := (AS 1).rank) (q := NE.rank)
                  (fun x ↦ (es x).toLinearMap.comp
                    (LinearMap.inr ℂ ((AS 0).Fiber x) ((AS 1).Fiber x))))
                (hfs₀ : IsSmoothBundleMap (n := m) (r := (BS 0).rank) (q := NO.rank)
                  (fun x ↦ (fs x).toLinearMap.comp
                    (LinearMap.inl ℂ ((BS 0).Fiber x) ((BS 1).Fiber x))))
                (hfs₁ : IsSmoothBundleMap (n := m) (r := (BS 1).rank) (q := NO.rank)
                  (fun x ↦ (fs x).toLinearMap.comp
                    (LinearMap.inr ℂ ((BS 0).Fiber x) ((BS 1).Fiber x))))
                (Un : PseudodifferentialOperator (n := m) (r := (AS 0).rank)
                  (q := (BS 0).rank)
                  (AS 0).Fiber (BS 0).Fiber η 1)
                (Vn : PseudodifferentialOperator (n := m) (r := (AS 0).rank)
                  (q := (BS 1).rank)
                  (AS 0).Fiber (BS 1).Fiber η 1)
                (Wn : PseudodifferentialOperator (n := m) (r := (AS 1).rank)
                  (q := (BS 0).rank)
                  (AS 1).Fiber (BS 0).Fiber η 1)
                (Zn : PseudodifferentialOperator (n := m) (r := (AS 1).rank)
                  (q := (BS 1).rank)
                  (AS 1).Fiber (BS 1).Fiber η 1)
                (_DP : (i : Fin 2) → SmoothBundlePresentation (n := m)
                  (r := (AS i).rank) (AS i).Fiber)
                (_HP : (j : Fin 2) → SmoothBundlePresentation (n := m)
                  (r := (BS j).rank) (BS j).Fiber)
                (_SE : SmoothBundlePresentation (n := m) (r := NE.rank) NE.Fiber)
                (_SO : SmoothBundlePresentation (n := m) (r := NO.rank) NO.Fiber)
                (K : PseudodifferentialOperator (n := m) (r := NE.rank) (q := NO.rank)
                  NE.Fiber NO.Fiber η 1) (_hKell : K.IsElliptic),
                let Φ := smoothSectionSumEquiv es hes₀ hes₁
                let Ψ := smoothSectionSumEquiv fs hfs₀ hfs₁
                (∀ u v, K.toLinearMap (Φ (u, v)) = Ψ
                  (Un.toLinearMap u - Wn.toLinearMap v,
                    Vn.toLinearMap u + Zn.toLinearMap v)) →
                (∀ w, Un.toLinearMap (SI w) = SH (∑ k, ∑ j, O k j (Uh k j (I k j w)))) →
                (∀ w, Vn.toLinearMap (SI w) = SV (∑ k, ∑ j, Ov k j (Uv k j (Iv k j w)))) →
                ∃ C : ℝ, 0 ≤ C ∧ ∀ w : AT.smoothSections,
                  ‖Li.smoothToSobolev 1 w‖ ≤ C *
                    (‖i w‖ + ‖ih (H w)‖ + ‖iv (V w)‖)

private theorem HasForwardJointReverseBoundOfCharts.of_metric_bounds
    {m inputRank horizontalRank verticalRank : ℕ}
    {Base HOuter HInner VOuter VInner : Type*}
    [Fintype HOuter] [Fintype HInner] [Fintype VOuter] [Fintype VInner]
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Base]
    [IsManifold (𝓡 m) ∞ Base] [T2Space Base] [SecondCountableTopology Base]
    [CompactSpace Base] [MeasurableSpace Base] [BorelSpace Base]
    {Source Target Vertical : Base → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [∀ z, AddCommGroup (Vertical z)] [∀ z, Module ℂ (Vertical z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    [TopologicalSpace (TotalSpace Unit Vertical)]
    (AT : SmoothComplexBundleAtlas (n := m) Source)
    (ATv : SmoothComplexBundleAtlas (n := m) Vertical)
    (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (H : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (V : AT.smoothSections →ₗ[ℂ] ATv.smoothSections)
    (localizeH : HOuter → HInner → AT.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin inputRank))
    (extendH : HOuter → HInner →
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin horizontalRank)) → ∀ z, Target z)
    (localizeV : VOuter → VInner → AT.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin inputRank))
    (extendV : VOuter → VInner → 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin verticalRank)) →
      ∀ z, Vertical z)
    (symbolH : HOuter → HInner → ℝ → SymbolFunction m inputRank horizontalRank)
    (symbolV : VOuter → VInner → ℝ → SymbolFunction m inputRank verticalRank)
    (hHdata : HasNativeHorizontalCutoffMetricBound AT ATv AT' V H localizeH extendH symbolH)
    (hVdata :
      ∀ (I : VOuter → VInner → AT.smoothSections →ₗ[ℂ]
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin inputRank)))
        (O : VOuter → VInner →
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin verticalRank)) →ₗ[ℂ]
            ATv.smoothSections),
        (∀ k j w z, I k j w z = localizeV k j w z) →
        (∀ k j v z, (O k j v).val z = extendV k j v z) →
        ∀ (_Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation ATv)
          (l : ContinuousHermitianMetric Source) (_hl : AT.IsSmoothHermitianMetric l)
          (l' : ContinuousHermitianMetric Vertical) (_hl' : ATv.IsSmoothHermitianMetric l'),
          HasNativeAtlasL2Estimate AT ATv l l' (fun inclusion inclusion' ↦
            ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
              ∀ U : VOuter → VInner →
                  𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin inputRank)) →L[ℂ]
                    𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin verticalRank)),
                (∀ k j v z, U k j v z = quantize (symbolV k j ε) v z) →
                ∀ w : AT.smoothSections,
                  ‖Lo.smoothToSobolev 0 (∑ k, ∑ j, O k j (U k j (I k j w)))‖ ≤
                    C * (‖inclusion w‖ + ‖inclusion' (V w)‖))) :
    HasForwardJointReverseBoundOfCharts AT ATv AT' H V localizeH extendH localizeV extendV symbolH
      symbolV := by
  delta HasForwardJointReverseBoundOfCharts
  intro I O hI hO Iv Ov hIv hOv
    Li Lv Lh l hl lv hlv lh hlh AS BS kI kV kH η hη
  let := modelTopology (EuclideanSpace ℂ (Fin (AS 0).rank)) (AS 0).Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin (BS 1).rank)) (BS 1).Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin (BS 0).rank)) (BS 0).Fiber
  intro eI heI hiI eV heV hiV eH heH hiH hpI hpV hpH SI SV SH i iv ih ε hε
    Uh Uv hUh hUv NE NO es fs hes₀ hes₁ hfs₀ hfs₁ Un Vn Wn Zn DP HP SE SO K hKell
    Φ Ψ hK hUn hVn
  have hHmetric := hHdata I O hI hO Li Lv Lh l hl lv hlv
    (AS 0) (BS 1) kI kV η eI heI hiI eV heV hiV hpI hpV ε hε
  have hVmetric := hVdata Iv Ov hIv hOv Li Lv l hl lv hlv
    (AS 0) (BS 1) kI kV η eI heI hiI eV heV hiV hpI hpV ε hε
  let cH : ℝ := hHmetric.choose
  let cV : ℝ := hVmetric.choose
  have hcH := hHmetric.choose_spec.1
  have hcV := hVmetric.choose_spec.1
  have hHorizontalError := hHmetric.choose_spec.2 Uh hUh
  have hVerticalError := hVmetric.choose_spec.2 Uv hUv
  have hcolumnData := graded_left_column_elliptic_bound NE NO AS BS es fs
    hes₀ hes₁ hfs₀ hfs₁ Un Vn Wn Zn DP HP SE SO K hKell hK
  let cK : ℝ := hcolumnData.choose
  have hcK := hcolumnData.choose_spec.1
  have hcolumn := hcolumnData.choose_spec.2
  -- The same native section comparisons give both directions of the Sobolev estimates.
  have hIsoI₁ := exists_atlasNativeSection_sobolev_comparison AT (AS 0) eI heI hiI Li (DP 0) 1
  let zeroInput := Classical.choice (exists_atlasNativeSection_zeroNorm_comparison
    AT (AS 0) eI heI hiI Li (DP 0) l hl kI η hpI)
  let zeroHorizontal := Classical.choice (exists_atlasNativeSection_zeroNorm_comparison
    AT' (BS 0) eH heH hiH Lh (HP 0) lh hlh kH η hpH)
  have hIsoV₀ := exists_atlasNativeSection_sobolev_comparison ATv (BS 1) eV heV hiV Lv (HP 1) 0
  let hr (w : AT.smoothSections) := ∑ k, ∑ j, O k j (Uh k j (I k j w))
  let vr (w : AT.smoothSections) := ∑ k, ∑ j, Ov k j (Uv k j (Iv k j w))
  exact exists_forward_graph_bound_of_chart_norms H hr V vr
    (fun w ↦ ‖Li.smoothToSobolev 1 w‖) (fun w ↦ ‖(DP 0).smoothToSobolev 1 (SI w)‖)
    (fun w ↦ ‖(DP 0).smoothToSobolev 0 (SI w)‖) (fun w ↦ ‖Li.smoothToSobolev 0 w‖)
    (fun w ↦ ‖i w‖) (fun w ↦ ‖(HP 0).smoothToSobolev 0 (SH w)‖)
    (fun w ↦ ‖Lh.smoothToSobolev 0 w‖) (fun w ↦ ‖ih w‖)
    (fun w ↦ ‖(HP 1).smoothToSobolev 0 (SV w)‖) (fun w ↦ ‖Lv.smoothToSobolev 0 w‖) (fun w ↦ ‖iv w‖)
    (fun w ↦ ‖(HP 0).smoothToSobolev 0 (Un.toLinearMap (SI w))‖)
    (fun w ↦ ‖(HP 1).smoothToSobolev 0 (Vn.toLinearMap (SI w))‖)
    cH cV cK hcH hcV hcK zeroInput zeroHorizontal
    ⟨hIsoI₁.choose, hIsoI₁.choose_spec.1, fun w ↦ (hIsoI₁.choose_spec.2 w).2⟩
    ⟨hIsoV₀.choose, hIsoV₀.choose_spec.1, fun w ↦ (hIsoV₀.choose_spec.2 w).1⟩
    (fun w ↦ ⟨norm_nonneg (i w), norm_nonneg (ih (H w)), norm_nonneg (iv (V w))⟩)
    (fun w ↦ hcolumn (SI w))
    (fun w ↦ congrArg (fun u ↦ ‖(HP 0).smoothToSobolev 0 u‖) (hUn w))
    (fun w ↦ congrArg (fun u ↦ ‖(HP 1).smoothToSobolev 0 u‖) (hVn w))
    (fun w ↦ norm_linearMap_le_of_subtraction (Lh.smoothToSobolev 0) (hr w) (H w))
    hHorizontalError hVerticalError

/-- The exact horizontal and vertical chart maps used to control the forward joint graph. -/
def HasAssociatedForwardJointReverseBound
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (J : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (Co : ∀ k : Fin L.size, BundleChartCutoff (r := a') E' (L.piece k).chart)
    (hCo : ∀ k, (L.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (L.center k)).baseSet)
    (κ : Fin L.size → Fin J.size → Yc → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hκK : ∀ k j, HasCompactSupport (κ k j))
    (hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (J.frame j).baseSet)
    (N₀ : ℕ) (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (bv : Fin Jbase.size → B)
    (hJbase : ∀ k, tsupport (Jbase.cutoff k) ⊆ (S.trivialization (bv k)).baseSet)
    (Cov : ∀ k : Fin Jbase.size, Fin N₀ → BundleChartCutoff (r := a) E (Jbase.chart k))
    (hCov : ∀ k j, (Jbase.chart k).symm '' tsupport (Cov k j).cutoff ⊆
      (S.trivialization (bv k)).baseSet)
    (Ls : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      Fin N₀ → AtlasPseudodifferentialPiece
        (nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber) 1)
    (Kov : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      Fin Jbase.size → ∀ j : Fin N₀,
        AtlasChartCutoff (nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber)
          (Ls j).chart) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    let hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit Tv) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    let ATv := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
    let AT' := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
    let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' QA hQA
    let J₀ := J.toAtlasBundlePresentation
    let Kout (k : Fin L.size) (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
      ⟨J₀.frameIndex j, κ k j, hκ k j, hκK k j, hκsupport k j⟩
    let Din (k : Fin L.size) (j : Fin J.size) :=
      associatedSphereTensorChartCutoff S E A σ hA (L.center k) (L.piece k).chart
        (L.piece k).input (fun _ ⟨x, hx, hxy⟩ ↦
          L.piece_support k ⟨x, Or.inr hx, hxy⟩) (J.chart j) (J₀.chartCutoff j)
    let Dout (k : Fin L.size) (j : Fin J.size) :=
      associatedSphereTensorChartCutoff S E' A σ hA (L.center k) (L.piece k).chart
        (Co k) (hCo k) (J.chart j) (Kout k j)
    let α (k : Fin L.size) :=
      zeroExtendedSymbol Set.univ (L.piece k).output.cutoff (L.piece k).symbol
    let Dinv (k : Fin Jbase.size) (j : Fin N₀) :=
      associatedSphereTensorChartCutoff S E A σ hA (bv k) (Jbase.chart k) (Jbase.chartCutoff E k)
        (fun _ hx ↦ hJbase k (Jbase.chartCutoff_support_subset E k hx)) (Ls j).chart (Ls j).input
    let Doutv (k : Fin Jbase.size) (j : Fin N₀) :=
      associatedSphereTensorChartCutoff S E A' σ' hA' (bv k) (Jbase.chart k) (Cov k j)
        (hCov k j) (Ls j).chart (Kov k j)
    let β (j : Fin N₀) : SymbolFunction r (F.rank * a) (F'.rank * a) :=
      fun y η ↦ tensorIdentitySymbolMap F.rank F'.rank a
        (zeroExtendedSymbol Set.univ (Ls j).output.cutoff (Ls j).symbol y η)
    HasForwardJointReverseBoundOfCharts AT ATv AT' (L.horizontalLift S E A σ E' hA) V
      (fun k j ↦ (Din k j).localizedFunction) (fun k j ↦ (Dout k j).extendedFunction)
      (fun k j ↦ (Dinv k j).localizedFunction) (fun k j ↦ (Doutv k j).extendedFunction)
      (fun k j ε x ξ ↦ tensorIdentitySymbolMap a a' F.rank
        (productCutoffSymbol (α k) (κ k j) ε x ξ))
      (fun k j ε ↦ rightProductCutoffSymbol (n := n) (m := r) (r := a)
        (s := F.rank) (t := F'.rank) (β j) (Cov k j).cutoff ε)

/-- The specified elliptic graded first column controls the original forward metric joint graph. -/
theorem associated_forward_joint_reverse_bound
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (kFiber : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (kFiber' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') (hQell : Q.IsElliptic)
    (N' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (J : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (Co : ∀ k : Fin L.size, BundleChartCutoff (r := a') E' (L.piece k).chart)
    (hCoFrame : ∀ k, (Co k).frame = (L.piece k).output.frame)
    (hCo : ∀ k, (L.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (L.center k)).baseSet)
    (hCoOne : ∀ k x, x ∈ tsupport (L.piece k).output.cutoff → (Co k).cutoff x = 1)
    (κ : Fin L.size → Fin J.size → Yc → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hκK : ∀ k j, HasCompactSupport (κ k j))
    (hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (J.frame j).baseSet)
    (hκone : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ k j y, y ∈ tsupport (J.toAtlasBundlePresentation.chartCutoff j).cutoff →
        κ k j y = 1)
    (N₀ : ℕ) (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (bv : Fin Jbase.size → B)
    (hJbase : ∀ k, tsupport (Jbase.cutoff k) ⊆ (S.trivialization (bv k)).baseSet)
    (Cov : ∀ k : Fin Jbase.size, Fin N₀ → BundleChartCutoff (r := a) E (Jbase.chart k))
    (hCov : ∀ k j, (Jbase.chart k).symm '' tsupport (Cov k j).cutoff ⊆
      (S.trivialization (bv k)).baseSet)
    (Ls : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      Fin N₀ → AtlasPseudodifferentialPiece
        (nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber) 1)
    (Kov : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      Fin Jbase.size → ∀ j : Fin N₀,
        AtlasChartCutoff (nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber)
          (Ls j).chart) :
    HasAssociatedForwardJointReverseBound S E F σ hσ F' σ' hσ' E' ν Q hQ
      L J Co hCo κ hκ hκK hκsupport N₀ Jbase bv hJbase Cov hCov Ls Kov := by
  delta HasAssociatedForwardJointReverseBound
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  have hHdata := horizontal_reverse_low_cone_global_metric_bound
    (n := n) (r := r) (a := a) (a' := a') (P := P) (B := B)
    (projection := projection) S E F σ hσ F' σ' hσ' E'
    ν kFiber kFiber' Q hQ hQell N' L J Co hCoFrame hCo hCoOne κ hκ hκK hκsupport hκone
  have hVdata := vertical_regularization_global_metric_bound
    (n := n) (r := r) (a := a) (P := P) (B := B) (projection := projection)
    S E F σ hσ F' σ' hσ' ν kFiber kFiber' Q hQ hQell N'
    N₀ Jbase bv hJbase Cov hCov J Ls Kov
  intro A A' hA hA' QA hQA
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit Tv) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro AT ATv AT' V J₀ Kout Din Dout α Dinv Doutv β
  apply HasForwardJointReverseBoundOfCharts.of_metric_bounds
  · exact hHdata
  · exact hVdata

end AtiyahSinger
