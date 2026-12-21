/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module


public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalExtension
public import LeanPool.AtiyahSinger.Analysis.AtlasProductCutoffApproximation
public import LeanPool.AtiyahSinger.Geometry.AtlasPresentationChartCutoff

/-!
# Controlled approximation of a local horizontal lift

Public module ID: M0159.

A fixed sphere presentation and fixed input/output maps are used for every
positive product-frequency cutoff. The unregularized outputs reconstruct
the local horizontal lift through the finite sphere partition. Their finite
sum converges in the supplied H¹-to-H⁰ norm with a common linear error bound.
The Schwartz regularization maps are explicit inputs, and the conclusion
extends their sum through the same fixed localization.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

private theorem sum_bounded_realizations
    {Index Source Target Sections : Type*} [Fintype Index]
    [NormedAddCommGroup Source] [NormedSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    [AddCommGroup Sections] [Module ℂ Sections]
    (R : Index → Source →L[ℂ] Target) (sobolev : Sections →ₗ[ℂ] Target)
    (u : Source) (v : Index → Sections) (w : Sections)
    (hR : ∀ j, R j u = sobolev (v j)) (hsum : (∑ j, v j) = w) :
    (∑ j, R j) u = sobolev w := by
  rw [← hsum, map_sum, sum_apply]
  exact Finset.sum_congr rfl (fun j _ ↦ hR j)

private theorem sum_bounded_quantizations
    {Index Source Target Sections Point : Type*} [Fintype Index]
    {Coordinate Value : Index → Type*}
    [NormedAddCommGroup Source] [NormedSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    [AddCommGroup Sections] [Module ℂ Sections]
    (R : Index → Source →L[ℂ] Target) (sobolev : Sections →ₗ[ℂ] Target) (u : Source)
    (eval : ∀ j, Coordinate j → Point → Value j) (eval_injective : ∀ j, Function.Injective (eval j))
    (quantized : ∀ j, Point → Value j) (extend : ∀ j, Coordinate j → Sections) (w : Sections)
    (localRealization : ∀ j, ∃ v,
      (∀ x, quantized j x = eval j v x) ∧ R j u = sobolev (extend j v))
    (reconstruction : ∃ v : ∀ j, Coordinate j,
      (∀ j x, quantized j x = eval j (v j) x) ∧ ∑ j, extend j (v j) = w) :
    (∑ j, R j) u = sobolev w := by
  obtain ⟨v, hv, hsum⟩ := reconstruction
  apply sum_bounded_realizations R sobolev u (fun j ↦ extend j (v j)) w ?_ hsum
  intro j
  obtain ⟨g, hg, hRg⟩ := localRealization j
  have heq := eval_injective j (funext fun x ↦ (hg x).symm.trans (hv j x))
  exact hRg.trans (congrArg (fun f ↦ sobolev (extend j f)) heq)

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

/-- A bounded operator in the two given Sobolev models agrees on every smooth input. -/
def RealizesSmoothOperator {Source Target SourceModel TargetModel : Type*}
    (source : Source → SourceModel) (target : Target → TargetModel)
    (bounded : SourceModel → TargetModel) (smooth : Source → Target) : Prop :=
  ∀ w, bounded (source w) = target (smooth w)

/-- A bounded realization of the prescribed smooth operator with the given norm error. -/
def HasSmoothOperatorApproximation {Source Target SourceModel TargetModel : Type*}
    [NormedAddCommGroup SourceModel] [NormedSpace ℂ SourceModel]
    [NormedAddCommGroup TargetModel] [NormedSpace ℂ TargetModel]
    (source : Source → SourceModel) (target : Target → TargetModel)
    (reference : SourceModel →L[ℂ] TargetModel) (smooth : Source → Target) (error : ℝ) : Prop :=
  ∃ approximate : SourceModel →L[ℂ] TargetModel,
    RealizesSmoothOperator source target approximate smooth ∧ ‖approximate - reference‖ ≤ error

/-- A bounded realization and a uniform linear estimate for the specified approximants. -/
def HasUniformSmoothOperatorApproximation {Source Target SourceModel TargetModel Operators : Type*}
    [NormedAddCommGroup SourceModel] [NormedSpace ℂ SourceModel]
    [NormedAddCommGroup TargetModel] [NormedSpace ℂ TargetModel]
    (source : Source → SourceModel) (target : Target → TargetModel) (smooth : Source → Target)
    (represents : ℝ → Operators → Prop) (approximate : Operators → Source → Target) : Prop :=
  ∃ reference : SourceModel →L[ℂ] TargetModel,
    RealizesSmoothOperator source target reference smooth ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ U, represents ε U →
        HasSmoothOperatorApproximation source target reference (approximate U) (C * ε)

private theorem HasUniformSmoothOperatorApproximation.of_representation_implication
    {Source Target SourceModel TargetModel Operators : Type*}
    [NormedAddCommGroup SourceModel] [NormedSpace ℂ SourceModel]
    [NormedAddCommGroup TargetModel] [NormedSpace ℂ TargetModel]
    {includeInput : Source → SourceModel} {includeOutput : Target → TargetModel}
    {lift : Source → Target} {represents represents' : ℝ → Operators → Prop}
    {applyCutoff : Operators → Source → Target}
    (h : HasUniformSmoothOperatorApproximation includeInput includeOutput lift
      represents applyCutoff)
    (implication : ∀ ε U, represents' ε U → represents ε U) :
    HasUniformSmoothOperatorApproximation includeInput includeOutput lift
      represents' applyCutoff := by
  obtain ⟨R, hR, C, hC, approximate⟩ := h
  exact ⟨R, hR, C, hC,
    fun ε hε hε₁ U hU ↦ approximate ε hε hε₁ U (implication ε U hU)⟩

private theorem uniform_approximation_of_finite_realizations
    {Index Source Target SourceModel TargetModel Point : Type*} [Fintype Index]
    {Coordinate Value Cutoff : Index → Type*}
    [AddCommGroup Target] [Module ℂ Target]
    [NormedAddCommGroup SourceModel] [NormedSpace ℂ SourceModel]
    [NormedAddCommGroup TargetModel] [NormedSpace ℂ TargetModel]
    (includeInput : Source → SourceModel) (includeOutput : Target →ₗ[ℂ] TargetModel)
    (lift : Source → Target) (eval : ∀ j, Coordinate j → Point → Value j)
    (eval_injective : ∀ j, Function.Injective (eval j))
    (quantized : ∀ j, Source → Point → Value j) (extend : ∀ j, Coordinate j → Target)
    (applyCutoff : ∀ j, Cutoff j → Source → Coordinate j)
    (represents : ∀ j, ℝ → Cutoff j → Prop)
    (R : Index → SourceModel →L[ℂ] TargetModel) (C : Index → ℝ) (hC : ∀ j, 0 ≤ C j)
    (realizesLimit : ∀ j w, ∃ v,
      (∀ x, quantized j w x = eval j v x) ∧ R j (includeInput w) = includeOutput (extend j v))
    (realizesCutoff : ∀ j ε, 0 < ε → ε ≤ 1 → ∀ U, represents j ε U →
      ∃ Rε : SourceModel →L[ℂ] TargetModel,
        (∀ w, Rε (includeInput w) = includeOutput (extend j (applyCutoff j U w))) ∧
          ‖Rε - R j‖ ≤ C j * ε)
    (reconstruction : ∀ w, ∃ v : ∀ j, Coordinate j,
      (∀ j x, quantized j w x = eval j (v j) x) ∧ ∑ j, extend j (v j) = lift w) :
    HasUniformSmoothOperatorApproximation includeInput includeOutput lift
      (fun ε (U : ∀ j, Cutoff j) ↦ ∀ j, represents j ε (U j))
      (fun U w ↦ ∑ j, extend j (applyCutoff j (U j) w)) := by
  refine ⟨∑ j, R j, ?_, ∑ j, C j, Finset.sum_nonneg (fun j _ ↦ hC j), ?_⟩
  · intro w
    exact sum_bounded_quantizations R includeOutput (includeInput w) eval eval_injective
      (fun j ↦ quantized j w) extend (lift w) (fun j ↦ realizesLimit j w) (reconstruction w)
  · intro ε hε hε1 U hU
    let positive (j : Index) := realizesCutoff j ε hε hε1 (U j) (hU j)
    let Rε (j : Index) := (positive j).choose
    refine ⟨∑ j, Rε j, ?_, ?_⟩
    · intro w
      exact sum_bounded_realizations Rε includeOutput (includeInput w)
        (fun j ↦ extend j (applyCutoff j (U j) w)) _ (fun j ↦ (positive j).choose_spec.1 w) rfl
    · calc
        ‖(∑ j, Rε j) - ∑ j, R j‖ = ‖∑ j, (Rε j - R j)‖ :=
          congrArg norm (Finset.sum_sub_distrib (s := Finset.univ) Rε R).symm
        _ ≤ ∑ j, ‖Rε j - R j‖ := norm_sum_le Finset.univ (fun j ↦ Rε j - R j)
        _ ≤ ∑ j, C j * ε := Finset.sum_le_sum (fun j _ ↦ (positive j).choose_spec.2)
        _ = (∑ j, C j) * ε := (Finset.sum_mul Finset.univ C ε).symm

private theorem uniform_approximation_of_product_quantizations
    {n m : ℕ} {Index Source Target SourceModel TargetModel : Type*} [Fintype Index]
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    [NormedAddCommGroup SourceModel] [NormedSpace ℂ SourceModel]
    [NormedAddCommGroup TargetModel] [NormedSpace ℂ TargetModel]
    {rankIn rankOut : Index → ℕ}
    (includeInput : Source → SourceModel) (includeOutput : Target →ₗ[ℂ] TargetModel)
    (lift : Source → Target) (symbol : ∀ j, SymbolFunction n (rankIn j) (rankOut j))
    (cutoff : Index → EuclideanSpace ℝ (Fin m) → ℝ) :
    let Domain := EuclideanSpace ℝ (Fin (n + m))
    let Input (j : Index) := 𝓢(Domain, EuclideanSpace ℂ (Fin (rankIn j)))
    let Output (j : Index) := 𝓢(Domain, EuclideanSpace ℂ (Fin (rankOut j)))
    let Cutoff (j : Index) := Input j →L[ℂ] Output j
    ∀ (I : ∀ j, Source →ₗ[ℂ] Input j) (O : ∀ j, Output j →ₗ[ℂ] Target),
      let quantized (j : Index) (w : Source) :=
        quantize (liftedProductSymbol (symbol j) (cutoff j)) (I j w)
      let represents (j : Index) (ε : ℝ) (U : Cutoff j) :=
        ∀ v z, quantize (productCutoffSymbol (symbol j) (cutoff j) ε) v z = U v z
      (∀ j, ProductCutoffRealization
        (fun R : SourceModel →L[ℂ] TargetModel ↦ ∀ w,
          ∃ v : Output j, (∀ z, quantized j w z = v z) ∧ R (includeInput w) = includeOutput (O j v))
        (represents j)
        (fun R U ↦ ∀ w, R (includeInput w) = includeOutput (O j (U (I j w))))) →
      (∀ w, ∃ v : ∀ j, Output j, (∀ j z, quantized j w z = v j z) ∧ ∑ j, O j (v j) = lift w) →
      HasUniformSmoothOperatorApproximation includeInput includeOutput lift
        (fun ε (U : ∀ j, Cutoff j) ↦ ∀ j, represents j ε (U j))
        (fun U w ↦ ∑ j, O j (U j (I j w))) := by
  intro Domain Input Output Cutoff I O quantized represents data reconstruction
  let evaluate (j : Index) (v : Output j) : Domain → EuclideanSpace ℂ (Fin (rankOut j)) := v
  have hEval (j : Index) : Function.Injective (evaluate j) :=
    fun _ _ h ↦ SchwartzMap.ext (congrFun h)
  exact uniform_approximation_of_finite_realizations includeInput includeOutput lift evaluate hEval
    quantized (fun j v ↦ O j v) (fun j U w ↦ U (I j w)) represents
    (fun j ↦ (data j).limit) (fun j ↦ (data j).multiplier) (fun j ↦ (data j).nonnegative)
    (fun j ↦ (data j).realizes_limit) (fun j ↦ (data j).approximates) reconstruction

private theorem uniform_approximation_of_atlas_product_cutoffs
    {n m : ℕ} {Index M : Type*} [Fintype Index] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + m))) M] [IsManifold (𝓡 (n + m)) ∞ M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := n + m) Source)
    (B : SmoothComplexBundleAtlas (n := n + m) Target)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (lift : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (c : Index → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + m))))
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas (𝓡 (n + m)) ∞ M)
    (Din : ∀ j, AtlasChartCutoff A (c j)) (Dout : ∀ j, AtlasChartCutoff B (c j))
    (symbol : ∀ j, SymbolFunction n (A.rank (Din j).frameIndex) (B.rank (Dout j).frameIndex))
    (hSymbol : ∀ j, IsSymbol Set.univ 1 (symbol j)) (hSymbolCompact : ∀ j,
      HasCompactSupport (symbol j))
    (cutoff : Index → EuclideanSpace ℝ (Fin m) → ℝ)
    (hCutoff : ∀ j, ContDiff ℝ ∞ (cutoff j)) (hCutoffCompact : ∀ j, HasCompactSupport (cutoff j)) :
    let Domain := EuclideanSpace ℝ (Fin (n + m))
    let Input (j : Index) := 𝓢(Domain, EuclideanSpace ℂ (Fin (A.rank (Din j).frameIndex)))
    let Output (j : Index) := 𝓢(Domain, EuclideanSpace ℂ (Fin (B.rank (Dout j).frameIndex)))
    let Cutoff (j : Index) := Input j →L[ℂ] Output j
    ∀ (I : ∀ j, A.smoothSections →ₗ[ℂ] Input j) (O : ∀ j, Output j →ₗ[ℂ] B.smoothSections),
      (∀ j u z, I j u z = (Din j).localizedFunction u z) →
      (∀ j v z, (O j v).val z = (Dout j).extendedFunction v z) →
      (∀ w, ∃ v : ∀ j, Output j,
        (∀ j z, quantize (liftedProductSymbol (symbol j) (cutoff j)) (I j w) z = v j z) ∧
          ∑ j, O j (v j) = lift w) →
      ∀ {represents : ℝ → ((j : Index) → Cutoff j) → Prop},
        (∀ ε U, represents ε U → ∀ j v z,
          quantize (productCutoffSymbol (symbol j) (cutoff j) ε) v z = U j v z) →
      HasUniformSmoothOperatorApproximation (Li.smoothToSobolev 1) (Lo.smoothToSobolev 0) lift
        represents (fun U w ↦ ∑ j, O j (U j (I j w))) := by
  classical
  intro _ _ _ _ I O hI hO reconstruction represents implication
  let data (j : Index) := Classical.choice (exists_atlas_productCutoff_sobolev_approximation
    A B (c j) (hc j) (Din j) (Dout j) (I j) (O j) (hI j) (hO j) (symbol j) (hSymbol j)
    (hSymbolCompact j) (cutoff j) (hCutoff j) (hCutoffCompact j) Li Lo)
  have assembled := uniform_approximation_of_product_quantizations (Li.smoothToSobolev 1)
    (Lo.smoothToSobolev 0) lift symbol cutoff I O data reconstruction
  exact assembled.of_representation_implication implication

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

variable [T2Space B]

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

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]


/-- The original horizontal lift has a joint finite-partition Sobolev approximation. -/
def HasAssociatedSphereTensorHorizontalSobolevApproximation
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (J : AtlasBundlePresentation A)
    (Co : BundleChartCutoff (r := a') E' L.chart)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκK : ∀ j, HasCompactSupport (κ j))
    (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet) : Prop :=
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let Kout (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
      ⟨J.frameIndex j, κ j, hκ j, hκK j, hκsupport j⟩
    let Din (j : Fin J.size) := associatedSphereTensorChartCutoff S E A σ hσ b
      L.chart L.input hinput (J.chart j) (J.chartCutoff j)
    let Dout (j : Fin J.size) := associatedSphereTensorChartCutoff S E' A σ hσ b
      L.chart Co hCo (J.chart j) (Kout j)
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    ∀ (I : ∀ j : Fin J.size, AT.smoothSections →ₗ[ℂ]
        𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank (J.frameIndex j)))))
      (O : ∀ j : Fin J.size,
        𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank (J.frameIndex j)))) →ₗ[ℂ] AT'.smoothSections),
      (∀ j w z, I j w z = (Din j).localizedFunction w z) →
      (∀ j v z, (O j v).val z = (Dout j).extendedFunction v z) →
      ∀ (Li : AtlasBundlePresentation (n := n + r) (M := Z) (E := T) AT)
        (Lo : AtlasBundlePresentation (n := n + r) (M := Z) (E := T') AT'),
        letI := Li.sobolevNormedAddCommGroup 1
        letI := Li.sobolevNormedSpace 1
        letI := Lo.sobolevNormedAddCommGroup 0
        letI := Lo.sobolevNormedSpace 0
        let Operators := ∀ j : Fin J.size,
          𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank (J.frameIndex j)))) →L[ℂ]
            𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank (J.frameIndex j))))
        HasUniformSmoothOperatorApproximation (Li.smoothToSobolev 1) (Lo.smoothToSobolev 0)
          (associatedSphereTensorLocalHorizontalLift (a := a)
            S E A σ E' L hσ b χ hχ hχsupport houtput)
          (fun ε (U : Operators) ↦ ∀ j v z, U j v z = quantize
            (fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
              (productCutoffSymbol α (κ j) ε x ξ)) v z)
          (fun U w ↦ ∑ j, O j (U j (I j w)))

omit [SecondCountableTopology Z] in
/-- One original sphere partition gives controlled approximation of the actual horizontal lift. -/
theorem exists_associatedSphereTensorLocalHorizontal_sobolev_approximation
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1)
    (J : AtlasBundlePresentation A)
    (Co : BundleChartCutoff (r := a') E' L.chart) (hCoFrame : Co.frame = L.output.frame)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (hCoOne : ∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1)
    (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκK : ∀ j, HasCompactSupport (κ j))
    (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (hκone : ∀ j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ j y = 1) :
    HasAssociatedSphereTensorHorizontalSobolevApproximation S E A σ E' L hσ b hinput houtput
      χ hχ hχsupport J Co hCo κ hκ hκK hκsupport := by
  unfold HasAssociatedSphereTensorHorizontalSobolevApproximation
  classical
  intro AT AT' Kout Din Dout α I O hI hO Li Lo
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace e.symm Z
  let := isManifold_linearModelChartedSpace e.symm Z
  let := Li.sobolevNormedAddCommGroup 1
  let := Li.sobolevNormedSpace 1
  let := Lo.sobolevNormedAddCommGroup 0
  let := Lo.sobolevNormedSpace 0
  let CP (j : Fin J.size) : OpenPartialHomeomorph Z XY :=
    associatedSphereProductChart S b L.chart (J.chart j)
  let hα := isSymbol_zeroExtendedSymbol Set.univ isOpen_univ 1 L.output.cutoff
    L.output.smooth_cutoff L.output.compact_support (Set.subset_univ _) L.symbol L.isSymbol
  let β (j : Fin J.size) : SymbolFunction n (a * A.rank (J.frameIndex j))
      (a' * A.rank (J.frameIndex j)) :=
    fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j)) (α x ξ)
  have hβ (j : Fin J.size) : IsSymbol Set.univ 1 (β j) :=
    isSymbol_continuousLinearMap 1 α hα
      ((tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))).restrictScalars ℝ)
  have hβK (j : Fin J.size) : HasCompactSupport (β j) :=
    hasCompactSupport_tensorIdentitySymbolMap (A.rank (J.frameIndex j)) α
      (hasCompactSupport_zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
        L.output.compact_support)
  have hCP (j : Fin J.size) : CP j ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z :=
    associatedSphereProductChart_mem_maximalAtlas S b L.chart L.chart_mem_atlas
      (J.chart j) (J.chart_mem_atlas j)
  let lift : AT.smoothSections →ₗ[ℂ] AT'.smoothSections :=
    associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ b χ
      hχ hχsupport houtput
  have reconstruction (w : AT.smoothSections) :=
    exists_associatedSphereTensorHorizontalCutoff_reconstruction
      (a := a) S E A σ E' L hσ b hinput houtput χ hχ hχsupport hχone J Co hCoFrame hCo hCoOne
      κ hκ hκK hκsupport hκone I O hI hO w
  refine uniform_approximation_of_atlas_product_cutoffs (n := n) (m := r)
    (Index := Fin J.size) (M := Z) (Source := T) (Target := T')
    AT AT' Li Lo lift CP hCP Din Dout β hβ hβK κ hκ hκK I O hI hO reconstruction ?_
  intro ε U hU j v z
  have hsymbol :=
    tensorIdentitySymbolMap_productCutoffSymbol (s := A.rank (J.frameIndex j)) α (κ j) ε
  exact (congrArg (fun symbol ↦ quantize symbol v z) hsymbol).trans (hU j v z).symm

end AtiyahSinger
