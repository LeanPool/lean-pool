/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalExtension
public import LeanPool.AtiyahSinger.Analysis.AtlasProductCutoffDualBound
public import LeanPool.AtiyahSinger.Geometry.AtlasPresentationChartCutoff

/-!
# Negative-norm approximation of the original local horizontal lift

Public module ID: M0163.

The given local horizontal lift and the supplied positive cutoffs use the
same input/output maps and the same whole sphere partition. Their literal
error has H⁰-to-H⁻¹ norm bounded by one constant times epsilon. This direction
is required for the actual formal-adjoint approximation; it is proved directly
from the negative-order Fourier estimate, with all original maps retained.
-/

@[expose] public noncomputable section



namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

private theorem norm_map_sub_sum_le_of_local_errors
    {Index V H : Type*} [Fintype Index] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Coordinates : Index → Type*} [∀ j, AddCommGroup (Coordinates j)]
    [∀ j, Module ℂ (Coordinates j)]
    (sobolev : V →ₗ[ℂ] H) (extend : ∀ j, Coordinates j →ₗ[ℂ] V)
    (full cutoff : ∀ j, Coordinates j) (original : V)
    (hreconstruct : (∑ j, extend j (full j)) = original)
    (bounds : Index → ℝ) (ε weight : ℝ)
    (herror : ∀ j, ‖sobolev (extend j (full j - cutoff j))‖ ≤ bounds j * ε * weight) :
    ‖sobolev (original - ∑ j, extend j (cutoff j))‖ ≤ (∑ j, bounds j) * ε * weight := by
  have hsum : original - ∑ j, extend j (cutoff j) = ∑ j, extend j (full j - cutoff j) := by
    rw [← hreconstruct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ ↦ (extend j).map_sub _ _ |>.symm)
  rw [hsum, map_sum]
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun j _ ↦ herror j)).trans_eq
      (by simp only [Finset.sum_mul]))

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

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

/-- The negative Sobolev bound for the original lift and its prescribed cutoffs. -/
def HasAssociatedSphereTensorHorizontalDualApproximation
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
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    : Prop :=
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
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∀ U : ∀ j : Fin J.size,
            𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank (J.frameIndex j)))) →L[ℂ]
              𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank (J.frameIndex j)))),
            (∀ j v z, U j v z = quantize
              (fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
                (productCutoffSymbol α (κ j) ε x ξ)) v z) →
            ∀ w : AT.smoothSections,
              ‖Lo.smoothToSobolev (-1)
                (associatedSphereTensorLocalHorizontalLift (a := a)
                  S E A σ E' L hσ b χ hχ hχsupport houtput w - ∑ j, O j (U j (I j w)))‖ ≤
                C * ε * ‖Li.smoothToSobolev 0 w‖

omit [SecondCountableTopology (AssociatedBundle (↥G) P (OrthogonalSphere r))] in
/-- The original local horizontal cutoff error has a uniform negative Sobolev bound. -/
theorem associatedSphereTensorLocalHorizontal_error_sobolev_neg_one_bound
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
    HasAssociatedSphereTensorHorizontalDualApproximation S E A σ E' L hσ b hinput
      houtput χ hχ hχsupport J Co hCo κ hκ hκK hκsupport := by
  unfold HasAssociatedSphereTensorHorizontalDualApproximation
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
  -- Every local bound is fixed before epsilon and before choosing the input section.
  have hlocal (j : Fin J.size) := norm_productCutoff_error_sobolev_neg_one_le
    (n := n) (m := r) (M := Z) (E := T) (F := T') AT AT' (CP j) (hCP j)
    (Din j) (Dout j) (I j) (O j) (hI j) (hO j) (β j) (hβ j) (hβK j)
    (κ j) (hκ j) (hκK j) Li Lo
  let Cj (j : Fin J.size) := (hlocal j).choose
  have hCj (j : Fin J.size) := (hlocal j).choose_spec.1
  have hbound (j : Fin J.size) := (hlocal j).choose_spec.2
  refine ⟨∑ j, Cj j, Finset.sum_nonneg (fun j _ ↦ hCj j), ?_⟩
  intro ε hε hεone U hU w
  -- The original whole-fiber extension supplies the actual unregularized output at each slot.
  let reconstruction := exists_associatedSphereTensorHorizontalCutoff_reconstruction
    (a := a) S E A σ E' L hσ b hinput houtput χ hχ hχsupport hχone J Co hCoFrame hCo hCoOne
    κ hκ hκK hκsupport hκone I O hI hO w
  let v := reconstruction.choose
  have hv := reconstruction.choose_spec.1
  have hsum := reconstruction.choose_spec.2
  have hsymbol (j : Fin J.size) :=
    tensorIdentitySymbolMap_productCutoffSymbol (s := A.rank (J.frameIndex j)) α (κ j) ε
  have herror (j : Fin J.size) :
      ‖Lo.smoothToSobolev (-1) (O j (v j - U j (I j w)))‖ ≤
        Cj j * ε * ‖Li.smoothToSobolev 0 w‖ := by
    have hcut (z : XY) :
        quantize (productCutoffSymbol (β j) (κ j) ε) (I j w) z = U j (I j w) z :=
      (congrArg (fun s ↦ quantize s (I j w) z) (hsymbol j)).trans (hU j (I j w) z).symm
    exact hbound j ε hε hεone w (v j) (U j (I j w)) (hv j) hcut
  exact norm_map_sub_sum_le_of_local_errors (Lo.smoothToSobolev (-1)) O
    v (fun j ↦ U j (I j w)) _ hsum Cj ε ‖Li.smoothToSobolev 0 w‖ herror

end AtiyahSinger
