/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalRegularization

/-!
# Joint regularization of a specified finite vertical family

Public module ID: M0202.

The sphere pieces are supplied before regularization, fixing their charts,
full symbols, support data, and coordinate ranks. The construction chooses
plateaus, exact coordinate maps, smooth piece actions, and their Sobolev
realizations. One common parameter controls the finite-sum error on the same
geometric Sobolev spaces. Each unregularized piece retains its full Schwartz
output and product support.

Using this construction for different base coefficient bundles requires the
same supplied sphere pieces. A representation of a complete sphere PDO also
retains its smoothing remainder.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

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

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]


/-- The lifted symbol in the original base-first coordinate order. -/
def liftedRightProductSymbol {n r a s t : ℕ}
    (β : SymbolFunction r (s * a) (t * a)) (γ : EuclideanSpace ℝ (Fin n) → ℝ) :
    SymbolFunction (n + r) (a * s) (a * t) :=
  isometricSymbolTransport (productCoordinateSwap n r) (tensorCoordinateSwap a s)
    (tensorCoordinateSwap a t).symm (liftedProductSymbol β γ)

/-- Each piece retains its quantization, compact support and original fiber action. -/
def HasQuantizedVerticalFamilyValues {Index SmoothInput SmoothOutput : Type*}
    {CoordinateOutput : Index → Type*}
    (sections : Index → SmoothInput → SmoothOutput)
    (extension : ∀ j, CoordinateOutput j → SmoothOutput)
    (quantized : ∀ j, SmoothInput → CoordinateOutput j → Prop)
    (supported : ∀ j, CoordinateOutput j → Prop)
    (fiberValue : Index → SmoothInput → SmoothOutput → Prop) : Prop :=
  ∀ j w, ∃ v : CoordinateOutput j,
    quantized j w v ∧ supported j v ∧ sections j w = extension j v ∧
      fiberValue j w (sections j w)

/-- The original fiberwise action of the specified vertical piece. -/
def associatedVerticalPieceFiberValue
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X) (C : BundleChartCutoff (r := a) E c)
    (L : AtlasPseudodifferentialPiece A A' 1) :=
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
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    fun (w : AT.smoothSections) (out : AT'.smoothSections) ↦
      ∀ x : B, x ∈ c.source → x ∈ (S.trivialization b).baseSet →
        x ∈ C.frame.baseSet → ∀ y : OrthogonalSphere r,
          let q := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
          out.val (associatedBundleMk G P (OrthogonalSphere r) q y) =
            (C.cutoff (c x) : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
              ((tensorSectionOperator (E (projection q)) A.smoothSections
                A'.smoothSections L.toLinearMap
                (associatedSphereTensorFiberRestriction (a := a)
                  S E A σ hσ q w)).val y)

/-- The prescribed chart maps and limiting Sobolev action of a finite family. -/
def HasVerticalFamilyRealization {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Index → ℕ)
    (localize : ∀ j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →
      ∀ z, Target z)
    (original : ∀ j, SymbolFunction m (rankIn j) (rankOut j))
    (regularization : ∀ j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (support : Index → Set (EuclideanSpace ℝ (Fin m)))
    (nativeReturn : Index → A.smoothSections → B.smoothSections → Prop) : Prop :=
  ∃ (I : ∀ j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ]
      B.smoothSections),
    (∀ j w z, I j w z = localize j w z) ∧ (∀ j v z, (O j v).val z = extend j v z) ∧
    ∃ (Tj : Index → A.smoothSections →ₗ[ℂ] B.smoothSections)
      (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0),
      HasQuantizedVerticalFamilyValues (fun j w ↦ Tj j w) (fun j v ↦ O j v)
        (fun j w v ↦ ∀ z, quantize (original j) (I j w) z = v z)
        (fun j v ↦ tsupport v ⊆ support j) nativeReturn ∧
      (∀ w, R (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (∑ j, Tj j w)) ∧
      HasFiniteChartPDORegularization Li Lo rankIn rankOut I O R regularization

private def linearMapOfSobolevRealization
    {Source Target Completion : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    [AddCommGroup Completion] [Module ℂ Completion]
    (embed : Target →ₗ[ℂ] Completion) (injective : Function.Injective embed)
    (realization : Source →ₗ[ℂ] Completion) (f : Source → Target)
    (hf : ∀ w, realization w = embed (f w)) : Source →ₗ[ℂ] Target where
  toFun := f
  map_add' u v := injective (by
    exact (hf (u + v)).symm.trans ((realization.map_add u v).trans
      ((congrArg₂ (· + ·) (hf u) (hf v)).trans (embed.map_add (f u) (f v)).symm)))
  map_smul' z v := injective (by
    change embed (f (z • v)) = embed (z • f v)
    exact (hf (z • v)).symm.trans ((realization.map_smul z v).trans
      ((congrArg (z • ·) (hf v)).trans (embed.map_smul z (f v)).symm)))

private theorem hasFiniteChartPDORegularization_of_piecewise
    {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Index → ℕ)
    (I : ∀ j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ]
      B.smoothSections)
    (regularization : ∀ j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (R : Index → Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (K : Index → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hcutoff : ∀ j ε, 0 < ε → ε ≤ 1 →
      HasVerticalPDOCutoff Li Lo (I j) (O j) (R j) (regularization j ε) (K j * ε)) :
    HasFiniteChartPDORegularization Li Lo rankIn rankOut I O (∑ j, R j) regularization := by
  classical
  refine ⟨∑ j, K j, Finset.sum_nonneg (fun j _ ↦ hK j), ?_⟩
  intro ε hε hε1
  have hpiece (j : Index) := hcutoff j ε hε hε1
  choose Q U Rε hQ hU hRε herror using hpiece
  refine ⟨Q, U, ∑ j, Rε j, hQ, hU, ?_, ?_⟩
  · intro w
    rw [sum_apply, map_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ hRε j w)
  · calc
      ‖(∑ j, Rε j) - ∑ j, R j‖ = ‖∑ j, (Rε j - R j)‖ :=
        congrArg norm (Finset.sum_sub_distrib (s := Finset.univ) Rε R).symm
      _ ≤ ∑ j, ‖Rε j - R j‖ := norm_sum_le Finset.univ _
      _ ≤ ∑ j, K j * ε := Finset.sum_le_sum (fun j _ ↦ herror j)
      _ = (∑ j, K j) * ε := (Finset.sum_mul Finset.univ K ε).symm

private theorem hasVerticalFamilyRealization_of_piecewise {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Index → ℕ)
    (localize : ∀ j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →
      ∀ z, Target z)
    (original : ∀ j, SymbolFunction m (rankIn j) (rankOut j))
    (regularization : ∀ j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (support : Index → Set (EuclideanSpace ℝ (Fin m)))
    (nativeReturn : Index → A.smoothSections → B.smoothSections → Prop)
    (piece : ∀ j, HasVerticalPieceRealization A B Li Lo (localize j) (extend j) (original j)
      (regularization j) (support j) (nativeReturn j)) :
    HasVerticalFamilyRealization Li Lo rankIn rankOut localize extend original regularization
      support nativeReturn := by
  classical
  choose I O hI hO Rj hRj Kj hKj hpositive using piece
  -- The same Sobolev realization determines a linear map of original smooth sections.
  let f (j : Index) (w : A.smoothSections) : B.smoothSections :=
    O j (hRj j w).choose
  have hf (j : Index) (w : A.smoothSections) :
      Rj j (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (f j w) :=
    (hRj j w).choose_spec.2.2.1
  let Tj (j : Index) := linearMapOfSobolevRealization
    (Lo.smoothToSobolev 0) (Lo.smoothToSobolev_injective 0)
    ((Rj j).toLinearMap.comp (Li.smoothToSobolev 1)) (f j) (hf j)
  let R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0 := ∑ j, Rj j
  refine ⟨I, O, hI, hO, Tj, R, ?_, ?_, ?_⟩
  · intro j w
    exact ⟨(hRj j w).choose, (hRj j w).choose_spec.1,
      (hRj j w).choose_spec.2.1, rfl, (hRj j w).choose_spec.2.2.2⟩
  · -- The finite limiting sum uses the same smooth maps and the same completion maps.
    intro w
    change (∑ j, Rj j) (Li.smoothToSobolev 1 w) = _
    calc
      (∑ j, Rj j) (Li.smoothToSobolev 1 w) =
          ∑ j, Rj j (Li.smoothToSobolev 1 w) :=
        sum_apply Finset.univ Rj (Li.smoothToSobolev 1 w)
      _ = ∑ j, Lo.smoothToSobolev 0 (Tj j w) :=
        Finset.sum_congr rfl (fun j _ ↦ hf j w)
      _ = Lo.smoothToSobolev 0 (∑ j, Tj j w) :=
        (map_sum (Lo.smoothToSobolev 0) (fun j ↦ Tj j w) Finset.univ).symm
  · exact hasFiniteChartPDORegularization_of_piecewise Li Lo rankIn rankOut I O regularization
      Rj Kj hKj hpositive

/-- A fixed-cutoff realization and bounded limit for the original finite family. -/
def HasAssociatedSphereTensorVerticalFamilyRegularization
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X)
    (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (N : ℕ) (L : Fin N → AtlasPseudodifferentialPiece A A' 1) : Prop :=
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
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
      ∃ (γ : Fin N → X → ℝ) (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
          (hcγ : ∀ j, HasCompactSupport (γ j))
          (hsγ : ∀ j, tsupport (γ j) ⊆ c.target ∩ c.symm ⁻¹' C.frame.baseSet)
          (hbγ : ∀ j, c.symm '' tsupport (γ j) ⊆ (S.trivialization b).baseSet)
          (κ : Fin N → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
          (hcκ : ∀ j, HasCompactSupport (κ j))
          (hsκ : ∀ j, tsupport (κ j) ⊆ (L j).chart.target ∩ (L j).chart.symm ⁻¹'
            (A'.chart (L j).output.frameIndex).baseSet),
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
          let Din (j : Fin N) := associatedSphereTensorChartCutoff S E A σ hσ
            b c C hC (L j).chart (L j).input
          let Dout (j : Fin N) := associatedSphereTensorChartCutoff S E A' σ' hσ'
            b c (Co j) (hbγ j) (L j).chart (Ko j)
          let α (j : Fin N) := zeroExtendedSymbol Set.univ (L j).output.cutoff (L j).symbol
          let β (j : Fin N) : SymbolFunction r (A.rank (L j).input.frameIndex * a)
              (A'.rank (L j).output.frameIndex * a) :=
            fun y η ↦ tensorIdentitySymbolMap (A.rank (L j).input.frameIndex)
              (A'.rank (L j).output.frameIndex) a (α j y η)
          let p (j : Fin N) := liftedRightProductSymbol
            (s := A.rank (L j).input.frameIndex) (t := A'.rank (L j).output.frameIndex) (β j) (γ j)
          (∀ j x, x ∈ tsupport C.cutoff → γ j x = 1) ∧
          (∀ j y, y ∈ tsupport (L j).output.cutoff → κ j y = 1) ∧
          (∀ j, tsupport (κ j) ⊆ (L j).chart.symm ⁻¹'
            (A.chart (L j).input.frameIndex).baseSet) ∧
          HasVerticalFamilyRealization Li Lo
            (fun j ↦ a * A.rank (L j).input.frameIndex)
            (fun j ↦ a * A'.rank (L j).output.frameIndex)
            (fun j ↦ (Din j).localizedFunction) (fun j ↦ (Dout j).extendedFunction) p
            (fun j ε ↦ rightProductCutoffSymbol (β j) (γ j) ε)
            (fun j ↦ EuclideanSpace.finAddEquivProd.symm ''
              (tsupport C.cutoff ×ˢ tsupport (L j).output.cutoff))
            (fun j ↦ associatedVerticalPieceFiberValue S E A σ A' σ' hσ hσ' b c C (L j))

/-- A specified finite family admits one regularization with its original piece actions. -/
theorem exists_associatedSphereTensorVerticalFamily_regularization
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A') (b : B)
    (c : OpenPartialHomeomorph B X) (hc : c ∈ atlas X B)
    (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (N : ℕ) (L : Fin N → AtlasPseudodifferentialPiece A A' 1) :
    HasAssociatedSphereTensorVerticalFamilyRegularization S E A σ A' σ' hσ hσ' b c C hC N L := by
  delta HasAssociatedSphereTensorVerticalFamilyRegularization
  classical
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace ef.symm Z
  let := isManifold_linearModelChartedSpace ef.symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' Li Lo
  have hlocal (j : Fin N) := exists_associatedSphereTensorVerticalPiece_regularization
    (a := a) S E A σ A' σ' hσ hσ' b c hc C hC (L j) Li Lo
  choose γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ hγone hκone hκin hpiece using hlocal
  refine ⟨γ, hγ, hcγ, hsγ, hbγ, κ, hκ, hcκ, hsκ, hγone, hκone, hκin, ?_⟩
  apply hasVerticalFamilyRealization_of_piecewise
  exact hpiece

end AtiyahSinger
