/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalL2Bound
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalReturnBound
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalRemainder

/-!
# Global L² bounds for supported fiber operators

Public module ID: M0212.

A supplied smooth upstairs map with normalized return and support certificates
is bounded in the specified global native L² models. A base plateau determines
its input and output whole-fiber families. Contracting the tensor return
commutes with the supplied sphere map and bounded base multiplier; a supplied
Sobolev-zero realization gives the fiber bound in the prescribed metrics.

The sphere map need not be equivariant or smoothing. This interface also
applies to smoothing residuals and Green maps with a supplied fiber H⁰ bound,
while retaining the same upstairs map. It asserts no tensor compactness.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

private theorem scaled_map_agrees_of_zero_values {Source Target : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    (f : Source →ₗ[ℂ] Target) (weight : ℂ) (u : Source) (v : Target)
    (hu : u = 0) (hv : v = 0) : v = weight • f u := by
  rw [hu, hv, map_zero, smul_zero]

private theorem map_real_smul_eq_zero_of_zero {Source Target : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    (f : Source →ₗ[ℂ] Target) (c : ℝ) (w : Source) (hc : c = 0) :
    f ((c : ℂ) • w) = 0 := by
  rw [hc, Complex.ofReal_zero, zero_smul, map_zero]

private theorem eq_smul_of_equiv_value {Source Target : Type*}
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    (e : Source ≃ₗ[ℂ] Target) (u v : Source) (t : Target) (c : ℂ)
    (hu : e u = t) (hv : t = c • e v) : u = c • v :=
  e.injective (hu.trans (hv.trans (e.map_smul c v).symm))

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup


/-- An estimate holds in every specified native L² model of the two atlas metrics. -/
def HasNativeAtlasL2Estimate {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := m) E) (B : SmoothComplexBundleAtlas (n := m) F)
    (l : ContinuousHermitianMetric E) (l' : ContinuousHermitianMetric F)
    (estimate : ∀ {Input Output : Type _}
      [NormedAddCommGroup Input] [NormedAddCommGroup Output]
      [NormedSpace ℂ Input] [NormedSpace ℂ Output],
      (A.smoothSections →ₗ[ℂ] Input) → (B.smoothSections →ₗ[ℂ] Output) → Prop) : Prop :=
  ∀ (N N' : SmoothFiniteComplexBundle (n := m) M)
    (k : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (k' : SmoothHermitianMetric (n := m) (r := N'.rank) N'.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η],
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
    ∀ (e : Iso E N.Fiber)
      (he : IsSmoothAtlasBundleMap A (nativeSmoothComplexBundleAtlas N.Fiber) e.toHom.linearMap)
      (hi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N.Fiber) A
        e.symm.toHom.linearMap)
      (e' : Iso F N'.Fiber)
      (he' : IsSmoothAtlasBundleMap B (nativeSmoothComplexBundleAtlas N'.Fiber) e'.toHom.linearMap)
      (hi' : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N'.Fiber) B
        e'.symm.toHom.linearMap),
      (∀ z v w, k.pairing z (e.linearEquiv z v) (e.linearEquiv z w) = (l.toCore z).inner v w) →
      (∀ z v w, k'.pairing z (e'.linearEquiv z v) (e'.linearEquiv z w) = (l'.toCore z).inner v w) →
      let sectionEquiv := (atlasSmoothSectionEquiv A (nativeSmoothComplexBundleAtlas N.Fiber)
        e he hi).trans (nativeSmoothSectionLinearEquiv N.Fiber)
      let sectionEquiv' := (atlasSmoothSectionEquiv B (nativeSmoothComplexBundleAtlas N'.Fiber)
        e' he' hi').trans (nativeSmoothSectionLinearEquiv N'.Fiber)
      let inclusion := (k.smoothToL2 η).comp sectionEquiv.toLinearMap
      let inclusion' := (k'.smoothToL2 η).comp sectionEquiv'.toLinearMap
      estimate inclusion inclusion'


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
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F'.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
  (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
  [T2Space B]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

omit [IsManifold (𝓡 n) ∞ B] [ContinuousSMul Gᵐᵒᵖ P]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  [T2Space B] [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] in
private theorem localFiberCoordinates_tensorSectionOperator
    {J J' : Y → Type*}
    [∀ x, FiniteDimensional ℂ (E x)]
    [∀ y, AddCommGroup (J y)] [∀ y, Module ℂ (J y)]
    [∀ y, AddCommGroup (J' y)] [∀ y, Module ℂ (J' y)]
    [TopologicalSpace (TotalSpace Unit J)]
    [TopologicalSpace (TotalSpace Unit J')]
    (A : SmoothComplexBundleAtlas (n := r) J) (A' : SmoothComplexBundleAtlas (n := r) J')
    (b x : B) (e : Trivialization (EuclideanSpace ℂ (Fin a))
      (π (EuclideanSpace ℂ (Fin a)) E)) (he : MemTrivializationAtlas e) (i : Fin a)
    (hx : x ∈ (S.trivialization b).baseSet) (hxe : x ∈ e.baseSet)
    (R : A.smoothSections →ₗ[ℂ] A'.smoothSections) (t : ℂ)
    (u : ∀ p : P, dualTensorSections (E (projection p)) A.smoothSections)
    (v : ∀ p : P, dualTensorSections (E (projection p)) A'.smoothSections)
    (h : let p := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
      v p = t • tensorSectionOperator (E (projection p)) A.smoothSections A'.smoothSections R
        (u p)) :
    associatedSphereTensorLocalFiberCoordinates S E A' b e he i v x =
      t • R (associatedSphereTensorLocalFiberCoordinates S E A b e he i u x) := by
  let p := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
  let := he
  let φ : E (projection p) →ₗ[ℂ] ℂ := (LinearMap.proj i).comp
    ((EuclideanSpace.equiv (Fin a) ℂ).toLinearMap.comp
      ((e.linearEquivAt ℂ x hxe).toLinearMap.comp
        (LinearEquiv.cast (R := ℂ) (M := E)
          ((S.trivialization b).proj_symm_apply' hx)).toLinearMap))
  have hcontract := tensorSectionOperator_contract (E (projection p)) A.smoothSections
    A'.smoothSections R (u p) φ
  apply Subtype.ext
  simp only [associatedSphereTensorLocalFiberCoordinates,
    dite_eq_left (show x ∈ (S.trivialization b).baseSet ∩ e.baseSet from ⟨hx, hxe⟩)]
  change (fun y ↦ TensorProduct.lid ℂ (J' y)
    (TensorProduct.map φ LinearMap.id ((v p).val y))) = _
  rw [show v p = _ from h]
  simp only [Submodule.coe_smul, Pi.smul_apply, map_smul]
  exact congrArg (fun f : ∀ y, J' y ↦ t • f) hcontract

private def transportedBoundedMap
    {U V A A' M M' : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup A'] [NormedSpace ℂ A']
    [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup M'] [NormedSpace ℂ M']
    (R : U → V) (R₀ : A →L[ℂ] A')
    (i : U → M) (j : V → M') (i₀ : U → A) (j₀ : V → A')
    (e : M ≃L[ℂ] A) (f : M' ≃L[ℂ] A')
    (he : ∀ u, e (i u) = i₀ u) (hf : ∀ v, f (j v) = j₀ v)
    (hR₀ : ∀ u, R₀ (i₀ u) = j₀ (R u)) :
    { Tmap : M →L[ℂ] M' // ∀ u, Tmap (i u) = j (R u) } :=
  ⟨f.symm.toContinuousLinearMap.comp (R₀.comp e.toContinuousLinearMap), fun u ↦
    (congrArg (fun t ↦ f.symm (R₀ t)) (he u)).trans
      ((congrArg f.symm ((hR₀ u).trans (hf (R u)).symm)).trans (f.symm_apply_apply _))⟩

private def metricL2_atlasEquiv
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber) :
    let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    k.L2SectionSpace ν ≃L[ℂ] L.toAtlasBundlePresentation.SobolevSpace 0 := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  exact (k.sobolevZeroEquivL2 (μ := ν) L).symm.trans
    (L.nativeAtlasSobolevEquiv 0).toContinuousLinearEquiv

private theorem metricL2_atlasEquiv_smooth
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (u : smoothSections (n := r) (r := F.rank) F.Fiber) :
    let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    metricL2_atlasEquiv (F := F) (k := k) ν L (k.smoothToL2 ν u) =
      L.toAtlasBundlePresentation.smoothToSobolev 0
        ((nativeSmoothSectionLinearEquiv (n := r) (r := F.rank) F.Fiber).symm u) := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let e := k.sobolevZeroEquivL2 (μ := ν) L
  have hu : e.symm (k.smoothToL2 ν u) = L.smoothToSobolev 0 u :=
    (congrArg e.symm (k.sobolevZeroEquivL2_smooth (μ := ν) L u).symm).trans
      (e.symm_apply_apply _)
  exact (congrArg (L.nativeAtlasSobolevEquiv 0) hu).trans
    (L.nativeAtlasSobolevEquiv_smoothToSobolev 0 u)

private theorem norm_toLp_le_of_scaled_map
    {Domain M N : Type*} [MeasurableSpace Domain] {μ : Measure Domain}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N]
    (input : Domain → M) (output : Domain → N)
    (hi : MemLp input 2 μ) (ho : MemLp output 2 μ)
    (R : M →L[ℂ] N) (factor : Domain → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hfactor : ∀ x, ‖factor x‖ ≤ C)
    (hvalue : ∀ x, output x = (factor x : ℂ) • R (input x)) :
    ‖ho.toLp output‖ ≤ (C * ‖R‖) * ‖hi.toLp input‖ := by
  have hpoint (x : Domain) : ‖output x‖ ≤ (C * ‖R‖) * ‖input x‖ := by
    rw [hvalue x, norm_smul, Complex.norm_real]
    exact (mul_le_mul (hfactor x) (R.le_opNorm _) (norm_nonneg _) hC).trans_eq
      (mul_assoc _ _ _).symm
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ho.coeFn_toLp, hi.coeFn_toLp] with x hx hx'
  exact (congrArg norm hx).trans_le ((hpoint x).trans_eq
    (congrArg (fun t ↦ (C * ‖R‖) * ‖t‖) hx'.symm))

private theorem norm_toLp_le_of_scaled_intertwining
    {Domain M N Source Target : Type*} [MeasurableSpace Domain] {μ : Measure Domain}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N]
    [AddCommGroup Source] [Module ℂ Source] [AddCommGroup Target] [Module ℂ Target]
    (input : Domain → Source) (output : Domain → Target)
    (i : Source →ₗ[ℂ] M) (j : Target →ₗ[ℂ] N) (r : Source → Target)
    (hi : MemLp (fun x ↦ i (input x)) 2 μ) (ho : MemLp (fun x ↦ j (output x)) 2 μ)
    (R : M →L[ℂ] N) (factor : Domain → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hfactor : ∀ x, ‖factor x‖ ≤ C)
    (hR : ∀ u, R (i u) = j (r u))
    (hvalue : ∀ x, output x = (factor x : ℂ) • r (input x)) :
    ‖ho.toLp (fun x ↦ j (output x))‖ ≤ (C * ‖R‖) * ‖hi.toLp (fun x ↦ i (input x))‖ :=
  norm_toLp_le_of_scaled_map _ _ hi ho R factor C hC hfactor (fun x ↦
    (congrArg j (hvalue x)).trans ((map_smul j (factor x : ℂ) _).trans
      (congrArg ((factor x : ℂ) • ·) (hR (input x)).symm)))

private theorem transported_map_agrees_with_scaled_coordinates
    {S S' U U' : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup S'] [Module ℂ S']
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    (i : S ≃ₗ[ℂ] U) (j : S' ≃ₗ[ℂ] U') (R : S →ₗ[ℂ] S')
    (u : U) (v : U') (u₀ : S) (v₀ : S') (δ θ : ℂ)
    (hu : i.symm u = δ • u₀) (hv : v = j (δ • v₀)) (hR : v₀ = θ • R u₀) :
    v = θ • j (R (i.symm u)) := by
  rw [hu, hv, hR, map_smul, map_smul, map_smul, map_smul]
  exact smul_comm δ θ (j (R u₀))

private theorem sum_fiber_bound (m : ℕ) (f g : Fin m → ℝ) (c₁ c₂ c₃ t : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : ∀ i : Fin m, f i ≤ c₂ * g i) (hg : ∀ i : Fin m, g i ≤ c₃ * t) :
    c₁ * (∑ i : Fin m, f i) ≤ c₁ * (m * (c₂ * c₃)) * t := by
  have hsum : (∑ i : Fin m, f i) ≤ ∑ _i : Fin m, c₂ * c₃ * t := by
    apply Finset.sum_le_sum
    intro i _
    exact (hf i).trans ((mul_le_mul_of_nonneg_left (hg i) hc₂).trans_eq
      (mul_assoc _ _ _).symm)
  have hbound := mul_le_mul_of_nonneg_left hsum hc₁
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc] using hbound

/-- Native global norm control for the specified supported fiber operator. -/
def HasAssociatedSphereTensorFiberOperatorGlobalL2Bound
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (b : B) {c : OpenPartialHomeomorph B X} (input : BundleChartCutoff (r := a) E c)
    (θ : B → ℝ) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (R : A.smoothSections →ₗ[ℂ] A'.smoothSections)
      (R₀ : L.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
        L'.toAtlasBundlePresentation.SobolevSpace 0),
      (∀ u : A.smoothSections, R₀ (L.toAtlasBundlePresentation.smoothToSobolev 0 u) =
        L'.toAtlasBundlePresentation.smoothToSobolev 0 (R u)) →
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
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
      let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      ∀ W : AT.smoothSections →ₗ[ℂ] AT'.smoothSections,
        (∀ w z, (W w).val z ≠ 0 → πS z ∈ c.symm '' {x | input.cutoff x = 1}) →
        (∀ w x, x ∈ c.source → x ∈ (S.trivialization b).baseSet →
          x ∈ input.frame.baseSet → ∀ y : Y,
            let q := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
            (W w).val (associatedBundleMk G P Y q y) =
              (θ x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
                ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections R
                  (associatedSphereTensorFiberRestriction (a := a) S E A σ hA q w)).val y)) →
        HasPairedNativeL2Estimate AT AT' (fun inputNorm outputNorm ↦
            ∃ C : ℝ, 0 ≤ C ∧ ∀ w : AT.smoothSections,
              outputNorm (W w) ≤ C * inputNorm w)

include k k' in
omit [T2Space B] in
-- Normalize the supported fiber return and the supplied H⁰ operator bound.
/-- A supported fiber return with a supplied H⁰ bound has a global native L² bound. -/
theorem exists_associatedSphereTensorFiberOperator_global_l2_bound
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ c.symm '' tsupport input.cutoff, χ x = 1)
    (θ : B → ℝ) (Cθ : ℝ) (hCθ : 0 ≤ Cθ) (hθ : ∀ x, ‖θ x‖ ≤ Cθ) :
    HasAssociatedSphereTensorFiberOperatorGlobalL2Bound S E F F' σ σ' hσ hσ' L L' b input θ := by
  classical
  unfold HasAssociatedSphereTensorFiberOperatorGlobalL2Bound
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  let hA := σ.isSmoothAtlas_native IG hσ
  let hA' := σ'.isSmoothAtlas_native IG hσ'
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  dsimp only
  intro R R₀ hR₀value W hW hreturn
  unfold HasPairedNativeL2Estimate
  dsimp only
  intro G₀ G₀' l hl l' hl' N N' kGlobal kGlobal' η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro e he hi e' he' hi' hpair hpair'
  let sectionEquiv :=
    (atlasSmoothSectionEquiv AT (nativeSmoothComplexBundleAtlas N.Fiber) e he hi).trans
      (nativeSmoothSectionLinearEquiv N.Fiber)
  let sectionEquiv' :=
    (atlasSmoothSectionEquiv AT' (nativeSmoothComplexBundleAtlas N'.Fiber)
      e' he' hi').trans (nativeSmoothSectionLinearEquiv N'.Fiber)
  let inclusion := (kGlobal.smoothToL2 η).comp sectionEquiv.toLinearMap
  let inclusion' := (kGlobal'.smoothToL2 η).comp sectionEquiv'.toLinearMap
  let en := nativeSmoothSectionLinearEquiv (n := r) (r := F.rank) F.Fiber
  let en' := nativeSmoothSectionLinearEquiv (n := r) (r := F'.rank) F'.Fiber
  let metricRealization := transportedBoundedMap (fun u ↦ en' (R (en.symm u))) R₀
    (k.smoothToL2 ν) (k'.smoothToL2 ν)
    (fun u ↦ L.toAtlasBundlePresentation.smoothToSobolev 0 (en.symm u))
    (fun v ↦ L'.toAtlasBundlePresentation.smoothToSobolev 0 (en'.symm v))
    (metricL2_atlasEquiv (F := F) (k := k) ν L)
    (metricL2_atlasEquiv (F := F') (k := k') ν L')
    (metricL2_atlasEquiv_smooth (F := F) (k := k) ν L)
    (metricL2_atlasEquiv_smooth (F := F') (k := k') ν L')
    (fun u ↦ (hR₀value (en.symm u)).trans
      (congrArg (L'.toAtlasBundlePresentation.smoothToSobolev 0)
        (en'.symm_apply_apply (R (en.symm u))).symm))
  let Rmetric := metricRealization.val
  have hRmetric := metricRealization.property
  let inputEstimate := exists_associatedSphereTensorLocalizedFiber_global_l2_bound (a := a)
    S E F σ hσ b input hc hinput χ hχ hχsupport hχone L k ν
    G₀ l hl N kGlobal η e he hi hpair
  let outputEstimate := exists_associatedSphereTensorLocalizedFiber_global_return_bound (a := a)
    S E F' σ' hσ' b input hc hinput χ hχ hχsupport hχone L' k' ν
    G₀' l' hl' N' kGlobal' η e' he' hi' hpair'
  let Cinput := inputEstimate.choose
  have hCinput := inputEstimate.choose_spec.1
  have hinputBound := inputEstimate.choose_spec.2
  let Coutput := outputEstimate.choose
  have hCoutput := outputEstimate.choose_spec.1
  have houtputBound := outputEstimate.choose_spec.2
  let Cfiber : ℝ := Cθ * ‖Rmetric‖
  have hCfiber : 0 ≤ Cfiber := mul_nonneg hCθ (norm_nonneg Rmetric)
  refine ⟨Coutput * (a * (Cfiber * Cinput)),
    mul_nonneg hCoutput (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCfiber hCinput)), ?_⟩
  intro w
  have inputCoordinates := hinputBound w
  have outputCoordinates := houtputBound (W w) (hW w)
  let u := inputCoordinates.choose
  let v := outputCoordinates.choose
  have huvalue := inputCoordinates.choose_spec.1
  have hvvalue := outputCoordinates.choose_spec.1
  let hu := inputCoordinates.choose_spec.2.2.choose
  let hv := outputCoordinates.choose_spec.2.2.choose
  have hubound := inputCoordinates.choose_spec.2.2.choose_spec
  have hvbound := outputCoordinates.choose_spec.2.2.choose_spec
  -- The normalized representative identifies the whole-fiber output family before estimation.
  have hvR (z : Xp) (i : Fin a) : v z i =
      (θ (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)) : ℂ) •
        en' (R (en.symm (u z i))) := by
    let x₀ := (EuclideanSpace.equiv (Fin n) ℝ).symm z
    let x := c.symm x₀
    by_cases hz : input.cutoff x₀ = 0
    · have hu0 := (huvalue z i).trans
        (map_real_smul_eq_zero_of_zero en.toLinearMap (input.cutoff x₀) _ hz)
      have hv0 := (hvvalue z i).trans
        (map_real_smul_eq_zero_of_zero en'.toLinearMap (input.cutoff x₀) _ hz)
      let transported := en'.toLinearMap.comp (R.comp en.symm.toLinearMap)
      exact scaled_map_agrees_of_zero_values transported (θ x) (u z i) (v z i) hu0 hv0
    · have hs := subset_tsupport input.cutoff hz
      have hxc : x ∈ c.source := c.map_target (input.support_subset hs).1
      have hxp : x ∈ (S.trivialization b).baseSet := hinput ⟨x₀, hs, rfl⟩
      have hxf : x ∈ input.frame.baseSet := (input.support_subset hs).2
      let q := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
      let U := associatedSphereTensorFiberRestriction (a := a) S E A σ hA
      let U' := associatedSphereTensorFiberRestriction (a := a) S E A' σ' hA'
      let output := tensorSectionOperator (E (projection q)) A.smoothSections
        A'.smoothSections R (U q w)
      have hrestriction : U' q (W w) = (θ x : ℂ) • output := by
        apply Subtype.ext
        funext y
        change (U' q (W w)).val y = (θ x : ℂ) • output.val y
        exact eq_smul_of_equiv_value (associatedSphereTensorFiberEquiv S E σ' q y)
          _ _ _ _ (associatedSphereTensorFiberRestriction_apply (a := a) S E A' σ' hA' q (W w) y)
          (hreturn w x hxc hxp hxf y)
      let ci := associatedSphereTensorLocalFiberCoordinates S E A b input.frame
        input.frame_mem_atlas i (fun p ↦ U p w) x
      let co := associatedSphereTensorLocalFiberCoordinates S E A' b input.frame
        input.frame_mem_atlas i (fun p ↦ U' p (W w)) x
      have hcoordinate := localFiberCoordinates_tensorSectionOperator S E A A' b x input.frame
        input.frame_mem_atlas i hxp hxf R (θ x) (fun p ↦ U p w) (fun p ↦ U' p (W w)) hrestriction
      have hinputValue : en.symm (u z i) = (input.cutoff x₀ : ℂ) • ci := by
        have h := congrArg en.symm (huvalue z i)
        exact h.trans (en.symm_apply_apply _)
      have houtputValue : v z i = en' ((input.cutoff x₀ : ℂ) • co) := hvvalue z i
      exact transported_map_agrees_with_scaled_coordinates en en' R
        (u z i) (v z i) ci co (input.cutoff x₀) (θ x) hinputValue houtputValue hcoordinate
  have hrow (i : Fin a) :=
    norm_toLp_le_of_scaled_intertwining (fun z ↦ u z i) (fun z ↦ v z i)
      (k.smoothToL2 ν) (k'.smoothToL2 ν) (fun t ↦ en' (R (en.symm t)))
      (hu i) (hv i) Rmetric
      (fun z ↦ θ (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z))) Cθ hCθ
      (fun z ↦ hθ (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z))) hRmetric
      (fun z ↦ hvR z i)
  -- Sum the same finite rows before returning to the global L² norm.
  exact hvbound.trans (sum_fiber_bound a
    (fun i ↦ ‖(hv i).toLp (fun z ↦ k'.smoothToL2 ν (v z i))‖)
    (fun i ↦ ‖(hu i).toLp (fun z ↦ k.smoothToL2 ν (u z i))‖)
    Coutput Cfiber Cinput ‖inclusion w‖ hCoutput hCfiber hrow hubound)

end AtiyahSinger
