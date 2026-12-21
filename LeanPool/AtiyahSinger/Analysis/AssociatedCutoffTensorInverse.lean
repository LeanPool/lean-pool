/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalFullSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCovectorRestriction
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasPseudodifferential
public import LeanPool.AtiyahSinger.Algebra.HermitianTensorInverseBound
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffInverse
public import LeanPool.AtiyahSinger.Analysis.PrincipalLocalizationHorizontalCutoffInverse
public import LeanPool.AtiyahSinger.Analysis.PrincipalLocalizationHorizontalCutoffRecovery
public import LeanPool.AtiyahSinger.Analysis.AssociatedProductFiniteCotangentBounds
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalFullSymbolInverse
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalFullSymbolSaturation
public import LeanPool.AtiyahSinger.Analysis.SplitCotangentCutoffSaturation

/-!
# A quantitative inverse for the actual four finite cutoff factors

Public module ID: M0089.

The horizontal and vertical factors use the original localizations, partitions,
full symbols and chart covectors. Their uniform inverse energy estimates cover
the two complementary cones. The original Hermitian forms identify the supplied
reverse factors with actual adjoints. The resulting four-corner tensor matrix
has a uniform lower norm bound on its original fibers.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

private theorem isInvertible_and_norm_inverse_le_of_sq_le
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] W) (hP : Function.Bijective P) (C d : ℝ) (hC : 0 ≤ C) (hd : 0 < d)
    (h : ∀ u, ‖u‖ ^ 2 ≤ C / d ^ 2 * ‖P u‖ ^ 2) :
    P.toContinuousLinearMap.IsInvertible ∧ ‖P.toContinuousLinearMap.inverse‖ ≤ (C + 1) / d := by
  let p := P.toContinuousLinearMap
  have hp : p.IsInvertible := ⟨(LinearEquiv.ofBijective P hP).toContinuousLinearEquiv, rfl⟩
  refine ⟨hp, p.inverse.opNorm_le_bound (by positivity) ?_⟩
  intro u
  have hu : ‖p.inverse u‖ ^ 2 ≤ C / d ^ 2 * ‖u‖ ^ 2 := by
    have hpu : p (p.inverse u) = u := hp.self_apply_inverse u
    exact (h (p.inverse u)).trans_eq (congrArg (fun v : W ↦ C / d ^ 2 * ‖v‖ ^ 2) hpu)
  have hsq : C ≤ (C + 1) ^ 2 := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖p.inverse u‖ ^ 2 ≤ C / d ^ 2 * ‖u‖ ^ 2 := hu
    _ ≤ (C + 1) ^ 2 / d ^ 2 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (sq_nonneg d)) (sq_nonneg ‖u‖)
    _ = _ := by rw [mul_pow, div_pow]

private theorem div_le_of_cone {x y δ C D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : y ≤ δ * x) :
    (C + 1) / (1 + x) ≤ ((C + 1) * (1 + δ) + (D + 1) * (1 + δ⁻¹)) / (1 + x + y) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hy' : 1 + x + y ≤ (1 + δ) * (1 + x) := by nlinarith
  calc
    (C + 1) * (1 + x + y) ≤ (C + 1) * ((1 + δ) * (1 + x)) :=
      mul_le_mul_of_nonneg_left hy' (by positivity)
    _ = ((C + 1) * (1 + δ)) * (1 + x) := (mul_assoc _ _ _).symm
    _ ≤ ((C + 1) * (1 + δ) + (D + 1) * (1 + δ⁻¹)) * (1 + x) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

attribute [local instance] continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology

variable {n r d e : ℕ} {ι P B : Type*} [Fintype ι] [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  {F F' : OrthogonalSphere r → Type*}
  [∀ y, NormedAddCommGroup (F y)] [∀ y, NormedSpace ℂ (F y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin d)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin d)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin d)) F]
  [IsSmoothComplexBundle (n := r) (r := d) F]
  [∀ y, NormedAddCommGroup (F' y)] [∀ y, NormedSpace ℂ (F' y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin e)) F')]
  [FiberBundle (EuclideanSpace ℂ (Fin e)) F']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin e)) F']
  [IsSmoothComplexBundle (n := r) (r := e) F']
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)
  (τ : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

local notation "H" => EuclideanSpace ℝ (Fin (n + r))

variable [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable {a a' : ℕ} [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

/-- A lower bound on the reciprocal symbol formed from the two metric adjoints. -/
def HasReciprocalTensorLowerBound {U V Left Right : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Left] [Module ℂ Left] [AddCommGroup Right] [Module ℂ Right]
    (P : U →ₗ[ℂ] V) (Q : Left →ₗ[ℂ] Right)
    (h₀ : InnerProductSpace.Core ℂ U) (h₁ : InnerProductSpace.Core ℂ V)
    (k₀ : InnerProductSpace.Core ℂ Left) (k₁ : InnerProductSpace.Core ℂ Right)
    (coefficient : ℝ) : Prop :=
  ∀ (pi : V →ₗ[ℂ] U) (qi : Right →ₗ[ℂ] Left),
    (∀ u v, h₁.inner (P u) v = h₀.inner u (pi v)) →
    (∀ u v, k₁.inner (Q u) v = k₀.inner u (qi v)) →
    letI : InnerProductSpace.Core ℂ U := h₀
    letI : InnerProductSpace.Core ℂ V := h₁
    letI : InnerProductSpace.Core ℂ Left := k₀
    letI : InnerProductSpace.Core ℂ Right := k₁
    letI : NormedAddCommGroup U :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI : NormedAddCommGroup V :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI : NormedAddCommGroup Left :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI : NormedAddCommGroup Right :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI : TopologicalSpace Left :=
      (inferInstance : PseudoMetricSpace Left).toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace Right :=
      (inferInstance : PseudoMetricSpace Right).toUniformSpace.toTopologicalSpace
    letI : InnerProductSpace ℂ U := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℂ _)
    letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℂ _)
    letI : InnerProductSpace ℂ Left := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℂ _)
    letI : InnerProductSpace ℂ Right := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℂ _)
    let T := reciprocalTensorSymbol P pi Q qi
    Function.Bijective T ∧ ∀ u, ‖u‖ ≤ coefficient * ‖T u‖

-- Normalize the original finite cutoff tensor matrix and uniform inverse estimate.
open scoped Classical in
/-- Uniform inverse bounds on the original reciprocal cutoff tensor symbol. -/
def HasAssociatedSphereCutoffTensorInverseBound
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hE : SmoothHermitianMetric (n := n) (r := a) E)
    (kE : SmoothHermitianMetric (n := n) (r := a') E')
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (h : SmoothHermitianMetric (n := r) (r := d) F)
    (k : SmoothHermitianMetric (n := r) (r := e) F') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := associatedSphereChartedSpace S
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := d) F
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := e) F'
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle τ
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle τ z
    letI (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle τ z
    ∀ (hσ : σ.IsSmoothAtlas IG A) (hτ : τ.IsSmoothAtlas IG A')
      (J : AtlasBundlePresentation A) (R : AtlasQuantizationPresentation A A')
      (b : ι → B) (c : ι → OpenPartialHomeomorph B X) (_hc : ∀ i, c i ∈ atlas X B)
      (θ : ι → X → ℝ) (_hθK : ∀ i, HasCompactSupport (θ i))
      (_hθchart : ∀ i, tsupport (θ i) ⊆ (c i).target)
      (_hθbase : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (S.trivialization (b i)).baseSet)
      (b₀ : B) (c₀ : OpenPartialHomeomorph B X) (_hc₀ : c₀ ∈ atlas X B)
      (d₀ : OpenPartialHomeomorph (OrthogonalSphere r) Y)
      (_hd₀ : d₀ ∈ atlas Y (OrthogonalSphere r))
      (K : Set H) (_hK : IsCompact K)
      (_hKChart : K ⊆ (associatedSphereProductChart S b₀ c₀ d₀).target)
      (e₀ : Trivialization (EuclideanSpace ℂ (Fin d)) (π (EuclideanSpace ℂ (Fin d)) F))
      (f₀ : Trivialization (EuclideanSpace ℂ (Fin e)) (π (EuclideanSpace ℂ (Fin e)) F'))
      [MemTrivializationAtlas e₀] [MemTrivializationAtlas f₀]
      (Ky : Set (OrthogonalSphere r)) (_hKy : IsCompact Ky)
      (_hKye : Ky ⊆ d₀.source ∩ e₀.baseSet) (_hKyf : Ky ⊆ d₀.source ∩ f₀.baseSet)
      (_hKfiber : ∀ z ∈ K, (associatedSphereTrivialization S b₀
        ((associatedSphereProductChart S b₀ c₀ d₀).symm z)).2 ∈ Ky)
      (eB : Trivialization (EuclideanSpace ℂ (Fin a)) (π (EuclideanSpace ℂ (Fin a)) E))
      (fB : Trivialization (EuclideanSpace ℂ (Fin a')) (π (EuclideanSpace ℂ (Fin a')) E'))
      [MemTrivializationAtlas eB] [MemTrivializationAtlas fB],
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      letI := linearModelChartedSpace split.symm Z
      let AD := associatedSphereSmoothBundleAtlas S A σ hσ
      let AD' := associatedSphereSmoothBundleAtlas S A' τ hτ
      let CP := associatedSphereProductChart S b₀ c₀ d₀
      let t := fun i ↦ associatedSphereTrivialization S (b i)
      let L := fun j ↦ (R.patch j).toPiece (nativeAtlasGlobalSymbol 1 q)
      let Ci := fun i j ↦ associatedSphereProductChart S (b i) (c i) (L j).chart
      let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
      let x := fun z : H ↦ base (CP.symm z)
      let weight := fun i (z : Z) ↦
        if z ∈ (t i).source ∧ (t i z).1 ∈ (c i).source then θ i (c i (t i z).1) else 0
      (∀ z ∈ K, x z ∈ eB.baseSet ∩ fB.baseSet) →
      (∀ z ∈ K, ∑ i, weight i (CP.symm z) = 1) →
      ∃ ε₀ R₀ M : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < R₀ ∧ 0 ≤ M ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z ∈ K, ∀ ξ η, R₀ ≤ ‖ξ‖ + ‖η‖ →
          let coefficient : ℝ := M / (1 + ‖ξ‖ + ‖η‖)
          let pre := CP.symm z
          let Ξ := covectorFromChart CP pre (split.symm (ξ, η))
          let P := PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol
            (S := S) (E := E) (E' := E') (A := A) C J ε pre Ξ
          let cov := fun i j ↦ split (covectorInChart (Ci i j) pre Ξ)
          let factor := fun i j ↦ atlasAssociatedVerticalCutoffFactor AD AD'
            (b i, (L j).input.frameIndex) (b i, (L j).output.frameIndex) (Ci i j) pre
            ((L j).symbol ((L j).chart (t i pre).2) (cov i j).2)
            (θ i (c i (t i pre).1)) ((L j).input.cutoff ((L j).chart (t i pre).2))
            ((L j).output.cutoff ((L j).chart (t i pre).2))
            (productFrequencyCutoff ε ‖(cov i j).2‖ ‖(cov i j).1‖)
          let Q := ∑ i, ∑ j, factor i j
          let h₀ := hE.toCore (x z)
          let h₁ := kE.toCore (x z)
          let k₀ := associatedEquivariantMetricCore S.toIsPrincipalBundle σ
            h.toContinuousHermitianMetric pre
          let k₁ := associatedEquivariantMetricCore S.toIsPrincipalBundle τ
            k.toContinuousHermitianMetric pre
          ∀ (pi : E' (x z) →ₗ[ℂ] E (x z)) (qi : D' pre →ₗ[ℂ] D pre),
            (∀ u v, h₁.inner (P u) v = h₀.inner u (pi v)) →
            (∀ u v, k₁.inner (Q u) v = k₀.inner u (qi v)) →
            letI : Module ℂ (E (x z)) := inferInstance
            letI : Module ℂ (E' (x z)) := inferInstance
            letI : InnerProductSpace.Core ℂ (E (x z)) := h₀
            letI : InnerProductSpace.Core ℂ (E' (x z)) := h₁
            letI : InnerProductSpace.Core ℂ (D pre) := k₀
            letI : InnerProductSpace.Core ℂ (D' pre) := k₁
            letI : NormedAddCommGroup (E (x z)) :=
              InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
            letI : NormedAddCommGroup (E' (x z)) :=
              InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
            letI : NormedAddCommGroup (D pre) :=
              InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
            letI : NormedAddCommGroup (D' pre) :=
              InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
            letI : TopologicalSpace (D pre) :=
              (inferInstance : PseudoMetricSpace (D pre)).toUniformSpace.toTopologicalSpace
            letI : TopologicalSpace (D' pre) :=
              (inferInstance : PseudoMetricSpace (D' pre)).toUniformSpace.toTopologicalSpace
            letI : InnerProductSpace ℂ (E (x z)) := InnerProductSpace.ofCore
              (inferInstance : PreInnerProductSpace.Core ℂ _)
            letI : InnerProductSpace ℂ (E' (x z)) := InnerProductSpace.ofCore
              (inferInstance : PreInnerProductSpace.Core ℂ _)
            letI : InnerProductSpace ℂ (D pre) := InnerProductSpace.ofCore
              (inferInstance : PreInnerProductSpace.Core ℂ _)
            letI : InnerProductSpace ℂ (D' pre) := InnerProductSpace.ofCore
              (inferInstance : PreInnerProductSpace.Core ℂ _)
            let T := reciprocalTensorSymbol P pi Q qi
            Function.Bijective T ∧ ∀ u, ‖u‖ ≤ coefficient * ‖T u‖

open scoped Classical in
/-- The original finite cutoff tensor matrix has a uniform inverse lower bound. -/
theorem exists_associatedSphereCutoffTensorSymbol_inverse_bound
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C.baseOperator.IsElliptic)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (hE : SmoothHermitianMetric (n := n) (r := a) E)
    (kE : SmoothHermitianMetric (n := n) (r := a') E')
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hq : ∀ g : G, equivariantGlobalSymbolLinearMap IG σ τ g q.val = q.val)
    (hEll : IsEllipticFullGlobalSymbol (r := d) (q := e) F F' 1 q.val)
    (g : SmoothCotangentMetric (n := r) (M := OrthogonalSphere r))
    (h : SmoothHermitianMetric (n := r) (r := d) F)
    (k : SmoothHermitianMetric (n := r) (r := e) F')
    (hInvariant : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (g : G) (y : OrthogonalSphere r) (u v : F y),
      h.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = h.pairing y u v)
    (kInvariant : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (g : G) (y : OrthogonalSphere r) (u v : F' y),
      k.pairing (g • y) (τ.linearMap g y u) (τ.linearMap g y v) = k.pairing y u v) :
    HasAssociatedSphereCutoffTensorInverseBound (ι := ι) S σ τ E E' C hE kE q h k := by
  classical
  unfold HasAssociatedSphereCutoffTensorInverseBound
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := associatedSphereChartedSpace S
  intro A A' D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle τ z
  let (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle τ z
  intro hσ hτ J R b c hc θ hθK hθchart hθbase b₀ c₀ hc₀ d₀ hd₀ K hK hKChart
    e₀ f₀ _ _ Ky hKy hKye hKyf hKfiber eB fB _ _ split
  let := linearModelChartedSpace split.symm Z
  intro AD AD' CP t L Ci base x weight hframe hpartition
  -- Choose both cone estimates before the point, the covector or any reverse map.
  obtain ⟨εH, δH, RH, MH, hεH, hεHone, hδH, hRH, hMH, hhorizontal⟩ :=
    C.exists_horizontalCutoffFullSymbol_conic_metric_inverse_bound S E E' A hC J gB hE kE
      b₀ c₀ hc₀ d₀ hd₀ eB fB K hK hKChart hframe
  obtain ⟨δ, εV, RV, MV, hδ, hδle, hεV, hεVone, hRV, hMV, hvertical⟩ :=
    exists_associatedSphereVerticalCutoffFullSymbol_inverse_bound S σ τ q hq hEll g h k
      hInvariant kInvariant hσ hτ R b c hc θ hθK hθchart hθbase
      b₀ c₀ hc₀ d₀ hd₀ K hK hKChart e₀ f₀ Ky hKy hKye hKyf hKfiber δH hδH hpartition
  let ε₀ := min εH εV
  let R₀ := (1 + δ) * RH + (1 + δ⁻¹) * RV + 1
  let M₀ := (MH + 1) * (1 + δ) + (MV + 1) * (1 + δ⁻¹)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  refine ⟨ε₀, R₀, 2 * M₀, lt_min hεH hεV,
    (min_le_left _ _).trans hεHone, hR₀, by positivity, ?_⟩
  intro ε hε hεle z hz ξ η hlarge coefficient pre Ξ P cov factor Q h₀ h₁ k₀ k₁
    pi qi hpi hqi
  let χ (i : Fin C.size) (j : Fin J.size) :=
    split (covectorInChart
      (associatedSphereProductChart S (C.center i) (C.piece i).chart (J.chart j)) pre Ξ)
  let pc := ∑ i, ∑ j,
    ((J.cutoff j (associatedSphereTrivialization S (C.center i) pre).2 *
      productFrequencyCutoff ε ‖(χ i j).1‖ ‖(χ i j).2‖ : ℝ) : ℂ) •
      (C.piece i).globalSymbolFunction (x z)
        (covectorFromChart (C.piece i).chart (x z) (χ i j).1)
  have hpc : pc.toLinearMap = P := by
    simp only [pc, P, PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol, χ,
      ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul]
    rfl
  let eb := (eB.continuousLinearEquivAt ℂ (x z) (hframe z hz).1).toLinearEquiv
  let fb := (fB.continuousLinearEquivAt ℂ (x z) (hframe z hz).2).toLinearEquiv
  let _ : Module ℂ (E (x z)) := inferInstance
  let _ : Module ℂ (E' (x z)) := inferInstance
  let : InnerProductSpace.Core ℂ (E (x z)) := h₀
  let : InnerProductSpace.Core ℂ (E' (x z)) := h₁
  let : InnerProductSpace.Core ℂ (D pre) := k₀
  let : InnerProductSpace.Core ℂ (D' pre) := k₁
  let : NormedAddCommGroup (E (x z)) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : NormedAddCommGroup (E' (x z)) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : NormedAddCommGroup (D pre) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : NormedAddCommGroup (D' pre) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : TopologicalSpace (D pre) :=
    (inferInstance : PseudoMetricSpace (D pre)).toUniformSpace.toTopologicalSpace
  let : TopologicalSpace (D' pre) :=
    (inferInstance : PseudoMetricSpace (D' pre)).toUniformSpace.toTopologicalSpace
  let : InnerProductSpace ℂ (E (x z)) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ _)
  let : InnerProductSpace ℂ (E' (x z)) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ _)
  let : InnerProductSpace ℂ (D pre) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ _)
  let : InnerProductSpace ℂ (D' pre) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ _)
  intro T
  let : FiniteDimensional ℂ (E (x z)) := .of_injective eb.toLinearMap eb.injective
  let : FiniteDimensional ℂ (E' (x z)) := .of_injective fb.toLinearMap fb.injective
  let ef := AD.frameLinearEquiv (AD.covers pre).choose pre (AD.covers pre).choose_spec
  let ff := AD'.frameLinearEquiv (AD'.covers pre).choose pre (AD'.covers pre).choose_spec
  let : FiniteDimensional ℂ (D pre) := .of_injective ef.toLinearMap ef.injective
  let : FiniteDimensional ℂ (D' pre) := .of_injective ff.toLinearMap ff.injective
  let p : E (x z) →L[ℂ] E' (x z) := P.toContinuousLinearMap
  let q₀ : D pre →L[ℂ] D' pre := Q.toContinuousLinearMap
  have hden : 0 < 1 + ‖ξ‖ + ‖η‖ := by positivity
  have hthreshold := splitCone_thresholds hδ hRH.le hRV.le hlarge
  -- The cone estimates overlap because the vertical threshold is at most the horizontal threshold.
  -- Thus one actual factor controls every ray.
  have hfactor : (p.IsInvertible ∧ ‖p.inverse‖ ≤ M₀ / (1 + ‖ξ‖ + ‖η‖)) ∨
      (q₀.IsInvertible ∧ ‖q₀.inverse‖ ≤ M₀ / (1 + ‖ξ‖ + ‖η‖)) := by
    by_cases hcone : ‖η‖ ≤ δ * ‖ξ‖
    · left
      have hξ : RH ≤ ‖ξ‖ := hthreshold.1 hcone
      have hb := hhorizontal ε hε (hεle.trans (min_le_left _ _)) z hz ξ η hξ
        (hcone.trans (mul_le_mul_of_nonneg_right hδle (norm_nonneg ξ)))
      change Function.Bijective pc ∧ ∀ u, (h₀.inner u u).re ≤
        MH / (1 + ‖ξ‖) ^ 2 * (h₁.inner (pc u) (pc u)).re at hb
      have hb' : Function.Bijective P ∧ ∀ u, (h₀.inner u u).re ≤
          MH / (1 + ‖ξ‖) ^ 2 * (h₁.inner (P u) (P u)).re := by
        rw [← hpc]
        exact hb
      have hix (v : E (x z)) : (h₀.inner v v).re = ‖v‖ ^ 2 :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
      have hiy (v : E' (x z)) : (h₁.inner v v).re = ‖v‖ ^ 2 :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
      obtain ⟨hp, hpinv⟩ := isInvertible_and_norm_inverse_le_of_sq_le
        P hb'.1 MH (1 + ‖ξ‖) hMH (by positivity)
        (fun v ↦ by simpa only [hix, hiy] using hb'.2 v)
      exact ⟨hp, hpinv.trans (div_le_of_cone (norm_nonneg ξ) (norm_nonneg η) hδ.le hMH hMV hcone)⟩
    · right
      have hcone' : δ * ‖ξ‖ ≤ ‖η‖ := (lt_of_not_ge hcone).le
      have hη : RV ≤ ‖η‖ := hthreshold.2 hcone'
      have hb := hvertical ε hε (hεle.trans (min_le_right _ _)) z hz ξ η hcone' hη
      change Function.Bijective Q ∧ ∀ u, (k₀.inner u u).re ≤
        MV / (1 + ‖η‖) ^ 2 * (k₁.inner (Q u) (Q u)).re at hb
      have hix (v : D pre) : (k₀.inner v v).re = ‖v‖ ^ 2 :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
      have hiy (v : D' pre) : (k₁.inner v v).re = ‖v‖ ^ 2 :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
      obtain ⟨hq₀, hqinv⟩ := isInvertible_and_norm_inverse_le_of_sq_le
        Q hb.1 MV (1 + ‖η‖) hMV (by positivity)
        (fun v ↦ by simpa only [hix, hiy] using hb.2 v)
      refine ⟨hq₀, hqinv.trans ?_⟩
      have hξ : ‖ξ‖ ≤ δ⁻¹ * ‖η‖ := (le_inv_mul_iff₀ hδ).mpr hcone'
      have hbound := div_le_of_cone (norm_nonneg η) (norm_nonneg ξ)
        (inv_nonneg.mpr hδ.le) hMV hMH hξ
      rw [inv_inv, add_right_comm 1 ‖η‖ ‖ξ‖, add_comm ((MV + 1) * (1 + δ⁻¹))] at hbound
      exact hbound
  have hbound := reciprocalTensorSymbol_bijective_and_lower_bound P pi Q qi hpi hqi
    (M₀ / (1 + ‖ξ‖ + ‖η‖)) (div_nonneg hM₀ hden.le) hfactor
  have hcoef : 2 * (M₀ / (1 + ‖ξ‖ + ‖η‖)) = coefficient := (mul_div_assoc _ _ _).symm
  exact ⟨hbound.1, fun u ↦ (hbound.2 u).trans_eq (congrArg (· * ‖T u‖) hcoef)⟩

end AtiyahSinger
