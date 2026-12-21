/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffRecovery
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalFullSymbolInverse

/-!
# Quantitative ellipticity of the actual finite vertical cutoff factor

Public module ID: M0219.

The original base cutoffs and fixed sphere quantization patches have one
common saturation cone on a compact target window. Their actual finite sum
then recovers the same canonical descended full symbol. The original
invariant metrics and the target's normalized principal representative give
its quantitative inverse bound, uniformly before epsilon, point and covector.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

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

-- Normalize the equivariant vertical cutoff factors and their original inverse bound.
open scoped Classical in
/-- The actual vertical cutoff factor has the original uniform metric inverse bound in a cone. -/
theorem exists_associatedSphereVerticalCutoffFullSymbol_inverse_bound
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
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := associatedSphereChartedSpace S
    let _a := (existsUnique_associatedSphereVerticalFullSymbol S σ τ q.val hq).choose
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
      (R : AtlasQuantizationPresentation A A')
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
      (δ₀ : ℝ) (_hδ₀ : 0 < δ₀),
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      letI := linearModelChartedSpace split.symm Z
      let AD := associatedSphereSmoothBundleAtlas S A σ hσ
      let AD' := associatedSphereSmoothBundleAtlas S A' τ hτ
      let CP := associatedSphereProductChart S b₀ c₀ d₀
      let t := fun i ↦ associatedSphereTrivialization S (b i)
      let L := fun j ↦ (R.patch j).toPiece (nativeAtlasGlobalSymbol 1 q)
      let Ci := fun i j ↦ associatedSphereProductChart S (b i) (c i) (L j).chart
      let weight := fun i (z : Z) ↦
        if z ∈ (t i).source ∧ (t i z).1 ∈ (c i).source then
          θ i (c i (t i z).1) else 0
      (∀ z ∈ K, ∑ i, weight i (CP.symm z) = 1) →
      ∃ δ ε₀ R₀ M : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < R₀ ∧ 0 ≤ M ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z ∈ K, ∀ ξ η, δ * ‖ξ‖ ≤ ‖η‖ → R₀ ≤ ‖η‖ →
          let coefficient : ℝ := M / (1 + ‖η‖) ^ 2
          let pre := CP.symm z
          let Ξ := covectorFromChart CP pre (split.symm (ξ, η))
          let cov := fun i j ↦ split (covectorInChart (Ci i j) pre Ξ)
          let factor := fun i j ↦ atlasAssociatedVerticalCutoffFactor AD AD'
            (b i, (L j).input.frameIndex) (b i, (L j).output.frameIndex) (Ci i j) pre
            ((L j).symbol ((L j).chart (t i pre).2) (cov i j).2)
            (θ i (c i (t i pre).1)) ((L j).input.cutoff ((L j).chart (t i pre).2))
            ((L j).output.cutoff ((L j).chart (t i pre).2))
            (productFrequencyCutoff ε ‖(cov i j).2‖ ‖(cov i j).1‖)
          let Q := ∑ i, ∑ j, factor i j
          Function.Bijective Q ∧ ∀ u : D pre,
            ((associatedEquivariantMetricCore S.toIsPrincipalBundle σ
              h.toContinuousHermitianMetric pre).inner u u).re ≤ coefficient *
                ((associatedEquivariantMetricCore S.toIsPrincipalBundle τ
                  k.toContinuousHermitianMetric pre).inner (Q u) (Q u)).re := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := associatedSphereChartedSpace S
  let a := (existsUnique_associatedSphereVerticalFullSymbol S σ τ q.val hq).choose
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := d) F
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := e) F'
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle τ
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle τ z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle τ z
  change ∀ (hσ : σ.IsSmoothAtlas IG A) (hτ : τ.IsSmoothAtlas IG A'), _
  intro hσ hτ R b c hc θ hθK hθchart hθbase b₀ c₀ hc₀ d₀ hd₀ K hK hKChart
    e₀ f₀ _ _ Ky hKy hKye hKyf hKfiber δ₀ hδ₀ split
  let := linearModelChartedSpace split.symm Z
  intro _ _ CP _ _ _ _ hpartition
  obtain ⟨R₀, M, hR₀, hM, hinverse⟩ :=
    exists_associatedSphereVerticalFullSymbol_inverse_bound S σ τ q hq hEll g h k
      hInvariant kInvariant b₀ c₀ hc₀ d₀ hd₀ e₀ f₀ Ky hKy hKye hKyf
  have recovered := exists_associatedSphereVerticalCutoffFullSymbol_eq_in_cone
    (ι := ι) S σ τ q hq hσ hτ R b c hc θ hθK hθchart hθbase b₀ c₀ hc₀ d₀ hd₀
    K hK hKChart δ₀ hδ₀
  obtain ⟨δ, ε₀, hδ, hδle, hε₀, hε₀one, hrecovery⟩ := recovered hpartition
  refine ⟨δ, ε₀, R₀, M, hδ, hδle, hε₀, hε₀one, hR₀, hM, ?_⟩
  intro ε hε hεle z hz ξ η hcone hη coefficient pre Ξ cov factor Q
  have heq : Q = a pre (Ξ.comp split.symm.toContinuousLinearMap) :=
    hrecovery ε hε hεle z hz ξ η hcone
  -- The same normalized target representative transfers the canonical vertical inverse estimate.
  rw [heq]
  let t₀ := associatedSphereTrivialization S b₀
  have hpre : pre ∈ CP.source := CP.map_target (hKChart hz)
  have hpt : pre ∈ t₀.source := hpre.1.1
  have hpc : (t₀ pre).1 ∈ c₀.source := hpre.1.2.1
  obtain ⟨p₀, hp₀, hpb₀, hg₀, hrep⟩ :=
    exists_associatedSphere_unitChartRepresentative S b₀ pre hpt
  let y₀ := (t₀ pre).2
  have hb := hinverse p₀ hpb₀ hg₀ (hp₀.symm ▸ hpc)
    y₀ (hKfiber z hz) ξ η hη
  let hproperty (z' : Z) : Prop :=
    let Ξ' := covectorFromChart CP z' (split.symm (ξ, η))
    let Q' := a z' (Ξ'.comp split.symm.toContinuousLinearMap)
    Function.Bijective Q' ∧ ∀ u : D z',
      ((associatedEquivariantMetricCore S.toIsPrincipalBundle σ
        h.toContinuousHermitianMetric z').inner u u).re ≤ coefficient *
          ((associatedEquivariantMetricCore S.toIsPrincipalBundle τ
            k.toContinuousHermitianMetric z').inner (Q' u) (Q' u)).re
  have hvalue : hproperty (associatedBundleMk G P (OrthogonalSphere r) p₀ y₀) := hb
  change hproperty pre
  exact hrep ▸ hvalue

end AtiyahSinger
