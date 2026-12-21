/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedCutoffTensorHomotopy
public import LeanPool.AtiyahSinger.Analysis.FiniteCotangentChartExterior
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereCompactChartCover

/-!
# One global exterior for the original cutoff tensor homotopy

Public module ID: M0087.

The original compact associated sphere bundle admits finitely many product
windows subordinate to the original base and sphere frames. The local inverse
estimates then share one positive cutoff parameter. A fixed cotangent metric
converts their coordinate radii into one global radius for the entire affine
path. All four factors, adjoint pairings, and the supplied horizontal lift are
retained. The original full vertical covector is not deformed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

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

variable [CompactSpace
  (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

-- Normalize the original affine tensor path beyond the common global metric radius.
open scoped Classical in
/-- Invertibility of the original affine tensor path beyond a global metric radius. -/
def HasAssociatedSphereCutoffTensorGlobalAffineInverse
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (hE : SmoothHermitianMetric (n := n) (r := a) E)
    (kE : SmoothHermitianMetric (n := n) (r := a') E')
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hq : ∀ g : G, equivariantGlobalSymbolLinearMap IG σ τ g q.val = q.val)
    (h : SmoothHermitianMetric (n := r) (r := d) F)
    (k : SmoothHermitianMetric (n := r) (r := e) F') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := associatedSphereChartedSpace S
    let vertical := (existsUnique_associatedSphereVerticalFullSymbol S σ τ q.val hq).choose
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
      (_hθbase : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (S.trivialization (b i)).baseSet),
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      letI := associatedSphereIsManifold S
      letI := linearModelChartedSpace split.symm Z
      letI := isManifold_linearModelChartedSpace split.symm Z
      let lift (z : Z) := split.symm.toContinuousLinearMap.comp (ℋ.lift z)
      let AD := associatedSphereSmoothBundleAtlas S A σ hσ
      let AD' := associatedSphereSmoothBundleAtlas S A' τ hτ
      let t := fun i ↦ associatedSphereTrivialization S (b i)
      let L := fun j ↦ (R.patch j).toPiece (nativeAtlasGlobalSymbol 1 q)
      let Ci := fun i j ↦ associatedSphereProductChart S (b i) (c i) (L j).chart
      let CH := fun i j ↦ associatedSphereProductChart S (C.center i) (C.piece i).chart (J.chart j)
      let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
      let weight := fun i (z : Z) ↦
        if z ∈ (t i).source ∧ (t i z).1 ∈ (c i).source then θ i (c i (t i z).1) else 0
      let claim (ε : ℝ) (s : unitInterval) (pre : Z)
          (Ξ : CotangentFiber (n := n + r) pre) : Prop :=
        let covH := fun i j ↦ split (covectorInChart (CH i j) pre Ξ)
        let Pε := (∑ i, ∑ j,
          ((J.cutoff j (associatedSphereTrivialization S (C.center i) pre).2 *
            productFrequencyCutoff ε ‖(covH i j).1‖ ‖(covH i j).2‖ : ℝ) : ℂ) •
              (C.piece i).globalSymbolFunction (base pre)
                (covectorFromChart (C.piece i).chart (base pre) (covH i j).1)).toLinearMap
        let P₀ := ((∑ i, (C.piece i).globalSymbol).val (base pre)
          (Ξ.comp (lift pre))).toLinearMap
        let P := (1 - (s : ℂ)) • P₀ + (s : ℂ) • Pε
        let cov := fun i j ↦ split (covectorInChart (Ci i j) pre Ξ)
        let factor := fun i j ↦
          if hz : pre ∈ (Ci i j).source ∩
              (AD.chart (b i, (L j).input.frameIndex)).baseSet ∩
              (AD'.chart (b i, (L j).output.frameIndex)).baseSet then
            let eIn := (AD.frameLinearEquiv (b i, (L j).input.frameIndex) pre hz.1.2).trans
              (EuclideanSpace.equiv (Fin (A.rank (L j).input.frameIndex)) ℂ).symm.toLinearEquiv
            let eOut := (AD'.frameLinearEquiv (b i, (L j).output.frameIndex) pre hz.2).trans
              (EuclideanSpace.equiv (Fin (A'.rank (L j).output.frameIndex)) ℂ).symm.toLinearEquiv
            ((θ i (c i (t i pre).1) * (L j).input.cutoff ((L j).chart (t i pre).2) *
              (L j).output.cutoff ((L j).chart (t i pre).2) *
              productFrequencyCutoff ε ‖(cov i j).2‖ ‖(cov i j).1‖ : ℝ) : ℂ) •
                (eOut.symm.toLinearMap.comp
                  (((L j).symbol ((L j).chart (t i pre).2) (cov i j).2).toLinearMap.comp
                    eIn.toLinearMap))
          else (0 : D pre →ₗ[ℂ] D' pre)
        let Qε := ∑ i, ∑ j, factor i j
        let Q₀ := vertical pre (Ξ.comp split.symm.toContinuousLinearMap)
        let Q := (1 - (s : ℂ)) • Q₀ + (s : ℂ) • Qε
        let h₀ := hE.toCore (base pre)
        let h₁ := kE.toCore (base pre)
        let k₀ := associatedEquivariantMetricCore S.toIsPrincipalBundle σ
          h.toContinuousHermitianMetric pre
        let k₁ := associatedEquivariantMetricCore S.toIsPrincipalBundle τ
          k.toContinuousHermitianMetric pre
        ∀ (pi : E' (base pre) →ₗ[ℂ] E (base pre)) (qi : D' pre →ₗ[ℂ] D pre),
          (∀ u v, h₁.inner (P u) v = h₀.inner u (pi v)) →
          (∀ u v, k₁.inner (Q u) v = k₀.inner u (qi v)) →
          Function.Bijective (reciprocalTensorSymbol P pi Q qi)
      ∀ gZ : SmoothCotangentMetric (n := n + r) (M := Z),
      (∀ z : Z, ∑ i, weight i z = 1) →
      ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < R₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (s : unitInterval),
          ∀ (pre : Z) (Ξ : CotangentFiber (n := n + r) pre), R₀ ≤ gZ.length pre Ξ →
          claim ε s pre Ξ

open scoped Classical in
/-- The original affine tensor path is invertible beyond one fixed global metric radius. -/
theorem exists_associatedSphereCutoffTensorSymbol_global_affine_bijective
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C.baseOperator.IsElliptic)
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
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
    HasAssociatedSphereCutoffTensorGlobalAffineInverse (ι := ι) S σ τ E E' C ℋ hE kE q hq h k := by
  classical
  unfold HasAssociatedSphereCutoffTensorGlobalAffineInverse
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := associatedSphereChartedSpace S
  intro vertical A A' D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle τ z
  let (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle τ z
  intro hσ hτ J R b c hc θ hθK hθchart hθbase split
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro lift AD AD' t L Ci CH base weight claim gZ hpartition
  -- Each retained center supplies the actual four frames used by its local inverse estimate.
  let t₀ (z : Z) := associatedSphereTrivialization S (base z)
  let y₀ (z : Z) := (t₀ z z).2
  let eB (z : Z) := trivializationAt (EuclideanSpace ℂ (Fin a)) E (base z)
  let fB (z : Z) := trivializationAt (EuclideanSpace ℂ (Fin a')) E' (base z)
  let eF (z : Z) := trivializationAt (EuclideanSpace ℂ (Fin d)) F (y₀ z)
  let fF (z : Z) := trivializationAt (EuclideanSpace ℂ (Fin e)) F' (y₀ z)
  let U (z : Z) : Set Z :=
    base ⁻¹' ((eB z).baseSet ∩ (fB z).baseSet) ∩
      ((t₀ z).source ∩ (t₀ z) ⁻¹' (univ ×ˢ ((eF z).baseSet ∩ (fF z).baseSet)))
  have hU (z : Z) : IsOpen (U z) :=
    (((eB z).open_baseSet.inter (fB z).open_baseSet).preimage base.continuous).inter
      ((t₀ z).toOpenPartialHomeomorph.isOpen_inter_preimage
        (isOpen_univ.prod ((eF z).open_baseSet.inter (fF z).open_baseSet)))
  have hmemU (z : Z) : z ∈ U z := by
    have htbase : (t₀ z).baseSet = (S.trivialization (base z)).baseSet :=
      (exists_associatedBundleTrivialization S.toIsPrincipalBundle
        (S.trivialization (base z)) (S.equivariant (base z))).choose_spec.1
    exact ⟨⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,
        FiberBundle.mem_baseSet_trivializationAt _ _ _⟩,
      (t₀ z).mem_source.mpr (htbase.symm ▸ S.mem_baseSet (base z)), mem_univ _,
        FiberBundle.mem_baseSet_trivializationAt _ _ _,
        FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  obtain ⟨N, point, K, hK, hKChart, hKU, hcover⟩ :=
    exists_associatedSphereProductChart_compact_cover S U hU hmemU
  let b₀ (i : Fin N) := base (point i)
  let c₀ (i : Fin N) := chartAt X (b₀ i)
  let d₀ (i : Fin N) := chartAt Y (y₀ (point i))
  let CP (i : Fin N) := associatedSphereProductChart S (b₀ i) (c₀ i) (d₀ i)
  have hKCP (i : Fin N) : K i ⊆ (CP i).target := hKChart i
  have hCP (i : Fin N) : CP i ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z :=
    associatedSphereProductChart_mem_maximalAtlas S (b₀ i) (c₀ i) (chart_mem_atlas X _)
      (d₀ i) (chart_mem_atlas Y _)
  let fiber (i : Fin N) (z : H) := (t₀ (point i) ((CP i).symm z)).2
  let Ky (i : Fin N) : Set (OrthogonalSphere r) := fiber i '' K i
  have hKy (i : Fin N) : IsCompact (Ky i) := by
    apply (hK i).image_of_continuousOn
    exact continuous_snd.comp_continuousOn
      ((t₀ (point i)).toOpenPartialHomeomorph.continuousOn.comp
        ((CP i).symm.continuousOn.mono (hKCP i))
        (fun z hz ↦ ((CP i).map_target (hKCP i hz)).1.1))
  have hKye (i : Fin N) : Ky i ⊆ (d₀ i).source ∩ (eF (point i)).baseSet := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨((CP i).map_target (hKCP i hz)).1.2.2, (hKU i z hz).2.2.2.1⟩
  have hKyf (i : Fin N) : Ky i ⊆ (d₀ i).source ∩ (fF (point i)).baseSet := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨((CP i).map_target (hKCP i hz)).1.2.2, (hKU i z hz).2.2.2.2⟩
  have hKfiber (i : Fin N) (z : H) (hz : z ∈ K i) : fiber i z ∈ Ky i := ⟨z, hz, rfl⟩
  have hframe (i : Fin N) (z : H) (hz : z ∈ K i) :
      base ((CP i).symm z) ∈ (eB (point i)).baseSet ∩ (fB (point i)).baseSet :=
    (hKU i z hz).1
  -- All windows use the same original finite families and the same full vertical symbol.
  have hlocal (i : Fin N) :=
    exists_associatedSphereCutoffTensorSymbol_affine_bijective S σ τ E E' C hC ℋ gB hE kE
      q hq hEll g h k hInvariant kInvariant hσ hτ J R b c hc θ hθK hθchart hθbase
      (b₀ i) (c₀ i) (chart_mem_atlas X _) (d₀ i) (chart_mem_atlas Y _)
      (K i) (hK i) (hKCP i) (eF (point i)) (fF (point i))
      (Ky i) (hKy i) (hKye i) (hKyf i) (hKfiber i)
      (eB (point i)) (fB (point i)) (hframe i) (fun z _ ↦ hpartition ((CP i).symm z))
  choose eps rad heps _hepsOne hrad hlocal using hlocal
  let ε₀ : ℝ := (1 + ∑ i, (eps i)⁻¹)⁻¹
  have hden : 0 < 1 + ∑ i, (eps i)⁻¹ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ ↦ (inv_pos.mpr (heps i)).le))
  have hε₀ : 0 < ε₀ := inv_pos.mpr hden
  have hε₀One : ε₀ ≤ 1 := by
    apply (inv_le_one₀ hden).mpr
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ (inv_pos.mpr (heps i)).le))
  have hε₀le (i : Fin N) : ε₀ ≤ eps i := by
    have hi : (eps i)⁻¹ ≤ 1 + ∑ j, (eps j)⁻¹ :=
      (Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (heps j)).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact (inv_le_comm₀ hden (heps i)).mpr hi
  let op : ℝ := ‖split.symm.toContinuousLinearMap‖
  let bound (i : Fin N) : ℝ := (1 + op) * rad i
  obtain ⟨R₀, hR₀, hlarge⟩ := exists_metric_radius_of_cotangent_chart_cover gZ CP hCP K hK
    hKCP hcover bound
  refine ⟨ε₀, R₀, hε₀, hε₀One, hR₀, ?_⟩
  intro ε hε hεle s pre Ξ hΞ
  obtain ⟨i, hsource, hwindow, hcoord⟩ := hlarge pre Ξ hΞ
  let ν := covectorInChart (CP i) pre Ξ
  let ξ := (split ν).1
  let η := (split ν).2
  have hsplit : split.symm (ξ, η) = ν := split.symm_apply_apply ν
  have hnorm : ‖ν‖ ≤ op * (‖ξ‖ + ‖η‖) := by
    calc
      ‖ν‖ = ‖split.symm (ξ, η)‖ := congrArg norm hsplit.symm
      _ ≤ op * ‖(ξ, η)‖ := split.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ op * (‖ξ‖ + ‖η‖) := mul_le_mul_of_nonneg_left
        (by simpa only [Prod.norm_def] using
          (max_le_add_of_nonneg (norm_nonneg ξ) (norm_nonneg η))) (norm_nonneg _)
  have hfreq : rad i ≤ ‖ξ‖ + ‖η‖ := by
    change (1 + op) * rad i ≤ ‖ν‖ at hcoord
    have hr : 0 < rad i := hrad i
    nlinarith [norm_nonneg split.symm.toContinuousLinearMap]
  -- Recover the original native covector in the selected maximal chart before specializing.
  have hback : covectorFromChart (CP i) pre ν = Ξ :=
    covectorFromChart_covectorInChart_maximal (CP i) (hCP i) pre hsource Ξ
  have h : claim ε s ((CP i).symm (CP i pre))
      (covectorFromChart (CP i) ((CP i).symm (CP i pre)) (split.symm (ξ, η))) :=
    hlocal i ε hε (hεle.trans (hε₀le i)) s (CP i pre) hwindow ξ η hfreq
  rw [(CP i).left_inv hsource, hsplit, hback] at h
  exact h

open scoped Classical in
/-- The same affine inverse property with shared cutoff factors in the original base coordinates. -/
def HasAssociatedSphereNormalizedAffineInverse
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (hE : SmoothHermitianMetric (n := n) (r := a) E)
    (kE : SmoothHermitianMetric (n := n) (r := a') E')
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hq : ∀ g : G, equivariantGlobalSymbolLinearMap IG σ τ g q.val = q.val)
    (h : SmoothHermitianMetric (n := r) (r := d) F)
    (k : SmoothHermitianMetric (n := r) (r := e) F') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := associatedSphereChartedSpace S
    let vertical := (existsUnique_associatedSphereVerticalFullSymbol S σ τ q.val hq).choose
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
      (_hθbase : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (S.trivialization (b i)).baseSet),
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      letI := associatedSphereIsManifold S
      letI := linearModelChartedSpace split.symm Z
      letI := isManifold_linearModelChartedSpace split.symm Z
      let lift (z : Z) := split.symm.toContinuousLinearMap.comp (ℋ.lift z)
      let AD := associatedSphereSmoothBundleAtlas S A σ hσ
      let AD' := associatedSphereSmoothBundleAtlas S A' τ hτ
      let t := fun i ↦ associatedSphereTrivialization S (b i)
      let L := fun j ↦ (R.patch j).toPiece (nativeAtlasGlobalSymbol 1 q)
      let Ci := fun i j ↦ associatedSphereProductChart S (b i) (c i) (L j).chart
      let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
      let weight := fun i (z : Z) ↦
        if z ∈ (t i).source ∧ (t i z).1 ∈ (c i).source then θ i (c i (t i z).1) else 0
      let claim (ε : ℝ) (s : unitInterval) (pre : Z)
          (Ξ : CotangentFiber (n := n + r) pre) : Prop :=
        let Pε := PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol S E E' A C J
          ε pre Ξ
        let P₀ := ((∑ i, (C.piece i).globalSymbol).val (base pre)
          (Ξ.comp (lift pre))).toLinearMap
        let P := (1 - (s : ℂ)) • P₀ + (s : ℂ) • Pε
        let cov := fun i j ↦ split (covectorInChart (Ci i j) pre Ξ)
        let Qε := ∑ i, ∑ j, atlasAssociatedVerticalCutoffFactor AD AD'
          (b i, (L j).input.frameIndex) (b i, (L j).output.frameIndex) (Ci i j) pre
          ((L j).symbol ((L j).chart (t i pre).2) (cov i j).2)
          (θ i (c i (base pre))) ((L j).input.cutoff ((L j).chart (t i pre).2))
          ((L j).output.cutoff ((L j).chart (t i pre).2))
          (productFrequencyCutoff ε ‖(cov i j).2‖ ‖(cov i j).1‖)
        let Q₀ := vertical pre (Ξ.comp split.symm.toContinuousLinearMap)
        let Q := (1 - (s : ℂ)) • Q₀ + (s : ℂ) • Qε
        let h₀ := hE.toCore (base pre)
        let h₁ := kE.toCore (base pre)
        let k₀ := associatedEquivariantMetricCore S.toIsPrincipalBundle σ
          h.toContinuousHermitianMetric pre
        let k₁ := associatedEquivariantMetricCore S.toIsPrincipalBundle τ
          k.toContinuousHermitianMetric pre
        ∀ (pi : E' (base pre) →ₗ[ℂ] E (base pre)) (qi : D' pre →ₗ[ℂ] D pre),
          (∀ u v, h₁.inner (P u) v = h₀.inner u (pi v)) →
          (∀ u v, k₁.inner (Q u) v = k₀.inner u (qi v)) →
          Function.Bijective (reciprocalTensorSymbol P pi Q qi)
      ∀ gZ : SmoothCotangentMetric (n := n + r) (M := Z),
      (∀ z : Z, ∑ i, weight i z = 1) →
      ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < R₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (s : unitInterval),
          ∀ (pre : Z) (Ξ : CotangentFiber (n := n + r) pre), R₀ ≤ gZ.length pre Ξ →
          claim ε s pre Ξ

open scoped Classical in
/-- Normalize the finite cutoff terms without altering any original metric adjoints. -/
theorem exists_associatedSphereNormalizedAffineInverse
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C.baseOperator.IsElliptic)
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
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
    HasAssociatedSphereNormalizedAffineInverse (ι := ι) S σ τ E E' C ℋ hE kE q hq h k := by
  have raw := exists_associatedSphereCutoffTensorSymbol_global_affine_bijective
    (ι := ι) S σ τ E E'
    C hC ℋ gB hE kE q hq hEll g h k hInvariant kInvariant
  delta HasAssociatedSphereNormalizedAffineInverse
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := associatedSphereChartedSpace S
  intro vertical A A' D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle τ z
  let (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle τ z
  intro hσ hτ J R b c hc θ hθK hθchart hθbase split
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro lift AD AD' t L Ci base weight claim gZ hpartition
  obtain ⟨ε₀, R₀, hε₀, hε₀one, hR₀, hinv⟩ :=
    raw hσ hτ J R b c hc θ hθK hθchart hθbase gZ hpartition
  refine ⟨ε₀, R₀, hε₀, hε₀one, hR₀, ?_⟩
  intro ε hε hεle s pre Ξ hΞ
  let pRaw : E (base pre) →ₗ[ℂ] E' (base pre) :=
    (∑ i : Fin C.size, ∑ j : Fin J.size,
      let cov := split (covectorInChart
        (associatedSphereProductChart S (C.center i) (C.piece i).chart (J.chart j)) pre Ξ)
      ((J.cutoff j (associatedSphereTrivialization S (C.center i) pre).2 *
        productFrequencyCutoff ε ‖cov.1‖ ‖cov.2‖ : ℝ) : ℂ) •
          (C.piece i).globalSymbolFunction (base pre)
            (covectorFromChart (C.piece i).chart (base pre) cov.1)).toLinearMap
  let pf := PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol S E E' A C J ε pre Ξ
  have hp : pRaw = pf := by
    dsimp only [pRaw, pf, PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol]
    rw [ContinuousLinearMap.toLinearMap_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ContinuousLinearMap.toLinearMap_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact ContinuousLinearMap.toLinearMap_smul _ _
  let rawVertical (baseWeight : ι → ℝ) : D pre →ₗ[ℂ] D' pre :=
    ∑ i, ∑ j,
      let cov := split (covectorInChart (Ci i j) pre Ξ)
      atlasAssociatedVerticalCutoffFactor AD AD'
        (b i, (L j).input.frameIndex) (b i, (L j).output.frameIndex) (Ci i j) pre
        ((L j).symbol ((L j).chart (t i pre).2) cov.2)
        (baseWeight i) ((L j).input.cutoff ((L j).chart (t i pre).2))
        ((L j).output.cutoff ((L j).chart (t i pre).2))
        (productFrequencyCutoff ε ‖cov.2‖ ‖cov.1‖)
  have hq : rawVertical (fun i ↦ θ i (c i (t i pre).1)) =
      rawVertical (fun i ↦ θ i (c i (base pre))) := by
    dsimp only [rawVertical]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine atlasAssociatedVerticalCutoffFactor_baseCutoff_congr AD AD' _ _ (Ci i j) pre
      _ _ _ _ _ _ ?_
    intro hz
    rw [(t i).coe_fst hz.1.1]
  let p₀ := ((∑ i, (C.piece i).globalSymbol).val (base pre) (Ξ.comp (lift pre))).toLinearMap
  let q₀ := vertical pre (Ξ.comp split.symm.toContinuousLinearMap)
  let h₀ := hE.toCore (base pre)
  let h₁ := kE.toCore (base pre)
  let k₀ := associatedEquivariantMetricCore S.toIsPrincipalBundle σ
    h.toContinuousHermitianMetric pre
  let k₁ := associatedEquivariantMetricCore S.toIsPrincipalBundle τ
    k.toContinuousHermitianMetric pre
  have hRaw := hinv ε hε hεle s pre Ξ hΞ
  change ∀ (pi : E' (base pre) →ₗ[ℂ] E (base pre)) (qi : D' pre →ₗ[ℂ] D pre),
    (∀ u v, h₁.inner (((1 - (s : ℂ)) • p₀ + (s : ℂ) • pRaw) u) v = h₀.inner u (pi v)) →
    (∀ u v, k₁.inner (((1 - (s : ℂ)) • q₀ + (s : ℂ) •
      rawVertical (fun i ↦ θ i (c i (t i pre).1))) u) v = k₀.inner u (qi v)) →
    Function.Bijective (reciprocalTensorSymbol ((1 - (s : ℂ)) • p₀ + (s : ℂ) • pRaw) pi
      ((1 - (s : ℂ)) • q₀ + (s : ℂ) • rawVertical (fun i ↦ θ i (c i (t i pre).1))) qi) at hRaw
  rw [hp, hq] at hRaw
  exact hRaw

end AtiyahSinger
