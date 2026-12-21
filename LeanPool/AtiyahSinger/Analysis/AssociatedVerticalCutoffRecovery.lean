/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedProductCovectorCoordinates
public import LeanPool.AtiyahSinger.Analysis.AssociatedProductFiniteCotangentBounds
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCovectorRestriction
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalFullSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalFullSymbolSaturation
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasPseudodifferential
public import LeanPool.AtiyahSinger.Analysis.SplitCotangentCutoffSaturation

/-!
# Exact recovery of the descended vertical full symbol

Public module ID: M0220.

On a supplied compact chart window, all active members of the original
finite base partition and sphere quantization presentation share a small
vertical cone. The actual frequency cutoffs equal one there, and the finite
sum is the canonical descended full symbol on the same total covector.

This provides the vertical endpoint identity for the supported affine
homotopy. No ellipticity or large-frequency restriction is needed for this
identity, and all mixed source covector coordinates are retained.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

private theorem sum_eq_of_real_partition {ι U : Type*} [Fintype ι]
    [AddCommMonoid U] [Module ℂ U] (term : ι → U) (weight : ι → ℝ) (v : U)
    (hterm : ∀ i, term i = (weight i : ℂ) • v) (hweight : (∑ i, weight i) = 1) :
    (∑ i, term i) = v := by
  have hcast : (∑ i, (weight i : ℂ)) = 1 := by exact_mod_cast hweight
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_smul, hcast, one_smul]

attribute [local instance] continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology

open scoped Classical in
/-- A vertical summand uses the original coordinate symbol and frame-overlap guard. -/
def atlasAssociatedVerticalCutoffFactor {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := m) E) (B : SmoothComplexBundleAtlas (n := m) F)
    (i : A.Index) (j : B.Index) (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m)))
    (z : M) (value : EuclideanSpace ℂ (Fin (A.rank i)) →L[ℂ] EuclideanSpace ℂ (Fin (B.rank j)))
    (baseCutoff inputCutoff outputCutoff frequency : ℝ) : E z →ₗ[ℂ] F z :=
  if hz : z ∈ c.source ∩ (A.chart i).baseSet ∩ (B.chart j).baseSet then
    let input := A.euclideanFrameLinearEquiv i z hz.1.2
    let output := B.euclideanFrameLinearEquiv j z hz.2
    ((baseCutoff * inputCutoff * outputCutoff * frequency : ℝ) : ℂ) •
      (output.symm.toLinearMap.comp (value.toLinearMap.comp input.toLinearMap))
  else 0

/-- The base cutoff matters only inside the source of the corresponding chart. -/
theorem atlasAssociatedVerticalCutoffFactor_baseCutoff_congr {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := m) E) (B : SmoothComplexBundleAtlas (n := m) F)
    (i : A.Index) (j : B.Index) (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m)))
    (z : M) (value : EuclideanSpace ℂ (Fin (A.rank i)) →L[ℂ] EuclideanSpace ℂ (Fin (B.rank j)))
    (left right input output frequency : ℝ) (h : z ∈ c.source → left = right) :
    atlasAssociatedVerticalCutoffFactor A B i j c z value left input output frequency =
      atlasAssociatedVerticalCutoffFactor A B i j c z value right input output frequency := by
  classical
  by_cases hz : z ∈ c.source
  · rw [h hz]
  · have hn : ¬ z ∈ c.source ∩ (A.chart i).baseSet ∩ (B.chart j).baseSet :=
      fun hy ↦ hz hy.1.1
    simp only [atlasAssociatedVerticalCutoffFactor, dite_eq_right hn]

/-- A vanishing base cutoff on the common frame domain makes the entire term zero. -/
theorem atlasAssociatedVerticalCutoffFactor_eq_zero {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := m) E) (B : SmoothComplexBundleAtlas (n := m) F)
    (i : A.Index) (j : B.Index) (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m)))
    (z : M) (value : EuclideanSpace ℂ (Fin (A.rank i)) →L[ℂ] EuclideanSpace ℂ (Fin (B.rank j)))
    (base input output frequency : ℝ)
    (h : z ∈ c.source ∩ (A.chart i).baseSet ∩ (B.chart j).baseSet → base = 0) :
    atlasAssociatedVerticalCutoffFactor A B i j c z value base input output frequency = 0 := by
  classical
  by_cases hz : z ∈ c.source ∩ (A.chart i).baseSet ∩ (B.chart j).baseSet
  · simp only [atlasAssociatedVerticalCutoffFactor, dite_eq_left hz, h hz, zero_mul,
      Complex.ofReal_zero, zero_smul]
  · simp only [atlasAssociatedVerticalCutoffFactor, dite_eq_right hz]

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


omit [Fintype ι] in
open scoped Classical in
private theorem exists_verticalFrequencySaturation [Finite ι]
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := associatedSphereChartedSpace S
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := d) F
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := e) F'
    ∀ (R : AtlasQuantizationPresentation A A')
      (b : ι → B) (c : ι → OpenPartialHomeomorph B X) (_hc : ∀ i, c i ∈ atlas X B)
      (θ : ι → X → ℝ) (_hθK : ∀ i, HasCompactSupport (θ i))
      (_hθchart : ∀ i, tsupport (θ i) ⊆ (c i).target)
      (_hθbase : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (S.trivialization (b i)).baseSet)
      (b₀ : B) (c₀ : OpenPartialHomeomorph B X) (_hc₀ : c₀ ∈ atlas X B)
      (d₀ : OpenPartialHomeomorph (OrthogonalSphere r) Y)
      (_hd₀ : d₀ ∈ atlas Y (OrthogonalSphere r))
      (K : Set H) (_hK : IsCompact K)
      (_hKChart : K ⊆ (associatedSphereProductChart S b₀ c₀ d₀).target)
      (δ₀ : ℝ) (_hδ₀ : 0 < δ₀),
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      letI := linearModelChartedSpace split.symm Z
      let CP := associatedSphereProductChart S b₀ c₀ d₀
      let t := fun i ↦ associatedSphereTrivialization S (b i)
      let L := fun j ↦ (R.patch j).toPiece (nativeAtlasGlobalSymbol 1 q)
      let Ci := fun i j ↦ associatedSphereProductChart S (b i) (c i) (L j).chart
      ∃ δ ε₀ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z ∈ K, ∀ ξ η, δ * ‖ξ‖ ≤ ‖η‖ →
          let pre := CP.symm z
          let Ξ := covectorFromChart CP pre (split.symm (ξ, η))
          let cov := fun i j ↦ split (covectorInChart (Ci i j) pre Ξ)
          ∀ (i : ι) (_ : pre ∈ (t i).source) (_ : (t i pre).1 ∈ (c i).source)
            (_ : θ i (c i (t i pre).1) ≠ 0) (j : Fin R.size)
            (_ : (R.patch j).weight (t i pre).2 ≠ 0),
              productFrequencyCutoff ε ‖(cov i j).2‖ ‖(cov i j).1‖ = 1 := by
  classical
  let := Fintype.ofFinite ι
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := associatedSphereChartedSpace S
  intro A A' R b c hc θ hθK hθchart hθbase b₀ c₀ hc₀ d₀ hd₀ K hK hKChart
    δ₀ hδ₀ split
  let := linearModelChartedSpace split.symm Z
  intro CP t L Ci
  -- The original product cutoff supports provide a single finite family of actual overlaps.
  let χ (ij : ι × Fin R.size) (z : H) :=
    θ ij.1 (split z).1 * (R.patch ij.2).output.cutoff (split z).2
  have hχ (ij : ι × Fin R.size) :=
    product_cutoff_support_of_homeomorph split.toHomeomorph (θ ij.1)
      (R.patch ij.2).output.cutoff (hθK ij.1) (R.patch ij.2).output.compact_support
  have hχchart (ij : ι × Fin R.size) : tsupport (χ ij) ⊆ (Ci ij.1 ij.2).target := by
    intro z hz
    have hx := ((hχ ij).1 hz).1
    have hy := ((hχ ij).1 hz).2
    have hxb := hθbase ij.1 ⟨(split z).1, hx, rfl⟩
    have htbase : (t ij.1).baseSet = (S.trivialization (b ij.1)).baseSet :=
      (exists_associatedBundleTrivialization S.toIsPrincipalBundle
        (S.trivialization (b ij.1)) (S.equivariant (b ij.1))).choose_spec.1
    have htarg : ((c ij.1).symm (split z).1, (R.patch ij.2).chart.symm (split z).2) ∈
        (t ij.1).target := (t ij.1).mem_target.mpr (htbase.symm ▸ hxb)
    exact ⟨Set.mem_univ _, ⟨hθchart ij.1 hx, ((R.patch ij.2).output.support_subset hy).1⟩,
      htarg⟩
  let support (ij : ι × Fin R.size) := (Ci ij.1 ij.2).symm '' tsupport (χ ij)
  have hs (ij : ι × Fin R.size) : IsCompact (support ij) :=
    (hχ ij).2.image_of_continuousOn ((Ci ij.1 ij.2).continuousOn_symm.mono (hχchart ij))
  have hsChart (ij : ι × Fin R.size) : support ij ⊆ (Ci ij.1 ij.2).source := by
    rintro z ⟨x, hx, rfl⟩
    exact (Ci ij.1 ij.2).map_target (hχchart ij hx)
  let e := fun ij : ι × Fin R.size ↦ (Ci ij.1 ij.2).symm.trans CP
  let pr := (ContinuousLinearMap.fst ℝ X Y).comp split.toContinuousLinearMap
  let qr := (ContinuousLinearMap.snd ℝ X Y).comp split.toContinuousLinearMap
  let inx := split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X Y)
  let iny := split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X Y)
  obtain ⟨D₀, hD₀, hbound⟩ := exists_associatedSphereProductChart_finite_cotangent_block_bounds S
    (fun ij : ι × Fin R.size ↦ b ij.1) (fun ij ↦ c ij.1) (fun ij ↦ hc ij.1)
    (fun ij ↦ (R.patch ij.2).chart) (fun ij ↦ (R.patch ij.2).chart_mem_atlas)
    b₀ c₀ hc₀ d₀ hd₀ support hs hsChart K hK hKChart
  let Active := { iz : (ι × Fin R.size) × H //
    iz.2 ∈ K ∧ CP.symm iz.2 ∈ support iz.1 }
  let A₀ (iz : Active) :=
    (fderiv ℝ ((c iz.val.1.1).symm.trans c₀) (pr ((e iz.val.1).symm iz.val.2))).adjoint
  let B₀ (iz : Active) :=
    (qr.comp ((fderiv ℝ (e iz.val.1) ((e iz.val.1).symm iz.val.2)).comp inx)).adjoint
  let V₀ (iz : Active) :=
    (qr.comp ((fderiv ℝ (e iz.val.1) ((e iz.val.1).symm iz.val.2)).comp iny)).adjoint
  have hactive (iz : Active) :
      ‖A₀ iz‖ ≤ D₀ ∧ (∀ ξ, ‖ξ‖ ≤ D₀ * ‖A₀ iz ξ‖) ∧ ‖B₀ iz‖ ≤ D₀ ∧
        ‖V₀ iz‖ ≤ D₀ ∧ ∀ η, ‖η‖ ≤ D₀ * ‖V₀ iz η‖ :=
    hbound iz.val.1 iz.val.2 iz.property.1 iz.property.2
  obtain ⟨δ, ε₀, hδ, hδle, hε₀, hε₀one, hsaturate⟩ :=
    exists_productCutoffHomotopyWeight_eq_one_in_split_cones A₀ B₀ V₀ D₀ δ₀ hD₀ hδ₀
      (fun iz ↦ (hactive iz).1) (fun iz ↦ (hactive iz).2.1)
      (fun iz ↦ (hactive iz).2.2.1) (fun iz ↦ (hactive iz).2.2.2.1)
      (fun iz ↦ (hactive iz).2.2.2.2)
  refine ⟨δ, ε₀, hδ, hδle, hε₀, hε₀one, ?_⟩
  intro ε hε hεle z hz ξ η hcone pre Ξ cov i hzt hxc hθ j hw
  let y := (t i pre).2
  change (R.patch j).weight y ≠ 0 at hw
  have hy : y ∈ (R.patch j).chart.source := by
    by_contra hnot
    exact hw (by simp only [AtlasQuantizationPatch.weight, ite_eq_right hnot])
  have hout : (R.patch j).output.cutoff ((R.patch j).chart y) ≠ 0 := by
    simpa only [AtlasQuantizationPatch.weight, ite_eq_left hy] using hw
  have hsource : pre ∈ (Ci i j).source := ⟨⟨hzt, hxc, hy⟩, Set.mem_univ _⟩
  have hχ : χ (i, j) (Ci i j pre) ≠ 0 := by
    change θ i (split (split.symm ((c i (t i pre).1,
      (R.patch j).chart (t i pre).2)))).1 *
        (R.patch j).output.cutoff (split (split.symm ((c i (t i pre).1,
          (R.patch j).chart (t i pre).2)))).2 ≠ 0
    rw [split.apply_symm_apply]
    exact mul_ne_zero hθ hout
  have hsupport : pre ∈ support (i, j) :=
    ⟨Ci i j pre, subset_tsupport _ hχ, (Ci i j).left_inv hsource⟩
  let iz : Active := ⟨((i, j), z), hz, hsupport⟩
  have hcoord := covectorInChart_associatedSphereProductChart_split
    S (b i) b₀ (c i) c₀ (hc i) hc₀ (L j).chart d₀ (L j).chart_mem_atlas hd₀
      z ⟨hKChart hz, hsource⟩ ξ η
  have hfrequency : cov i j = (A₀ iz ξ + B₀ iz η, V₀ iz η) := by
    change split (covectorInChart (Ci i j) pre Ξ) = _
    rw [hcoord, split.apply_symm_apply]
  rw [hfrequency]
  have hh := (hsaturate ε hε hεle (1 : Set.Icc (0 : ℝ) 1) iz ξ η).2 hcone
  simpa only [productCutoffHomotopyWeight, show ((1 : Set.Icc (0 : ℝ) 1) : ℝ) = 1 from rfl,
    one_smul, sub_self, zero_mul, one_mul, zero_add] using hh

open scoped Classical in
/-- The original finite cutoff family recovers the same descended symbol in a refinable cone. -/
theorem exists_associatedSphereVerticalCutoffFullSymbol_eq_in_cone
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hq : ∀ g : G, equivariantGlobalSymbolLinearMap IG σ τ g q.val = q.val) :
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := associatedSphereChartedSpace S
    let a := (existsUnique_associatedSphereVerticalFullSymbol S σ τ q.val hq).choose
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
      ∃ δ ε₀ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z ∈ K, ∀ ξ η, δ * ‖ξ‖ ≤ ‖η‖ →
          let pre := CP.symm z
          let Ξ := covectorFromChart CP pre (split.symm (ξ, η))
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
          let Q := ∑ i, ∑ j, factor i j
          Q = a pre (Ξ.comp split.symm.toContinuousLinearMap) := by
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
    δ₀ hδ₀ split
  let := linearModelChartedSpace split.symm Z
  intro AD AD' CP t L Ci weight hpartition
  obtain ⟨δ, ε₀, hδ, hδle, hε₀, hε₀one, hfreq⟩ := exists_verticalFrequencySaturation S q
    R b c hc θ hθK hθchart hθbase b₀ c₀ hc₀ d₀ hd₀ K hK hKChart δ₀ hδ₀
  refine ⟨δ, ε₀, hδ, hδle, hε₀, hε₀one, ?_⟩
  intro ε hε hεle z hz ξ η hcone pre Ξ cov factor Q
  have hsat := hfreq ε hε hεle z hz ξ η hcone
  let value : D pre →ₗ[ℂ] D' pre := a pre (Ξ.comp split.symm.toContinuousLinearMap)
  change (∑ i, ∑ j, factor i j) = value
  have hpiece (i : ι) : (∑ j, factor i j) =
      (weight i pre : ℂ) • value := by
    by_cases hbase : pre ∈ (t i).source ∧ (t i pre).1 ∈ (c i).source
    · by_cases hθ : θ i (c i (t i pre).1) = 0
      · have hzero (j : Fin R.size) : factor i j = 0 := by
          dsimp only [factor]
          split_ifs <;> simp only [hθ, zero_mul, Complex.ofReal_zero, zero_smul]
        simp only [hzero, Finset.sum_const_zero, weight, ite_eq_left hbase, hθ,
          Complex.ofReal_zero, zero_smul]
      · obtain ⟨p, hp, hpb, hg, hrep⟩ :=
          exists_associatedSphere_unitChartRepresentative S (b i) pre hbase.1
        let y := (t i pre).2
        have hpc : projection p ∈ (c i).source := hp.symm ▸ hbase.2
        let w := fun j ↦ productFrequencyCutoff ε ‖(cov i j).2‖ ‖(cov i j).1‖
        have hw (j : Fin R.size) (hj : (R.patch j).weight y ≠ 0) : w j = 1 :=
          hsat i hbase.1 hbase.2 hθ j hj
        -- Every normalized gauge evaluates the same canonical map on this total covector.
        have h := associatedSphereVerticalFullSymbol_eq_saturated_finite_sum S σ τ q hq
          hσ hτ (b i) (c i) (hc i) p hpb hg hpc y R (θ i (c i (t i pre).1)) w hw pre hrep.symm Ξ
        change (∑ j, factor i j) =
          (weight i pre : ℂ) • value
        have hweight : weight i pre = θ i (c i (t i pre).1) := ite_eq_left hbase
        rw [hweight]
        exact h
    · have hzero (j : Fin R.size) : factor i j = 0 := by
        have hnot : ¬pre ∈ (Ci i j).source ∩
            (AD.chart (b i, (L j).input.frameIndex)).baseSet ∩
            (AD'.chart (b i, (L j).output.frameIndex)).baseSet := by
          intro hj
          exact hbase ⟨hj.1.1.1.1, hj.1.1.1.2.1⟩
        exact dite_eq_right hnot
      simp only [hzero, Finset.sum_const_zero, weight, ite_eq_right hbase,
        Complex.ofReal_zero, zero_smul]
  have hweights : (∑ i, weight i pre) = 1 := hpartition z hz
  exact sum_eq_of_real_partition (U := D pre →ₗ[ℂ] D' pre)
    (fun i ↦ ∑ j, factor i j) (fun i ↦ weight i pre) value hpiece hweights

end AtiyahSinger
