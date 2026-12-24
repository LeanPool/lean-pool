/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasQuantizationCutoffHomogeneity
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffRecovery
public import LeanPool.AtiyahSinger.Analysis.FiniteChartHomogeneousTail

/-!
# Homogeneous tails of the original descended vertical cutoff family

Public module ID: M0218.

Each original sphere quantization patch retains the local symbol of R(q).
Its product with the given compact base partition is supported in the same
associated product chart. Compact norm comparison supplies a common tail for
their exact finite sum under any specified upstairs cotangent metric.

The actual associated frames and the original full sphere covector remain
fixed throughout positive dilation. No arbitrary PDO representation is selected.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

private theorem smul_cutoff_preserves_dilation {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (L : V →ₗ[ℂ] W) (α β : V) (c₁ c₀ s w : ℂ)
    (h : c₁ • α = s • (c₀ • β)) :
    (w * c₁) • L α = s • ((w * c₀) • L β) := by
  have hL := congrArg L h
  simp only [map_smul] at hL
  calc
    (w * c₁) • L α = w • (c₁ • L α) := mul_smul w c₁ _
    _ = w • (s • (c₀ • L β)) := congrArg (w • ·) hL
    _ = s • (w • (c₀ • L β)) := smul_comm w s _
    _ = s • ((w * c₀) • L β) := congrArg (s • ·) (mul_smul w c₀ _).symm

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


open scoped Classical in
/-- Eventual homogeneity of the finite vertical cutoff sum in every smooth metric. -/
def HasAssociatedSphereVerticalCutoffHomogeneousTail
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1) : Prop :=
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
      (R : AtlasQuantizationPresentation A A')
      (b : ι → B) (c : ι → OpenPartialHomeomorph B X) (_hc : ∀ i, c i ∈ atlas X B)
      (θ : ι → X → ℝ) (_hθK : ∀ i, HasCompactSupport (θ i))
      (_hθchart : ∀ i, tsupport (θ i) ⊆ (c i).target)
      (_hθbase : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (S.trivialization (b i)).baseSet)
      (ε : ℝ) (_hε : 0 < ε),
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      letI := associatedSphereIsManifold S
      letI := linearModelChartedSpace split.symm Z
      letI := isManifold_linearModelChartedSpace split.symm Z
      let AD := associatedSphereSmoothBundleAtlas S A σ hσ
      let AD' := associatedSphereSmoothBundleAtlas S A' τ hτ
      let t := fun i ↦ associatedSphereTrivialization S (b i)
      let L := fun j ↦ (R.patch j).toPiece (nativeAtlasGlobalSymbol 1 q)
      let Ci := fun i j ↦ associatedSphereProductChart S (b i) (c i) (L j).chart
      let coordinateField := fun (i : ι) (j : Fin R.size) (z : Z) (η : H) ↦
        let cov := split η
        if hz : z ∈ (Ci i j).source ∩
            (AD.chart (b i, (L j).input.frameIndex)).baseSet ∩
            (AD'.chart (b i, (L j).output.frameIndex)).baseSet then
          let eIn := AD.euclideanFrameLinearEquiv (b i, (L j).input.frameIndex) z hz.1.2
          let eOut := AD'.euclideanFrameLinearEquiv (b i, (L j).output.frameIndex) z hz.2
          ((θ i (c i (t i z).1) * (L j).input.cutoff ((L j).chart (t i z).2) *
            (L j).output.cutoff ((L j).chart (t i z).2) *
            productFrequencyCutoff ε ‖cov.2‖ ‖cov.1‖ : ℝ) : ℂ) •
              (eOut.symm.toLinearMap.comp
                (((L j).symbol ((L j).chart (t i z).2) cov.2).toLinearMap.comp eIn.toLinearMap))
        else (0 : D z →ₗ[ℂ] D' z)
      let field := fun (i : ι) (j : Fin R.size) (z : Z) (ν : CotangentFiber (n := n + r) z) ↦
        coordinateField i j z (covectorInChart (Ci i j) z ν)
      ∀ g : SmoothCotangentMetric (n := n + r) (M := Z),
        ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ z ν (s : ℝ), 0 < s →
          R₁ ≤ g.length z ν → R₁ ≤ g.length z (s • ν) →
            (∑ i, ∑ j, field i j z (s • ν)) = (s : ℂ) • ∑ i, ∑ j, field i j z ν

open scoped Classical in
/-- The actual finite vertical cutoff family retains the full symbol's homogeneous tail. -/
theorem exists_associatedSphereVerticalCutoff_homogeneous_of_tail
    (q : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (k : SmoothCotangentMetric (n := r) (M := OrthogonalSphere r)) (R₀ : ℝ)
    (hq : ∀ y ξ (s : ℝ), 0 < s → R₀ ≤ k.length y ξ →
      R₀ ≤ k.length y (s • ξ) → q.val y (s • ξ) = (s : ℂ) • q.val y ξ) :
    HasAssociatedSphereVerticalCutoffHomogeneousTail (ι := ι) S σ τ q := by
  classical
  unfold HasAssociatedSphereVerticalCutoffHomogeneousTail
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := associatedSphereChartedSpace S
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
  intro hσ hτ R b c hc θ hθK hθchart hθbase ε hε split
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro AD AD' t L Ci coordinateField field g
  let χ (ij : ι × Fin R.size) (z : H) :=
    θ ij.1 (split z).1 * (R.patch ij.2).output.cutoff (split z).2
  have hsupport (ij : ι × Fin R.size) : tsupport (χ ij) ⊆
      split ⁻¹' (tsupport (θ ij.1) ×ˢ tsupport (R.patch ij.2).output.cutoff) := by
    apply closure_minimal ?_
      (((isClosed_tsupport (θ ij.1)).prod
        (isClosed_tsupport (R.patch ij.2).output.cutoff)).preimage split.continuous)
    intro z hz
    constructor
    · apply subset_tsupport
      intro h
      exact hz (by simp only [χ, h, zero_mul])
    · apply subset_tsupport
      intro h
      exact hz (by simp only [χ, h, mul_zero])
  have hχK (ij : ι × Fin R.size) : HasCompactSupport (χ ij) := by
    have hprod := ((hθK ij.1).prod (R.patch ij.2).output.compact_support).image
      split.symm.continuous
    apply hprod.of_isClosed_subset (isClosed_tsupport (χ ij))
    intro z hz
    exact ⟨split z, hsupport ij hz, split.symm_apply_apply z⟩
  have hχchart (ij : ι × Fin R.size) : tsupport (χ ij) ⊆ (Ci ij.1 ij.2).target := by
    intro z hz
    have hx := (hsupport ij hz).1
    have hy := (hsupport ij hz).2
    have hxb := hθbase ij.1 ⟨(split z).1, hx, rfl⟩
    have htbase : (t ij.1).baseSet = (S.trivialization (b ij.1)).baseSet :=
      (exists_associatedBundleTrivialization S.toIsPrincipalBundle
        (S.trivialization (b ij.1)) (S.equivariant (b ij.1))).choose_spec.1
    have htarg : ((c ij.1).symm (split z).1, (R.patch ij.2).chart.symm (split z).2) ∈
        (t ij.1).target := (t ij.1).mem_target.mpr (htbase.symm ▸ hxb)
    exact ⟨Set.mem_univ _, ⟨hθchart ij.1 hx, ((R.patch ij.2).output.support_subset hy).1⟩,
      htarg⟩
  have hCi (ij : ι × Fin R.size) :
      Ci ij.1 ij.2 ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z :=
    associatedSphereProductChart_mem_maximalAtlas S (b ij.1) (c ij.1) (hc ij.1)
      (R.patch ij.2).chart (R.patch ij.2).chart_mem_atlas
  have hzero (ij : ι × Fin R.size) (z : Z)
      (hz : z ∉ (Ci ij.1 ij.2).symm '' tsupport (χ ij))
      (ν : CotangentFiber (n := n + r) z) : field ij.1 ij.2 z ν = 0 := by
    dsimp only [field, coordinateField]
    split_ifs with hf
    · have hcoords : split (Ci ij.1 ij.2 z) =
          (c ij.1 (t ij.1 z).1, (L ij.2).chart (t ij.1 z).2) :=
        split.apply_symm_apply _
      have hcut : θ ij.1 (c ij.1 (t ij.1 z).1) *
          (L ij.2).output.cutoff ((L ij.2).chart (t ij.1 z).2) = 0 := by
        by_contra h
        apply hz
        refine ⟨Ci ij.1 ij.2 z, ?_, (Ci ij.1 ij.2).left_inv hf.1.1⟩
        apply subset_tsupport
        change χ ij (Ci ij.1 ij.2 z) ≠ 0
        dsimp only [χ]
        rw [hcoords]
        exact h
      rcases mul_eq_zero.mp hcut with h | h
      · simp only [h, zero_mul, Complex.ofReal_zero, zero_smul]
      · simp only [h, mul_zero, zero_mul, Complex.ofReal_zero, zero_smul]
    · rfl
  let qA := nativeAtlasGlobalSymbol 1 q
  have hqA : ∀ y ξ (s : ℝ), 0 < s → R₀ ≤ k.length y ξ →
      R₀ ≤ k.length y (s • ξ) → qA.val y (s • ξ) = (s : ℂ) • qA.val y ξ := by
    intro y ξ s hs hξ hsξ
    change (q.val y (s • ξ)).toLinearMap = (s : ℂ) • (q.val y ξ).toLinearMap
    rw [hq y ξ s hs hξ hsξ]
    rfl
  choose Rj hRj hlocal using fun j ↦
    (R.patch j).exists_productCutoff_localSymbol_homogeneous_of_tail
      («Y» := X) qA k R₀ hqA ε hε
  let D₀ := 1 + ‖split.symm.toContinuousLinearMap‖
  have hD₀ : 0 < D₀ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hnorm (ν : H) : ‖ν‖ ≤ D₀ * (‖(split ν).2‖ + ‖(split ν).1‖) := by
    have hsum : ‖split ν‖ ≤ ‖(split ν).2‖ + ‖(split ν).1‖ := by
      exact max_le (le_add_of_nonneg_left (norm_nonneg _))
        (le_add_of_nonneg_right (norm_nonneg _))
    calc
      ‖ν‖ = ‖split.symm (split ν)‖ := congrArg norm (split.symm_apply_apply ν).symm
      _ ≤ ‖split.symm.toContinuousLinearMap‖ * ‖split ν‖ :=
        split.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ D₀ * (‖(split ν).2‖ + ‖(split ν).1‖) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one) hsum (norm_nonneg _) hD₀.le
  have htail (ij : ι × Fin R.size) (z : Z)
      (hz : z ∈ (Ci ij.1 ij.2).symm '' tsupport (χ ij)) (ν : H) (s : ℝ) (hs : 0 < s)
      (hν : D₀ * Rj ij.2 ≤ ‖ν‖) (hsν : D₀ * Rj ij.2 ≤ ‖s • ν‖) :
      field ij.1 ij.2 z (covectorFromChart (Ci ij.1 ij.2) z (s • ν)) =
        (s : ℂ) • field ij.1 ij.2 z (covectorFromChart (Ci ij.1 ij.2) z ν) := by
    obtain ⟨w, hw, hwz⟩ := hz
    have hzC : z ∈ (Ci ij.1 ij.2).source :=
      hwz ▸ (Ci ij.1 ij.2).map_target (hχchart ij hw)
    have hcoord (η : H) :=
      covectorInChart_covectorFromChart_of_mem_maximalAtlas (Ci ij.1 ij.2) (hCi ij) z hzC η
    have hlarge := le_of_mul_le_mul_left (hν.trans (hnorm ν)) hD₀
    have hlarge' := le_of_mul_le_mul_left (hsν.trans (hnorm (s • ν))) hD₀
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd] at hlarge'
    have hp := hlocal ij.2 ((L ij.2).chart (t ij.1 z).2)
      (split ν).2 (split ν).1 s hs hlarge hlarge'
    let value := coordinateField ij.1 ij.2 z
    refine (congrArg value (hcoord (s • ν))).trans
      (Eq.trans ?_ (congrArg (fun η : H ↦ (s : ℂ) • value η) (hcoord ν)).symm)
    change coordinateField ij.1 ij.2 z (s • ν) = (s : ℂ) • coordinateField ij.1 ij.2 z ν
    dsimp only [coordinateField]
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd]
    split_ifs with hf
    · let eIn := AD.euclideanFrameLinearEquiv (b ij.1, (L ij.2).input.frameIndex) z hf.1.2
      let eOut := AD'.euclideanFrameLinearEquiv (b ij.1, (L ij.2).output.frameIndex) z hf.2
      let transport :
          (EuclideanSpace ℂ (Fin (A.rank (L ij.2).input.frameIndex)) →L[ℂ]
            EuclideanSpace ℂ (Fin (A'.rank (L ij.2).output.frameIndex))) →ₗ[ℂ]
            (D z →ₗ[ℂ] D' z) :=
        (eIn.symm.arrowCongr eOut.symm).toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)
      let α := (L ij.2).symbol ((L ij.2).chart (t ij.1 z).2) (s • (split ν).2)
      let β := (L ij.2).symbol ((L ij.2).chart (t ij.1 z).2) (split ν).2
      let c₁ : ℂ := productFrequencyCutoff ε ‖s • (split ν).2‖ ‖s • (split ν).1‖
      let c₀ : ℂ := productFrequencyCutoff ε ‖(split ν).2‖ ‖(split ν).1‖
      change c₁ • α = (s : ℂ) • (c₀ • β) at hp
      let w := θ ij.1 (c ij.1 (t ij.1 z).1) *
        (L ij.2).input.cutoff ((L ij.2).chart (t ij.1 z).2) *
        (L ij.2).output.cutoff ((L ij.2).chart (t ij.1 z).2)
      change ((w * productFrequencyCutoff ε ‖s • (split ν).2‖ ‖s • (split ν).1‖ : ℝ) : ℂ) •
          transport α = (s : ℂ) •
            ((w * productFrequencyCutoff ε ‖(split ν).2‖ ‖(split ν).1‖ : ℝ) : ℂ) • transport β
      simpa only [Complex.ofReal_mul] using
        smul_cutoff_preserves_dilation transport α β c₁ c₀ (s : ℂ) (w : ℂ) hp
    · exact (smul_zero _).symm
  obtain ⟨R₁, hR₁, hscale⟩ := exists_sum_homogeneous_of_compact_chart_tails g
    (fun ij : ι × Fin R.size ↦ Ci ij.1 ij.2) hCi (fun ij ↦ tsupport (χ ij))
    hχK hχchart (fun ij ↦ field ij.1 ij.2) hzero (fun ij ↦ D₀ * Rj ij.2) htail
  refine ⟨R₁, hR₁, ?_⟩
  intro z ν s hs hν hsν
  simpa only [Fintype.sum_prod_type] using hscale z ν s hs hν hsν

end AtiyahSinger
