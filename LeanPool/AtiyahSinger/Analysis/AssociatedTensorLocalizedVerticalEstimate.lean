/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorLocalFiberSobolev
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalCoordinates
public import LeanPool.AtiyahSinger.Analysis.MetricSobolevParametrix

/-!
# The localized vertical H¹ graph estimate

Public module ID: M0185.

The compact whole-fiber input and vertical-output families both lie in the
specified metric L² spaces over Euclidean base coordinates. A full elliptic
sphere parametrix gives a uniform H¹ graph estimate for these same native
families. Its constant is chosen before the upstairs section, and all input
and output coordinates use the same cutoff, base frame, and normalized
principal representative.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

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

private theorem norm_toLp_le_of_sum_clm {Domain H₀ H₁ Codomain : Type*} [MeasurableSpace Domain]
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup Codomain] [NormedSpace ℂ Codomain]
    (R : H₁ →L[ℂ] Codomain) (R₀ : H₀ →L[ℂ] Codomain)
    (f₀ : Domain → H₀) (f₁ : Domain → H₁) (f : Domain → Codomain)
    (hsplit₀ : ∀ z, f z = R (f₁ z) + R₀ (f₀ z))
    (μ : Measure Domain) (hf₀ : MemLp f₀ 2 μ) (hf₁ : MemLp f₁ 2 μ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ≤ (‖R‖ + ‖R₀‖) * (‖hf₀.toLp f₀‖ + ‖hf₁.toLp f₁‖) := by
  let g₀ := hf₀.toLp f₀
  let g₁ := hf₁.toLp f₁
  have hLp : hf.toLp f = R.compLpL 2 μ g₁ + R₀.compLpL 2 μ g₀ := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, hf₀.coeFn_toLp, hf₁.coeFn_toLp,
      Lp.coeFn_add (R.compLpL 2 μ g₁) (R₀.compLpL 2 μ g₀),
      R.coeFn_compLpL g₁, R₀.coeFn_compLpL g₀] with z hfz h₀z h₁z hadd hR hR₀
    exact hfz.trans ((hsplit₀ z).trans
      ((congrArg₂ (fun x y ↦ R x + R₀ y) h₁z.symm h₀z.symm).trans
        ((congrArg₂ (· + ·) hR.symm hR₀.symm).trans hadd.symm)))
  have hRbound : ‖R.compLpL 2 μ g₁‖ ≤ ‖R‖ * ‖g₁‖ := R.norm_compLp_le g₁
  have hR₀bound : ‖R₀.compLpL 2 μ g₀‖ ≤ ‖R₀‖ * ‖g₀‖ := R₀.norm_compLp_le g₀
  calc
    ‖hf.toLp f‖ = ‖R.compLpL 2 μ g₁ + R₀.compLpL 2 μ g₀‖ := congrArg norm hLp
    _ ≤ ‖R‖ * ‖g₁‖ + ‖R₀‖ * ‖g₀‖ :=
      (norm_add_le _ _).trans (add_le_add hRbound hR₀bound)
    _ ≤ (‖R‖ + ‖R₀‖) * (‖g₀‖ + ‖g₁‖) := by
      nlinarith [mul_nonneg (norm_nonneg R) (norm_nonneg g₀),
        mul_nonneg (norm_nonneg R₀) (norm_nonneg g₁)]

private structure MetricSobolevGraphEstimate {Domain Source Target Input Output Sobolev : Type*}
    [MeasurableSpace Domain] [NormedAddCommGroup Input] [NormedAddCommGroup Output]
    [NormedAddCommGroup Sobolev] (measure : Measure Domain) (operator : Source → Target)
    (inL2 : Source → Input) (outL2 : Target → Output) (inSobolev : Source → Sobolev) where
  multiplier : ℝ
  nonnegative : 0 ≤ multiplier
  bound : ∀ (u : Domain → Source) (v : Domain → Target), (∀ z, v z = operator (u z)) →
    ∀ (hu : MemLp (fun z ↦ inL2 (u z)) 2 measure)
      (hv : MemLp (fun z ↦ outL2 (v z)) 2 measure)
      (h₁ : MemLp (fun z ↦ inSobolev (u z)) 2 measure),
      ‖h₁.toLp (fun z ↦ inSobolev (u z))‖ ≤
        multiplier * (‖hu.toLp (fun z ↦ inL2 (u z))‖ + ‖hv.toLp (fun z ↦ outL2 (v z))‖)

private theorem exists_metricSobolev_graph_bound {Domain M : Type*} [MeasurableSpace Domain]
    {n r s : ℕ} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {A B : M → Type*}
    [∀ x, NormedAddCommGroup (A x)] [∀ x, NormedSpace ℂ (A x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) A)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) A] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) A]
    [IsSmoothComplexBundle (n := n) (r := r) A]
    [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s)) B)]
    [FiberBundle (EuclideanSpace ℂ (Fin s)) B] [VectorBundle ℂ (EuclideanSpace ℂ (Fin s)) B]
    [IsSmoothComplexBundle (n := n) (r := s) B]
    (k : SmoothHermitianMetric (n := n) (r := r) A)
    (k' : SmoothHermitianMetric (n := n) (r := s) B)
    (measure : Measure Domain) (ν : Measure M) [IsSmoothPositiveMeasure (n := n) ν]
    (Q : PseudodifferentialOperator (n := n) (r := r) (q := s) A B ν 1)
    (hQell : Q.IsElliptic)
    (L : SmoothBundlePresentation (n := n) (r := r) A)
    (L' : SmoothBundlePresentation (n := n) (r := s) B) :
    Nonempty (MetricSobolevGraphEstimate measure Q.toLinearMap
      (k.smoothToL2 ν) (k'.smoothToL2 ν) (L.smoothToSobolev 1)) := by
  obtain ⟨R, R₀, hsplit⟩ := PseudodifferentialOperator.exists_metricSobolev_left_parametrix
    k k' Q hQell L L'
  refine ⟨⟨‖R‖ + ‖R₀‖, add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩⟩
  intro u v hQ hu hv h₁
  refine norm_toLp_le_of_sum_clm R R₀ _ _ _ ?_ measure hu hv h₁
  intro z
  exact (hsplit (u z)).trans
    (congrArg (fun w ↦ R (k'.smoothToL2 ν w) + R₀ (k.smoothToL2 ν (u z))) (hQ z).symm)

/-- A graph norm estimate for the same indexed input and output families. -/
def AssociatedTensorFamilyGraphBound
    {Domain Index Source Target H₀ H₁ H : Type*} [MeasurableSpace Domain]
    [NormedAddCommGroup H₀] [NormedAddCommGroup H₁] [NormedAddCommGroup H]
    (μ : Measure Domain) (inL2 : Source → H₀) (outL2 : Target → H₁) (inSobolev : Source → H)
    (u : Domain → Index → Source) (v : Domain → Index → Target) (C : ℝ) : Prop :=
  ∃ (hu : ∀ i, MemLp (fun z ↦ inL2 (u z i)) 2 μ)
    (hv : ∀ i, MemLp (fun z ↦ outL2 (v z i)) 2 μ)
    (h₁ : ∀ i, MemLp (fun z ↦ inSobolev (u z i)) 2 μ),
    ∀ i, ‖(h₁ i).toLp (fun z ↦ inSobolev (u z i))‖ ≤
      C * (‖(hu i).toLp (fun z ↦ inL2 (u z i))‖ + ‖(hv i).toLp (fun z ↦ outL2 (v z i))‖)

private theorem MetricSobolevGraphEstimate.forFamily
    {Domain Index Source Target Input Output Sobolev : Type*}
    [MeasurableSpace Domain] [NormedAddCommGroup Input] [NormedAddCommGroup Output]
    [NormedAddCommGroup Sobolev] {measure : Measure Domain} {operator : Source → Target}
    {inL2 : Source → Input} {outL2 : Target → Output} {inSobolev : Source → Sobolev}
    (certificate : MetricSobolevGraphEstimate measure operator inL2 outL2 inSobolev)
    (u : Domain → Index → Source) (v : Domain → Index → Target)
    (hoperator : ∀ z i, v z i = operator (u z i))
    (hu : ∀ i, MemLp (fun z ↦ inL2 (u z i)) 2 measure)
    (hv : ∀ i, MemLp (fun z ↦ outL2 (v z i)) 2 measure)
    (h₁ : ∀ i, MemLp (fun z ↦ inSobolev (u z i)) 2 measure) :
    AssociatedTensorFamilyGraphBound measure inL2 outL2 inSobolev u v certificate.multiplier :=
  ⟨hu, hv, h₁, fun i ↦ certificate.bound (fun z ↦ u z i) (fun z ↦ v z i)
    (hoperator · i) (hu i) (hv i) (h₁ i)⟩

/-- The two original localized families satisfy the joint vertical Sobolev bound. -/
def HasAssociatedSphereTensorLocalizedVerticalBound
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) : Prop :=
    let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    ∃ hQA : QA.IsEquivariant IG σ σ' hA hA',
      let := modelTopology (EuclideanSpace ℂ (Fin a)) E
      let : TopologicalSpace (TotalSpace Unit T) :=
        tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
      let : TopologicalSpace (TotalSpace Unit T') :=
        tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
      let := associatedSphereChartedSpace S
      let := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' QA hQA
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hA).smoothSections,
          ∃ u : Xp → Fin a → smoothSections (n := r) (r := F.rank) F.Fiber,
          ∃ v : Xp → Fin a → smoothSections (n := r) (r := F'.rank) F'.Fiber,
            (∀ (z : Xp) (i : Fin a), u z i = nativeSmoothSectionLinearEquiv F.Fiber
              ((input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ) •
                associatedSphereTensorLocalFiberCoordinates S E A b input.frame
                  input.frame_mem_atlas i
                  (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w)
                  (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)))) ∧
            (∀ (z : Xp) (i : Fin a), v z i = nativeSmoothSectionLinearEquiv F'.Fiber
              ((input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ) •
                associatedSphereTensorLocalFiberCoordinates S E A' b input.frame
                  input.frame_mem_atlas i
                  (fun p ↦ associatedSphereTensorFiberRestriction (a := a)
                    S E A' σ' hA' p (V w))
                  (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)))) ∧
            AssociatedTensorFamilyGraphBound (volume : Measure Xp)
              (k.smoothToL2 ν) (k'.smoothToL2 ν)
              (L.smoothToSobolev 1) u v C

omit [T2Space B] in
/-- The original localized vertical graph controls its actual whole-fiber H¹ family. -/
theorem exists_associatedSphereTensorLocalizedVertical_sobolev_bound
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') (hQell : Q.IsElliptic)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ c.symm '' tsupport input.cutoff, χ x = 1) :
    HasAssociatedSphereTensorLocalizedVerticalBound
      S E F F' σ σ' hσ hσ' k k' ν Q L b input := by
  classical
  unfold HasAssociatedSphereTensorLocalizedVerticalBound
  intro _ _ _ _ A A' hA hA' QA
  have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
  let certificate := Classical.choice
    (@exists_metricSobolev_graph_bound Xp Y _ r F.rank F'.rank _ _ _ _ _ _ _ _
      F.Fiber F'.Fiber F.normedAddCommGroup F.normedSpace F.totalTopology F.fiberBundle
      F.vectorBundle F.isSmooth F'.normedAddCommGroup F'.normedSpace F'.totalTopology
      F'.fiberBundle F'.vectorBundle F'.isSmooth k k' (volume : Measure Xp) ν _ Q hQell L L')
  refine ⟨hQA, ?_⟩
  intro _ _ _ _ _ V
  refine ⟨certificate.multiplier, certificate.nonnegative, ?_⟩
  intro w
  -- Both metric L² memberships are proved for the same actual compact coordinate families.
  let source := Classical.choice (exists_associatedSphereTensorLocalizedFiber_sobolev
    (a := a) S E F σ hσ b input hc hinput χ hχ hχsupport hχone L k ν w)
  let target := Classical.choice (exists_associatedSphereTensorLocalizedFiber_sobolev
    (a := a) S E F' σ' hσ' b input hc hinput χ hχ hχsupport hχone L' k' ν (V w))
  let u := source.sectionAt
  let v := target.sectionAt
  have huvalue := source.sectionAt_eq
  have hvvalue := target.sectionAt_eq
  have huSobolev := source.sobolev_memLp
  have hu := source.metric_memLp
  have hv := target.metric_memLp
  have h₁ (i : Fin a) :
      MemLp (fun z ↦ L.smoothToSobolev 1 (u z i)) 2 (volume : Measure Xp) :=
    (huSobolev 1 i).2
  have hvQ (z : Xp) (i : Fin a) : v z i = Q.toLinearMap (u z i) := by
    have hcoord := congrArg (nativeSmoothSectionLinearEquiv F'.Fiber)
      (associatedSphereTensorVerticalOperator_localFiberCoordinates (a := a)
        S E A σ hA A' σ' hA' QA hQA b input.frame input.frame_mem_atlas i
        (fun _ ↦ (input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ)) w
        (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)))
    exact (hvvalue z i).trans
      (hcoord.trans (congrArg Q.toLinearMap (huvalue z i).symm))
  exact ⟨u, v, huvalue, hvvalue, certificate.forFamily u v hvQ hu hv h₁⟩

end AtiyahSinger
