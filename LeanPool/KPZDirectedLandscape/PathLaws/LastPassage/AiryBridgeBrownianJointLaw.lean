/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeBrownianDecomposition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGridMixture
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! The joint legal-grid sampler and same-row decomposition of DOV T:airy-lp, Step 1. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeBrownianDecomposition

open MeasureTheory ProbabilityTheory Set PathLaws PathLaws.DL PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeGraph PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeRepresentationLaw PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
open PathLaws.LastPassage.AiryBridgeGridMixture
open scoped NNReal ENNReal

noncomputable section

private abbrev Rows (n : ℕ) := Fin n → C(ℝ≥0, ℝ)
private abbrev Bridges (n : ℕ) (t : ℝ) := Fin n → C(Icc (0 : ℝ) t, ℝ)
private abbrev wienerRows (n : ℕ) : Measure (Rows n) :=
  Measure.pi (fun _ : Fin n => standardWienerPathLaw.toMeasure)

private abbrev durationNN (t : ℝ) (ht : 0 < t) (ℓ : ℕ) : ℝ≥0 :=
  ⟨t / ℓ, by positivity⟩

private theorem durationNN_pos (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (0 : ℝ) < durationNN t ht ℓ := by
  change 0 < t / (ℓ : ℝ)
  positivity

private abbrev Components {n ℓ : ℕ} (t : ℝ) (a : Vertex n ℓ → Vertex n ℓ → Bool) :=
  ∀ v : ComponentLabel a, Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ)

private abbrev Endpoints {n ℓ : ℕ} {δ : ℝ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool)
    (x : LegalFiber δ a) :=
  ↥(endpointSamples (durationNN t ht ℓ) (durationNN_pos t ht hℓ) a x)

private abbrev withRows {α β : Type*} (n : ℕ) (f : α → β) := Prod.map (id : Rows n → _) f

private theorem measurable_singletonComponents {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (fun p : LegalFiber δ a × Rows n => singletonComponents t ht hℓ p.1 p.2) := by
  -- At a fixed elapsed time, the chord and both Wiener increments are measurable evaluations.
  refine Measurable.of_eval fun v => Measurable.of_eval fun j =>
    ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  simp_rw [singletonComponents_apply]
  have hx (r : Fin (ℓ + 1)) :
      Measurable (fun p : LegalFiber δ a × Rows n => p.1.val v.val.val.1 r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply v.val.val.1).comp
      (measurable_subtypeVal.comp measurable_fst))
  have hw (s : ℝ≥0) :
      Measurable (fun p : LegalFiber δ a × Rows n => p.2 v.val.val.1 s) :=
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply v.val.val.1).comp measurable_snd)
  exact ((hw _ |>.sub (hw _)).sub ((hw _ |>.sub (hw _)).const_mul _)).const_mul _ |>.add
    ((hx _).add ((hx _ |>.sub (hx _)).const_mul _))

private theorem measurable_jointComponentLaw {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (jointComponentLaw (δ := δ) (a := a) t ht hℓ) := by
  classical
  let D (v : ComponentLabel a) := Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ)
  let N := {v : ComponentLabel a // ¬ SingletonComponent v}
  let e := MeasurableEquiv.piEquivPiSubtypeProd D SingletonComponent
  let μ (v : N) (x : LegalFiber δ a) := varianceTwoBridgeLaw (durationNN t ht ℓ)
    (durationNN_pos t ht hℓ) (componentEndpointPair a v.val.val x).1
        (componentEndpointPair a v.val.val x).2
  let (v : N) (x : LegalFiber δ a) : IsProbabilityMeasure (μ v x) :=
    varianceTwoBridgeLaw_isProbability _ _ _ _
  let η : Kernel (LegalFiber δ a) (∀ v : N, D v.val) :=
    ⟨fun x => Measure.pi (fun v => μ v x), measurable_finite_probability_product μ
      (fun v => measurable_componentVarianceTwoBridgeLaw _ _ a v.val.val)⟩
  let : IsMarkovKernel η := ⟨fun x => by
    change IsProbabilityMeasure (Measure.pi (fun v : N => μ v x))
    infer_instance⟩
  let κ := (Kernel.const (LegalFiber δ a) (wienerRows n)).prod η
  let f (p : LegalFiber δ a × (Rows n × (∀ v : N, D v.val))) :=
    (p.2.1, e.symm (singletonComponents t ht hℓ p.1 p.2.1, p.2.2))
  have hw : Measurable (fun (p : LegalFiber δ a × (Rows n × (∀ v : N, D v.val))) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hf : Measurable f := hw.prodMk (e.symm.measurable.comp
    (((measurable_singletonComponents t ht hℓ).comp (measurable_fst.prodMk hw)).prodMk
      (measurable_snd.comp measurable_snd)))
  -- The preimage in the product of observations and samples is jointly measurable.
  apply Measure.measurable_of_measurable_coe
  intro U hU
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ) (hf hU)
  convert hm using 1
  funext x
  have hfx : Measurable (fun p => f (x, p)) := hf.comp measurable_prodMk_left
  change _ = κ x ((fun p => f (x, p)) ⁻¹' U)
  rw [← Measure.map_apply hfx hU, Kernel.prod_apply, Kernel.const_apply]
  rfl

private abbrev endpointJoint {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    Measure (Rows n × Endpoints t ht hℓ a x) :=
  (jointComponentLaw t ht hℓ x).comap (withRows n Subtype.val)

private abbrev concatenatedJoint {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    Measure (Rows n × Bridges n t) :=
  (endpointJoint t ht hℓ x).map (withRows n (endpointConcatenation t ht hℓ a x))

private theorem endpointJoint_embedding {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    MeasurableEmbedding (withRows n (Subtype.val : Endpoints t ht hℓ a x → _)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal
    (measurableSet_endpointSamples _ _ a x))

private theorem map_endpointJoint {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    (endpointJoint t ht hℓ x).map (withRows n Subtype.val) = jointComponentLaw t ht hℓ x := by
  have hB := (jointComponentLaw_marginals t ht hℓ x).2
  have he : ∀ᵐ X ∂(jointComponentLaw t ht hℓ x).map Prod.snd,
      X ∈ endpointSamples (durationNN t ht ℓ) (durationNN_pos t ht hℓ) a x :=
    hB.symm ▸ ae_assignRows_endpoints _ _ a x
  -- Endpoint compatibility has full mass by the component marginal.
  have h := ae_of_ae_map measurable_snd.aemeasurable he
  erw [(endpointJoint_embedding t ht hℓ x).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [h] with p hp
  exact ⟨(p.1, ⟨p.2, hp⟩), Prod.eta p⟩

/-- Concatenating the full-mass endpoint-compatible part of the joint sample
recovers the fixed legal observation's bridge law, while preserving its Wiener
rows (DOV Definition D:bridge-rep). -/
theorem jointComponentLaw_concatenate_marginals {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    let ι := Prod.map (id : (Fin n → C(ℝ≥0, ℝ)) → _) (Subtype.val :
      endpointSamples T hT a x → _)
    let J := ((jointComponentLaw t ht hℓ x).comap ι).map
      (Prod.map id (endpointConcatenation t ht hℓ a x))
    J.map Prod.fst =
      Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) ∧
    J.map Prod.snd = concatenatedLaw t ht hℓ a x := by
  intro T hT ι J
  let M := jointComponentLaw t ht hℓ x
  let P := endpointJoint t ht hℓ x
  have hi := (endpointJoint_embedding t ht hℓ x).measurable
  have hmap := map_endpointJoint t ht hℓ x
  have ⟨hW, hB⟩ := jointComponentLaw_marginals t ht hℓ x
  have hfst : P.map Prod.fst = M.map Prod.fst :=
    (Measure.map_map measurable_fst hi).symm.trans (congrArg (Measure.map Prod.fst) hmap)
  have hsnd : P.map Prod.snd = endpointSampleLaw T hT a x := by
    apply (MeasurableEmbedding.subtypeVal (measurableSet_endpointSamples T hT a x)).map_injective
    rw [Measure.map_map measurable_subtypeVal measurable_snd, map_endpointSampleLaw, ← hB]
    exact (Measure.map_map measurable_snd hi).symm.trans (congrArg (Measure.map Prod.snd) hmap)
  -- The same endpoint sample is pushed through concatenation, keeping its first coordinate.
  have hf := measurable_endpointConcatenation t ht hℓ a x
  dsimp only [J]
  rw [Measure.map_map measurable_fst (measurable_id.prodMap hf),
    Measure.map_map measurable_snd (measurable_id.prodMap hf)]
  change P.map Prod.fst = _ ∧ P.map (endpointConcatenation t ht hℓ a x ∘ Prod.snd) = _
  rw [hfst, hW, ← Measure.map_map hf measurable_snd, hsnd]
  exact ⟨rfl, rfl⟩

private abbrev CompatibleSamples {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :=
  {X : Components t a // ∀ i, AdjacentMatching t ℓ
    (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i))}

private theorem measurable_concatenatedJoint {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (concatenatedJoint (δ := δ) (a := a) t ht hℓ) := by
  by_cases h : Nonempty (LegalFiber δ a)
  · obtain ⟨x⟩ := h
    -- Use the same compatible subtype for every legal grid in the fiber.
    let K : Kernel (LegalFiber δ a) (Rows n × Components t a) :=
      ⟨_, measurable_jointComponentLaw t ht hℓ⟩
    let ι := withRows n (Subtype.val : CompatibleSamples t ht hℓ x → _)
    have hi : MeasurableEmbedding ι := MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtypeVal (measurableSet_compatibleSamples t ht hℓ a x))
    let f := withRows n (compatibleConcatenation t ht hℓ a x)
    have hf : Measurable f := measurable_id.prodMap (measurable_compatibleConcatenation t ht hℓ a x)
    convert ((K.comapRight hi).map f).measurable using 1
    funext y
    -- The moving endpoint subtype embeds into this fixed compatible subtype.
    let E (p : Rows n × Endpoints t ht hℓ a y) : Rows n × CompatibleSamples t ht hℓ x :=
      (p.1, ⟨p.2.val, endpointSamples_common_matching t ht hℓ a x y p.2⟩)
    have hE : Measurable E := measurable_fst.prodMk
      ((measurable_subtypeVal.comp measurable_snd).subtype_mk)
    have hmap := map_endpointJoint t ht hℓ y
    have hrestrict : (K y).comap ι = (endpointJoint t ht hℓ y).map E := by
      apply hi.map_injective
      rw [hi.map_comap, Measure.map_map hi.measurable hE]
      rw [show ι ∘ E = withRows n Subtype.val from rfl]
      erw [hmap]
      apply Measure.restrict_eq_self_of_ae_mem
      change ∀ᵐ p ∂jointComponentLaw t ht hℓ y, p ∈ range ι
      erw [← hmap]
      exact (ae_map_iff (endpointJoint_embedding t ht hℓ y).measurable.aemeasurable
        hi.measurableSet_range).2 (ae_of_all _ fun p => ⟨E p, rfl⟩)
    rw [Kernel.map_apply _ hf, Kernel.comapRight_apply, hrestrict, Measure.map_map hf hE]
    -- Both maps glue the same physical cell paths.
    have hglue : f ∘ E = withRows n (endpointConcatenation t ht hℓ a y) := by
      funext p
      apply Prod.ext rfl
      apply congrArg (concatenateRows n t ht ℓ hℓ)
      apply Subtype.ext
      exact assignedPhysicalCells_eq_of_fiber t ht hℓ a x y p.2.val
    rw [hglue]
  · let : IsEmpty (LegalFiber δ a) := not_nonempty_iff.mp h
    exact measurable_of_countable _

/-- Conditional on a legal grid, retain the original Wiener rows alongside the
concatenated paths (DOV Definition D:bridge-rep and T:airy-lp, Step 1). -/
@[no_expose] def jointConditionalKernel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ) :
    Kernel (legalGrids k ℓ) ((Fin (2 * k) → C(ℝ≥0, ℝ)) × (Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ))) := by
  let A := Vertex (2 * k) ℓ → Vertex (2 * k) ℓ → Bool
  let embed (a : A) (x : LegalFiber δ a) : legalGrids k ℓ := ⟨x.val, x.property.2⟩
  let law (x : legalGrids k ℓ) :=
    concatenatedJoint t ht hℓ (a := adjacency δ x.val) ⟨x.val, rfl, x.property⟩
  refine ⟨law, ?_⟩
  -- Each pattern fiber is a measurable copy of its subset of the legal grids.
  have hEmbed (a : A) : MeasurableEmbedding (embed a) := by
    let S : Set (legalGrids k ℓ) := {x | adjacency δ x.val = a}
    have hS : MeasurableSet S :=
      ((measurable_adjacency δ).comp measurable_subtypeVal) (measurableSet_singleton a)
    let e : LegalFiber δ a ≃ᵐ S :=
      { toFun := fun x => ⟨embed a x, x.property.1⟩
        invFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_subtypeVal.subtype_mk.subtype_mk
        measurable_invFun := (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk }
    exact (MeasurableEmbedding.subtypeVal hS).comp e.measurableEmbedding
  -- A measurable preimage is the union of its preimages on the finite fibers.
  intro U hU
  have hpre : law ⁻¹' U = ⋃ a : A, embed a '' (concatenatedJoint t ht hℓ ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨adjacency δ x.val, ⟨⟨x.val, rfl, x.property⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨a, ⟨y, rfl, hy⟩, hU', rfl⟩ := mem_iUnion.mp hx
      exact hU'
  rw [hpre]
  exact MeasurableSet.iUnion fun a =>
    (hEmbed a).measurableSet_image.mpr (measurable_concatenatedJoint t ht hℓ hU)

/-- The fixed-grid projections are the Wiener product and `conditionalLaw`,
by `jointComponentLaw_concatenate_marginals` (DOV Definition D:bridge-rep). -/
theorem jointConditionalKernel_marginals {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ)
    (z : legalGrids k ℓ) :
    ((jointConditionalKernel t ht hℓ δ) z).map Prod.fst =
      Measure.pi (fun _ : Fin (2 * k) => standardWienerPathLaw.toMeasure) ∧
    ((jointConditionalKernel t ht hℓ δ) z).map Prod.snd = conditionalLaw t ht hℓ δ z := by
  exact jointComponentLaw_concatenate_marginals t ht hℓ
    (a := adjacency δ z.val) ⟨z.val, rfl, z.property⟩

private instance jointConditionalKernel_isMarkov {k ℓ : ℕ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ) :
    IsMarkovKernel (jointConditionalKernel (k := k) t ht hℓ δ) := by
  refine ⟨fun z => ?_⟩
  have : IsProbabilityMeasure (((jointConditionalKernel t ht hℓ δ) z).map Prod.fst) := by
    rw [(jointConditionalKernel_marginals t ht hℓ δ z).1]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

/-- The accepted conditional bridge law as a kernel on legal grids
(DOV Definition D:bridge-rep, `measurable_conditionalLaw`). -/
def gridBridgeKernel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ) :
    Kernel (legalGrids k ℓ) (Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)) :=
  ⟨conditionalLaw t ht hℓ δ, measurable_conditionalLaw t ht hℓ δ⟩

/-- Bind the retained-row kernel against the legal observation law, keeping
the observation itself in the sample (DOV Definition D:bridge-rep). -/
def jointGridLaw {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ)
    (ν : Measure (legalGrids k ℓ)) :
    Measure (legalGrids k ℓ × ((Fin (2 * k) → C(ℝ≥0, ℝ)) × (Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)))) :=
  ν ⊗ₘ jointConditionalKernel t ht hℓ δ

/-- Keeping the observation, the bridge projection is its conditional mixture,
and the Wiener projection is its independent product (DOV T:airy-lp, Step 1). -/
theorem jointGridLaw_marginals {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ)
    (ν : Measure (legalGrids k ℓ)) [IsProbabilityMeasure ν] :
    let P := jointGridLaw t ht hℓ δ ν
    P.map (Prod.map id Prod.snd) = ν ⊗ₘ gridBridgeKernel t ht hℓ δ ∧
    P.map (Prod.map id Prod.fst) = ν.prod (Measure.pi
      (fun _ : Fin (2 * k) => standardWienerPathLaw.toMeasure)) := by
  let κ := jointConditionalKernel (k := k) t ht hℓ δ
  have hB : κ.map Prod.snd = gridBridgeKernel t ht hℓ δ :=
    DFunLike.ext _ _ fun z => (Kernel.map_apply _ measurable_snd z).trans
      (jointConditionalKernel_marginals t ht hℓ δ z).2
  have hW : κ.map Prod.fst = Kernel.const _ (wienerRows (2 * k)) :=
    DFunLike.ext _ _ fun z => (Kernel.map_apply _ measurable_fst z).trans
      (jointConditionalKernel_marginals t ht hℓ δ z).1
  -- The projections of the composition product keep the original mixing variable.
  dsimp only [jointGridLaw]
  rw [← Measure.compProd_map measurable_snd, ← Measure.compProd_map measurable_fst,
    hB, hW, Measure.compProd_const]
  exact ⟨rfl, rfl⟩

/-- For the original observation pushforward, forgetting both auxiliary
coordinates recovers `gridMixture` (DOV Definition D:bridge-rep). -/
theorem jointGridLaw_gridMixture (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ)
    (μ : Measure LineEnsemble) [IsProbabilityMeasure μ]
    (hlegal : ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ) :
    (jointGridLaw t ht hℓ δ (legalObservationLaw k ℓ t μ)).map (Prod.snd ∘ Prod.snd) =
      gridMixture k ℓ t ht hℓ δ μ hlegal := by
  let ν := legalObservationLaw k ℓ t μ
  have : IsProbabilityMeasure (ν.map Subtype.val) := by
    rw [map_legalObservationLaw k ℓ t μ hlegal]
    infer_instance
  let : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map measurable_subtypeVal.aemeasurable
  have h := (jointGridLaw_marginals t ht hℓ δ ν).1
  have : IsSFiniteKernel (gridBridgeKernel (k := k) t ht hℓ δ) := by
    rw [← show (jointConditionalKernel (k := k) t ht hℓ δ).map Prod.snd =
      gridBridgeKernel t ht hℓ δ from
      DFunLike.ext _ _ fun z => (Kernel.map_apply _ measurable_snd z).trans
        (jointConditionalKernel_marginals t ht hℓ δ z).2]
    infer_instance
  rw [show (jointGridLaw t ht hℓ δ ν).map (Prod.snd ∘ Prod.snd) =
    ((jointGridLaw t ht hℓ δ ν).map (Prod.map id Prod.snd)).snd from
      (Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)).symm]
  change ((jointGridLaw t ht hℓ δ ν).map (Prod.map id Prod.snd)).snd = _
  rw [h, Measure.snd_compProd]
  rfl

/-- Scale the retained Wiener row by `√2` on the physical window
(DOV T:airy-lp, Step 1). -/
def varianceTwoRowPath (t : ℝ) (w : C(ℝ≥0, ℝ)) : C(Icc (0 : ℝ) t, ℝ) :=
  ⟨fun u => Real.sqrt 2 * w ⟨u.val, u.property.1⟩,
    continuous_const.mul (w.continuous.comp (continuous_subtypeVal.nnRealMk _))⟩

private theorem measurable_varianceTwoRowPath (t : ℝ) :
    Measurable (varianceTwoRowPath t) :=
  ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval (⟨u.val, u.property.1⟩ : ℝ≥0)).const_mul _

private def interpolationCell (t : ℝ) {ℓ : ℕ} (z : Fin (ℓ + 1) → ℝ) (r : Fin ℓ) :
    C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) :=
  ⟨fun u => z r.castSucc + (u.val - meshTime t ℓ r.castSucc) / (t / ℓ) *
    (z r.succ - z r.castSucc), by fun_prop⟩

private theorem interpolation_matching (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (z : Fin (ℓ + 1) → ℝ) :
    AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (interpolationCell t z)) := by
  apply adjacentMatching_of_gridEndpoints t ht ℓ hℓ z
  · intro r
    change z r.castSucc + (meshTime t ℓ r.castSucc - meshTime t ℓ r.castSucc) / (t / ℓ) * _ = _
    rw [sub_self, zero_div, zero_mul, add_zero]
  · intro r
    have h : t / (ℓ : ℝ) ≠ 0 := ne_of_gt (durationNN_pos t ht hℓ)
    change z r.castSucc + (meshTime t ℓ r.succ - meshTime t ℓ r.castSucc) / (t / ℓ) * _ = _
    rw [meshTime_succ_sub_castSucc, div_self h, one_mul, add_sub_cancel]

/-- The piecewise affine interpolation on the same mesh as the bridge paths,
glued by `adjacentMatching_of_gridEndpoints` (DOV T:airy-lp, Step 1). -/
@[no_expose] def meshInterpolation (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (z : Fin (ℓ + 1) → ℝ) : C(Icc (0 : ℝ) t, ℝ) :=
  concatenate t ht ℓ hℓ ⟨_, interpolation_matching t ht hℓ z⟩

/-- On every closed cell the interpolation is the chord between the two node
values, by `concatenate_apply` (DOV T:airy-lp, Step 1). -/
theorem meshInterpolation_apply (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (z : Fin (ℓ + 1) → ℝ) (r : Fin ℓ) (u : cell t ℓ r) :
    meshInterpolation t ht hℓ z u.val = z r.castSucc +
      (u.val.val - meshTime t ℓ r.castSucc) / (t / ℓ) * (z r.succ - z r.castSucc) :=
  concatenate_apply t ht ℓ hℓ _ r u

private theorem forall_meshNode {ℓ : ℕ} (hℓ : 0 < ℓ) {p : Fin (ℓ + 1) → Prop}
    (hl : ∀ r : Fin ℓ, p r.castSucc) (hr : ∀ r : Fin ℓ, p r.succ) (j : Fin (ℓ + 1)) :
    p j := by
  refine Fin.lastCases ?_ hl j
  let r : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have he : r.succ = Fin.last ℓ := Fin.ext (by simp [r]; omega)
  exact he ▸ hr r

private theorem meshInterpolation_node (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (z : Fin (ℓ + 1) → ℝ) (j : Fin (ℓ + 1)) :
    meshInterpolation t ht hℓ z (meshNode t ht ℓ hℓ j) = z j := by
  apply forall_meshNode hℓ _ _ j
  · intro r
    rw [meshInterpolation_apply t ht hℓ z r ⟨_, le_rfl, (meshTime_lt t ht ℓ hℓ r).le⟩]
    simp only [meshNode, sub_self, zero_div, zero_mul, add_zero]
  · intro r
    rw [meshInterpolation_apply t ht hℓ z r ⟨_, (meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩]
    have h : t / (ℓ : ℝ) ≠ 0 := ne_of_gt (durationNN_pos t ht hℓ)
    simp only [meshNode, meshTime_succ_sub_castSucc, div_self h, one_mul, add_sub_cancel]

private theorem measurable_meshInterpolation (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Measurable (meshInterpolation t ht hℓ) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  have hm : u ∈ ⋃ r, cell t ℓ r := by rw [cell_cover t ℓ hℓ]; trivial
  obtain ⟨r, hr⟩ := mem_iUnion.mp hm
  simp_rw [meshInterpolation_apply t ht hℓ _ r ⟨u, hr⟩]
  exact (measurable_pi_apply _).add
    (((measurable_pi_apply r.succ).sub (measurable_pi_apply r.castSucc)).const_mul _)

private abbrev rowError (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (w : C(ℝ≥0, ℝ)) (b : C(Icc (0 : ℝ) t, ℝ)) :=
  let d := b - varianceTwoRowPath t w
  d - meshInterpolation t ht hℓ (fun j => d (meshNode t ht ℓ hℓ j))

private theorem measurable_rowError (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Measurable (fun p : C(ℝ≥0, ℝ) × C(Icc (0 : ℝ) t, ℝ) => rowError t ht hℓ p.1 p.2) := by
  have hd := measurable_snd.sub ((measurable_varianceTwoRowPath t).comp measurable_fst)
  exact hd.sub ((measurable_meshInterpolation t ht hℓ).comp (Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval (meshNode t ht ℓ hℓ j)).comp hd))

private abbrev DecompositionSupport {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ)
    (z : legalGrids k ℓ) (p : Rows (2 * k) × Bridges (2 * k) t) : Prop :=
  (∀ i j, p.2 i (meshNode t ht ℓ hℓ j) = z.val i j) ∧
    ∀ i r, (componentRows (adjacency δ z.val) (i, r)).card = 1 →
      (rowError t ht hℓ (p.1 i) (p.2 i)).restrict (cell t ℓ r) = 0

private theorem measurableSet_decompositionSupport {k ℓ : ℕ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ) :
    MeasurableSet {p : legalGrids k ℓ × (Rows (2 * k) × Bridges (2 * k) t) |
      DecompositionSupport t ht hℓ δ p.1 p.2} := by
  simp only [DecompositionSupport, Set.ofPred_and, Set.ofPred_forall]
  let Ω := legalGrids k ℓ × (Rows (2 * k) × Bridges (2 * k) t)
  have hw (i : Fin (2 * k)) : Measurable (fun p : Ω => p.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hb (i : Fin (2 * k)) : Measurable (fun p : Ω => p.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun r => ?_)
  · exact measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp (hb i))
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_subtypeVal.comp
        measurable_fst)))
  · simp_rw [imp_iff_not_or, Set.ofPred_or]
    have hcard : Measurable (fun a : Vertex (2 * k) ℓ → Vertex (2 * k) ℓ → Bool =>
        (componentRows a (i, r)).card) := measurable_of_finite _
    have hz : Measurable (fun p : Ω => adjacency δ p.1.val) :=
      (measurable_adjacency δ).comp (measurable_subtypeVal.comp measurable_fst)
    let : CompactSpace (cell t ℓ r) := isCompact_iff_compactSpace.mp (isClosed_cell t ℓ r).isCompact
    have hR : Measurable (fun p : Ω => (rowError t ht hℓ (p.2.1 i) (p.2.2 i)).restrict (cell t ℓ r))
      :=
      ContinuousMap.measurable_iff_eval.mpr fun u => (ContinuousMap.measurable_eval u.val).comp
        ((measurable_rowError t ht hℓ).comp ((hw i).prodMk (hb i)))
    exact ((hcard.comp hz) (measurableSet_singleton 1)).compl.union (hR (measurableSet_singleton 0))

private theorem ae_jointComponentLaw_singletons {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    ∀ᵐ p ∂jointComponentLaw t ht hℓ x, ∀ v : {v : ComponentLabel a // SingletonComponent v},
      p.2 v.val = singletonComponents t ht hℓ x p.1 v := by
  classical
  let D (v : ComponentLabel a) := Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ)
  let e := MeasurableEquiv.piEquivPiSubtypeProd D SingletonComponent
  let S := singletonComponents t ht hℓ x
  have hS : Measurable S :=
    (measurable_singletonComponents t ht hℓ).comp measurable_prodMk_left
  let f (p : Rows n × (∀ v : {v : ComponentLabel a // ¬ SingletonComponent v}, D v.val)) :=
    (p.1, e.symm (S p.1, p.2))
  have hf : Measurable f :=
    measurable_fst.prodMk (e.symm.measurable.comp ((hS.comp measurable_fst).prodMk measurable_snd))
  have hset : MeasurableSet {p : Rows n × Components t a |
      ∀ v : {v : ComponentLabel a // SingletonComponent v}, p.2 v.val = S p.1 v} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v => measurableSet_eq_fun
      ((measurable_pi_apply v.val).comp measurable_snd)
      (((measurable_pi_apply v).comp hS).comp measurable_fst)
  unfold jointComponentLaw
  exact (ae_map_iff hf.aemeasurable hset).2 (ae_of_all _ fun p v =>
    congrArg (fun q => q.1 v) (e.apply_symm_apply (S p.1, p.2)))

private theorem endpointConcatenation_node {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (x : LegalFiber δ a) (Y : Endpoints t ht hℓ a x) (i : Fin n) (j : Fin (ℓ + 1)) :
    endpointConcatenation t ht hℓ a x Y i (meshNode t ht ℓ hℓ j) = x.val i j := by
  apply forall_meshNode hℓ _ _ j
  · intro r
    rw [endpointConcatenation, concatenateRows, concatenate_physical_left]
    have hu : meshCellClock t ℓ r ⟨meshTime t ℓ r.castSucc, le_rfl, (meshTime_lt t ht ℓ hℓ r).le⟩ =
        (⟨0, le_rfl, (durationNN_pos t ht hℓ).le⟩ : Icc (0 : ℝ) (t / ℓ)) := Subtype.ext (sub_self _)
    change assignRows (durationNN t ht ℓ) a x Y.val (i, r) (meshCellClock t ℓ r _) = _
    erw [hu]
    exact (Y.property (i, r)).1
  · intro r
    rw [endpointConcatenation, concatenateRows, concatenate_physical_right]
    have hu : meshCellClock t ℓ r ⟨meshTime t ℓ r.succ, (meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩ =
        (⟨t / ℓ, (durationNN_pos t ht hℓ).le, le_rfl⟩ : Icc (0 : ℝ) (t / ℓ)) :=
      Subtype.ext (meshTime_succ_sub_castSucc t ℓ r)
    change assignRows (durationNN t ht ℓ) a x Y.val (i, r) (meshCellClock t ℓ r _) = _
    erw [hu]
    exact (Y.property (i, r)).2

private theorem rowError_singleton {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (x : LegalFiber δ a) (w : Rows n) (Y : Endpoints t ht hℓ a x)
    (hs : ∀ v : {v : ComponentLabel a // SingletonComponent v}, Y.val v.val =
        singletonComponents t ht
      hℓ x w v)
    (i : Fin n) (r : Fin ℓ) (hc : (componentRows a (i, r)).card = 1) :
    (rowError t ht hℓ (w i) (endpointConcatenation t ht hℓ a x Y i)).restrict (cell t ℓ r) = 0 := by
  let v := vertexLabel a x (i, r)
  have hrows := componentRows_eq_of_walk a x (leastComponentRow_walk a x (i, r))
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hi : i = j := Finset.mem_singleton.mp (hj ▸ (mem_componentRows_iff_walk a (i,
    r) x i).2 .refl)
  have hv : v.val.1 = i := (Finset.mem_singleton.mp
    (hj ▸ Finset.min'_mem (componentRows a (i, r)) (componentRows_nonempty a x (i, r)))).trans
      hi.symm
  let label : {v : ComponentLabel a // SingletonComponent v} := ⟨v, by
    change (componentRows a (leastComponentRow a x (i, r), r)).card = 1
    rw [← hrows]
    exact hc⟩
  ext u
  let L := meshNode t ht ℓ hℓ r.castSucc
  let U := meshNode t ht ℓ hℓ r.succ
  let H := varianceTwoRowPath t (w i)
  let B := endpointConcatenation t ht hℓ a x Y i
  let θ := (u.val.val - L.val) / (t / ℓ)
  let s := meshCellClock t ℓ r (cellHomeomorph t ht ℓ hℓ r u)
  have hsval : s.val = u.val.val - L.val := rfl
  -- Read the assigned singleton component at the physical time.
  have hB : B u.val = singletonComponents t ht hℓ x w label (vertexIndex a x (i, r)) s := by
    calc
      B u.val = assignedPhysicalCells t ht hℓ a x Y.val i r (cellHomeomorph t ht ℓ hℓ r u) :=
        concatenate_apply t ht ℓ hℓ _ r u
      _ = singletonComponents t ht hℓ x w label (vertexIndex a x (i, r)) s := by
        change (Y.val v (vertexIndex a x (i, r))) s = _
        exact congrArg (fun f => f (vertexIndex a x (i, r)) s) (hs label)
  -- Removing H leaves the observed chord minus the chord of H's own node values.
  have hcancel : B u.val = H u.val - H L - θ * (H U - H L) +
      (x.val i r.castSucc + θ * (x.val i r.succ - x.val i r.castSucc)) := by
    rw [hB, singletonComponents_apply]
    have hθ : s.val / (t / (ℓ : ℝ)) = θ := congrArg (· / (t / (ℓ : ℝ))) hsval
    have hclock : (⟨L.val, L.property.1⟩ : ℝ≥0) + ⟨s.val, s.property.1⟩ = ⟨u.val.val,
        u.val.property.1⟩ :=
      NNReal.eq (by change L.val + s.val = u.val.val; rw [hsval]; ring)
    change Real.sqrt 2 * (w v.val.1 (⟨L.val, L.property.1⟩ + ⟨s.val, s.property.1⟩) -
      w v.val.1 ⟨L.val, L.property.1⟩ - (s.val / (t / ℓ)) * (w v.val.1 ⟨U.val,
          U.property.1⟩ - w v.val.1 ⟨L.val, L.property.1⟩)) +
      (x.val v.val.1 r.castSucc + (s.val / (t / ℓ)) *
          (x.val v.val.1 r.succ - x.val v.val.1 r.castSucc)) = _
    erw [hclock, hv, hθ]
    simp only [H, varianceTwoRowPath, ContinuousMap.coe_mk]
    ring
  change B u.val - H u.val - meshInterpolation t ht hℓ (fun j =>
    B (meshNode t ht ℓ hℓ j) - H (meshNode t ht ℓ hℓ j)) u.val = 0
  rw [meshInterpolation_apply t ht hℓ _ r u, endpointConcatenation_node, endpointConcatenation_node]
  change B u.val - H u.val - (x.val i r.castSucc - H L + θ *
    (x.val i r.succ - H U - (x.val i r.castSucc - H L))) = 0
  rw [hcancel]
  ring

private theorem ae_jointConditionalKernel_support {k ℓ : ℕ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ) (z : legalGrids k ℓ) :
    ∀ᵐ p ∂jointConditionalKernel t ht hℓ δ z, DecompositionSupport t ht hℓ δ z p := by
  let a := adjacency δ z.val
  let x : LegalFiber δ a := ⟨z.val, rfl, z.property⟩
  have hS := ae_jointComponentLaw_singletons t ht hℓ x
  rw [← map_endpointJoint t ht hℓ x] at hS
  have hp := ae_of_ae_map (endpointJoint_embedding t ht hℓ x).measurable.aemeasurable hS
  have hm : Measurable (withRows (2 * k) (endpointConcatenation t ht hℓ a x)) :=
    measurable_id.prodMap (measurable_endpointConcatenation t ht hℓ a x)
  have hset := (measurable_prodMk_left (x := z)) (measurableSet_decompositionSupport t ht hℓ δ)
  change ∀ᵐ p ∂concatenatedJoint t ht hℓ x, DecompositionSupport t ht hℓ δ z p
  refine (ae_map_iff hm.aemeasurable hset).2 ?_
  filter_upwards [hp] with p hp
  exact ⟨fun i j => endpointConcatenation_node t ht hℓ x p.2 i j,
    fun i r h => rowError_singleton t ht hℓ x p.1 p.2 hp i r h⟩

/-- DOV T:airy-lp, Step 1 on a legal observation law. The joint sample keeps the
observation and bridge law of D:bridge-rep and the independent standard Wiener
rows. Scaling those same rows and interpolating the node differences gives the
decomposition with zero error at the nodes and throughout every singleton cell. -/
theorem exists_gridMixture_brownian_decomposition {k ℓ : ℕ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ)
    (ν : Measure (legalGrids k ℓ)) [IsProbabilityMeasure ν] :
    ∃ P : Measure (legalGrids k ℓ ×
        ((Fin (2 * k) → C(ℝ≥0, ℝ)) × (Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)))),
      IsProbabilityMeasure P ∧
      P.map (Prod.map id Prod.snd) = ν ⊗ₘ gridBridgeKernel t ht hℓ δ ∧
      P.map (Prod.map id Prod.fst) = ν.prod (Measure.pi
        (fun _ : Fin (2 * k) => standardWienerPathLaw.toMeasure)) ∧
      ∀ᵐ p ∂P,
        let H := fun i => varianceTwoRowPath t (p.2.1 i)
        let R := fun i => meshInterpolation t ht hℓ (fun j =>
          (p.2.2 i - H i) (meshNode t ht ℓ hℓ j))
        let X := fun i => p.2.2 i - H i - R i
        (∀ i, p.2.2 i = H i + R i + X i) ∧
        (∀ i j, p.2.2 i (meshNode t ht ℓ hℓ j) = p.1.val i j ∧
          X i (meshNode t ht ℓ hℓ j) = 0) ∧
        ∀ i r, (componentRows (adjacency δ p.1.val) (i, r)).card = 1 →
          (X i).restrict (cell t ℓ r) = 0 := by
  have ⟨hB, hW⟩ := jointGridLaw_marginals t ht hℓ δ ν
  refine ⟨jointGridLaw t ht hℓ δ ν, ?_, hB, hW, ?_⟩
  · unfold jointGridLaw
    infer_instance
  -- Bind the full-mass endpoint and singleton events against the observation law.
  have h := Measure.ae_compProd_of_ae_ae (μ := ν) (κ := jointConditionalKernel t ht hℓ δ)
    (measurableSet_decompositionSupport t ht hℓ δ)
    (ae_of_all _ (ae_jointConditionalKernel_support t ht hℓ δ))
  filter_upwards [h] with p hp
  dsimp only
  refine ⟨fun i => ?_, fun i j => ⟨hp.1 i j, ?_⟩, hp.2⟩
  · abel
  · rw [sub_apply, meshInterpolation_node, sub_self]

end
end PathLaws.LastPassage.AiryBridgeBrownianDecomposition
