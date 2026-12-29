/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeConcatenatedLaw

/-! Mixing the conditional bridge samples over the observed grid in DOV Definition D:bridge-rep. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeGridMixture

open MeasureTheory Set
open scoped NNReal
open PathLaws.BrownianBridgeGibbs
open ProbabilityTheory
open PathLaws.DL
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
open PathLaws.LastPassage.AiryBridgeCellGluing

noncomputable section

/-- The strictly ordered observation grids used in DOV Definition D:bridge-rep. -/
def legalGrids (k ℓ : ℕ) : Set (Fin (2 * k) → Fin (ℓ + 1) → ℝ) :=
  {x | ∀ r, StrictAnti (fun i => x i r)}

/-- Grid legality is measurable by coordinate evaluation (DOV Definition D:bridge-rep). -/
theorem measurableSet_legalGrids (k ℓ : ℕ) : MeasurableSet (legalGrids k ℓ) := by
  -- Intersect the strict inequalities over node and row pairs.
  unfold legalGrids
  simp only [StrictAnti, Set.ofPred_forall]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt ((measurable_pi_apply r).comp (measurable_pi_apply j))
    ((measurable_pi_apply r).comp (measurable_pi_apply i))

/-- Sample the concatenated bridges using the adjacency of the given legal grid,
via `concatenatedLaw` (DOV Definition D:bridge-rep). -/
def conditionalLaw {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (x : legalGrids k ℓ) : Measure (Fin (2 * k) → C(Set.Icc 0 t, ℝ)) :=
  concatenatedLaw t ht hℓ (adjacency δ x.val) ⟨x.val, rfl, x.property⟩

/-- On each legal fiber the sampler agrees with `concatenatedLaw`
(DOV Definition D:bridge-rep). -/
theorem conditionalLaw_eq {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (a : Vertex (2 * k) ℓ → Vertex (2 * k) ℓ → Bool) (x : LegalFiber δ a) :
    conditionalLaw t ht hℓ δ ⟨x.val, x.property.2⟩ = concatenatedLaw t ht hℓ a x := by
  -- Substitute the adjacency equality, which also identifies the dependent inputs.
  rcases x with ⟨x, rfl, hx⟩
  rfl

/-- The conditional sampler is measurable by `measurable_adjacency` and
`measurable_concatenatedLaw` (DOV Definition D:bridge-rep). -/
theorem measurable_conditionalLaw {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) : Measurable (conditionalLaw (k := k) t ht hℓ δ) := by
  let A := Vertex (2 * k) ℓ → Vertex (2 * k) ℓ → Bool
  let embed (a : A) (x : LegalFiber δ a) : legalGrids k ℓ := ⟨x.val, x.property.2⟩
  -- Each fixed fiber includes as a measurable subset of the legal grids.
  have hEmbed (a : A) : MeasurableEmbedding (embed a) := by
    let s : Set (legalGrids k ℓ) := {x | adjacency δ x.val = a}
    have hs : MeasurableSet s :=
      ((measurable_adjacency δ).comp measurable_subtypeVal) (measurableSet_singleton a)
    let e : LegalFiber δ a ≃ᵐ s :=
      { toFun := fun x => ⟨embed a x, x.property.1⟩
        invFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_subtypeVal.subtype_mk.subtype_mk
        measurable_invFun := (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk }
    exact (MeasurableEmbedding.subtypeVal hs).comp e.measurableEmbedding
  -- Assemble preimages by taking the union over all finite adjacency labels.
  intro E hE
  have hpre : conditionalLaw (k := k) t ht hℓ δ ⁻¹' E =
      ⋃ a : A, embed a '' (concatenatedLaw t ht hℓ a ⁻¹' E) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨adjacency δ x.val, ⟨⟨x.val, rfl, x.property⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      change conditionalLaw t ht hℓ δ ⟨y.val, y.property.2⟩ ∈ E
      rw [conditionalLaw_eq]
      exact hy
  rw [hpre]
  exact MeasurableSet.iUnion fun a =>
    (hEmbed a).measurableSet_image.mpr (measurable_concatenatedLaw t ht hℓ a hE)

/-- The legal-grid observation law obtained from `observations`
(DOV Definitions D:bridge-graph and D:bridge-rep). -/
def legalObservationLaw (k ℓ : ℕ) (t : ℝ) (μ : Measure LineEnsemble) :
    Measure (legalGrids k ℓ) :=
  (μ.map (observations (2 * k) ℓ t)).comap (Subtype.val : legalGrids k ℓ → _)

/-- With full-mass legality the inclusion of the legal-grid law recovers the whole
observation pushforward, by `measurable_observations` (DOV Definition D:bridge-rep). -/
theorem map_legalObservationLaw (k ℓ : ℕ) (t : ℝ) (μ : Measure LineEnsemble)
    (hlegal : ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ) :
    (legalObservationLaw k ℓ t μ).map Subtype.val = μ.map (observations (2 * k) ℓ t) := by
  -- Inclusion gives the restricted pushforward, and legality makes the restriction full.
  rw [legalObservationLaw, map_comap_subtypeVal (measurableSet_legalGrids k ℓ)]
  exact Measure.restrict_eq_self_of_ae_mem
    ((ae_map_iff (measurable_observations (2 * k) ℓ t).aemeasurable
      (measurableSet_legalGrids k ℓ)).2 hlegal)

/-- The bridge representation in DOV Definition D:bridge-rep samples on the
legal observation grid and then binds `conditionalLaw`. -/
def gridMixture (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ)
    (μ : Measure LineEnsemble)
    (_hlegal : ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ) :
    Measure (Fin (2 * k) → C(Set.Icc 0 t, ℝ)) :=
  (legalObservationLaw k ℓ t μ).bind (conditionalLaw t ht hℓ δ)

/-- The mixture of the legal observation law and the conditional bridge laws has
unit mass, by `map_legalObservationLaw` and `compatibleSampleLaw_isProbability`
(DOV Definition D:bridge-rep). -/
theorem gridMixture_isProbability (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (μ : Measure LineEnsemble) [IsProbabilityMeasure μ]
    (hlegal : ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ) :
    IsProbabilityMeasure (gridMixture k ℓ t ht hℓ δ μ hlegal) := by
  -- The observation pushforward and its full-mass lift have unit mass.
  have hp : IsProbabilityMeasure ((legalObservationLaw k ℓ t μ).map Subtype.val) := by
    rw [map_legalObservationLaw k ℓ t μ hlegal]
    infer_instance
  let _ : IsProbabilityMeasure (legalObservationLaw k ℓ t μ) :=
    Measure.isProbabilityMeasure_of_map measurable_subtypeVal.aemeasurable
  -- The conditional law is a pushforward of the compatible probability law.
  have hc (x : legalGrids k ℓ) : IsProbabilityMeasure (conditionalLaw t ht hℓ δ x) := by
    let a := adjacency δ x.val
    let y : LegalFiber δ a := ⟨x.val, rfl, x.property⟩
    let _ := compatibleSampleLaw_isProbability t ht hℓ a y y
    change IsProbabilityMeasure (concatenatedLaw t ht hℓ a y)
    rw [← compatibleConcatenation_map t ht hℓ a y y]
    infer_instance
  -- The kernel bind preserves probability because every conditional law is one.
  rw [gridMixture]
  exact MeasureTheory.isProbabilityMeasure_bind
    (measurable_conditionalLaw t ht hℓ δ).aemeasurable (ae_of_all _ hc)

/-- Conditional on a legal grid, the restriction to one cell recovers the selected
component coordinate, by `concatenatedLaw_cell_marginal` (DOV Definition D:bridge-rep). -/
theorem conditionalLaw_cell_marginal {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (a : Vertex (2 * k) ℓ → Vertex (2 * k) ℓ → Bool) (x : LegalFiber δ a)
    (i : Fin (2 * k)) (r : Fin ℓ) :
    (conditionalLaw t ht hℓ δ ⟨x.val, x.property.2⟩).map (fun f =>
      ((f i).restrict (cell t ℓ r)).comp
        ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
          (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩) =
    (varianceTwoBridgeLaw ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity)
      (componentEndpointPair a (vertexLabel a x (i, r)).val x).1
      (componentEndpointPair a (vertexLabel a x (i, r)).val x).2).map
      (fun Y => (Y (vertexIndex a x (i, r))).comp (meshCellClock t ℓ r)) := by
  -- Identify the conditional law with its fixed-fiber construction before restricting.
  rw [conditionalLaw_eq]
  exact concatenatedLaw_cell_marginal t ht hℓ a x i r


/-- Translating a zero-based variance-two bridge onto a mesh cell gives the
physical Brownian bridge of DOV Definition D:bridge-rep, by
`BrownianBridgeGibbs.map_bridgeTimeChange_brownianBridgeLaw`. -/
theorem map_meshCellClock_brownianBridgeLaw (t : ℝ) (ht : 0 < t)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (r : Fin ℓ) (x y : ℝ) :
    let hT : (0 : ℝ) < t / ℓ := by positivity
    let h : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ := meshTime_lt t ht ℓ hℓ r
    let W := scaledPathLaw 2 standardWienerPathLaw
    (brownianBridgeLaw hT x y W : Measure C(Set.Icc 0 (t / ℓ), ℝ)).map
        (fun f => f.comp (meshCellClock t ℓ r)) =
      (brownianBridgeLaw h x y W :
        Measure C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) := by
  intro hT h W
  let a := meshTime t ℓ r.castSucc
  let b := meshTime t ℓ r.succ
  have hd : b - a = t / ℓ := meshTime_succ_sub_castSucc t ℓ r
  let F := fun f : C(Set.Icc 0 (t / ℓ), ℝ) => f.comp (meshCellClock t ℓ r)
  let G := fun f : C(Set.Icc a b, ℝ) => bridgeTimeChange h f
  let I : C(Set.Icc a b, Set.Icc (0 : ℝ) 1) :=
    ⟨fun u => ⟨(u.val - a) / (b - a), div_nonneg (sub_nonneg.mpr u.property.1) (sub_pos.mpr h).le,
      (div_le_one (sub_pos.mpr h)).2 (sub_le_sub_right u.property.2 a)⟩, by
        exact ((continuous_subtypeVal.sub continuous_const).div_const _).subtype_mk _⟩
  let J := fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f.comp I
  have hF : Measurable F := by
    -- Use translation followed by the identification of the two duration intervals.
    let e := Homeomorph.setCongr (congrArg (Set.Icc (0 : ℝ)) hd)
    exact (measurable_intervalClock_paths a b).comp
      (ContinuousMap.continuous_precomp (⟨e, e.continuous⟩ : C(_, _))).measurable
  have hG : Measurable G := (continuous_bridgeTimeChange h).measurable
  have hJ : Measurable J := (ContinuousMap.continuous_precomp _).measurable
  -- Unit-time parametrization has a measurable inverse on physical paths.
  have hJG : J ∘ G = id := by
    funext f
    ext u
    change f (bridgeUnitTime h (I u)) = f u
    congr 1
    apply Subtype.ext
    change a + (b - a) * ((u.val - a) / (b - a)) = u.val
    rw [mul_comm (b - a), div_mul_cancel₀ _ (sub_pos.mpr h).ne']
    ring
  -- The translated and zero-based paths share the same unit-time parametrization.
  have hGF : G ∘ F = bridgeTimeChange hT := by
    funext f
    ext u
    change f (meshCellClock t ℓ r (bridgeUnitTime h u)) = f (bridgeUnitTime hT u)
    congr 1
    apply Subtype.ext
    change a + (b - a) * u.val - a = 0 + (t / ℓ - 0) * u.val
    rw [hd]
    ring
  have hn : Measure.map G (Measure.map F (brownianBridgeLaw hT x y W)) =
      Measure.map G (brownianBridgeLaw h x y W) := by
    rw [Measure.map_map hG hF, hGF, map_bridgeTimeChange_brownianBridgeLaw]
    change _ = (brownianBridgeLaw h x y W : Measure C(Set.Icc a b, ℝ)).map (bridgeTimeChange h)
    rw [map_bridgeTimeChange_brownianBridgeLaw]
    congr 2
    exact Subtype.ext ((sub_zero _).trans hd.symm)
  -- Apply the inverse time change to recover equality on the physical cell.
  have hp := congrArg (Measure.map J) hn
  rwa [Measure.map_map hJ hG, Measure.map_map hJ hG, hJG, Measure.map_id, Measure.map_id] at hp


/-- The translated component law is the normalized restriction of the product of
physical variance-two bridges to strict order, by `varianceTwoBridgeRestricted_eq`
and `map_meshCellClock_brownianBridgeLaw` (DOV Definition D:bridge-rep). -/
theorem map_varianceTwoBridgeLaw_cell {m : ℕ} (t : ℝ) (ht : 0 < t)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (r : Fin ℓ) (x y : {z : Fin m → ℝ // StrictMono z}) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    let h : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ := meshTime_lt t ht ℓ hℓ r
    let M := (Measure.pi (fun i => (brownianBridgeLaw h (x.val i) (y.val i)
      (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)))).restrict
          {X | ∀ u, StrictMono (fun i => X i u)}
    (varianceTwoBridgeLaw T hT x y).map (fun X i => (X i).comp (meshCellClock t ℓ r)) =
      (M Set.univ)⁻¹ • M := by
  intro T hT h M
  let a := meshTime t ℓ r.castSucc
  let b := meshTime t ℓ r.succ
  let F := fun f : C(Set.Icc 0 (T : ℝ), ℝ) => f.comp (meshCellClock t ℓ r)
  let P := fun X : Fin m → C(Set.Icc 0 (T : ℝ), ℝ) => fun i => F (X i)
  let E : Set (Fin m → C(Set.Icc a b, ℝ)) := {X | ∀ u, StrictMono (fun i => X i u)}
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  have hP : Measurable P := Measurable.of_eval fun i => hF.comp (measurable_pi_apply i)
  -- The translated clock covers the zero-based cell, so ordering pulls back exactly.
  have hd : b - a = (T : ℝ) := meshTime_succ_sub_castSucc t ℓ r
  have hs : Function.Surjective (meshCellClock t ℓ r) := by
    intro u
    refine ⟨⟨a + u.val, le_add_of_nonneg_right u.property.1, ?_⟩, ?_⟩
    · have hu := u.property.2
      change u.val ≤ (T : ℝ) at hu
      rw [← hd] at hu
      linarith only [hu]
    · apply Subtype.ext
      change a + u.val - a = u.val
      ring
  have hpre : P ⁻¹' E = {X | ∀ u, StrictMono (fun i => X i u)} := by
    ext X
    change (∀ u, StrictMono (fun i => X i (meshCellClock t ℓ r u))) ↔ _
    exact ⟨fun h u => by obtain ⟨v, rfl⟩ := hs u; exact h v, fun h u => h _⟩
  -- Move the product factors through the clock before restricting to the order event.
  have hmap : (varianceTwoBridgeRestricted T hT x.val y.val).map P = M := by
    rw [varianceTwoBridgeRestricted_eq, ← hpre,
      ← Measure.restrict_map hP (measurableSet_ordered_paths)]
    unfold M
    congr 1
    change (Measure.pi _).map (fun X i => F (X i)) = _
    rw [Measure.pi_map_pi (fun _ => hF.aemeasurable)]
    congr 1
    funext i
    exact map_meshCellClock_brownianBridgeLaw t ht ℓ hℓ r (x.val i) (y.val i)
  -- Normalization commutes with this mass-preserving pushforward.
  change (((varianceTwoBridgeRestricted T hT x.val y.val) Set.univ)⁻¹ •
    varianceTwoBridgeRestricted T hT x.val y.val).map P = _
  rw [Measure.map_smul _ hP.aemeasurable, hmap]
  congr 1
  rw [← hmap, Measure.map_apply hP MeasurableSet.univ, Set.preimage_univ]


/-- On each physical cell the conditional row law is the coordinate marginal of
the conditioned physical bridge product, by `conditionalLaw_cell_marginal` and
`map_varianceTwoBridgeLaw_cell` (DOV Definition D:bridge-rep). -/
theorem conditionalLaw_physical_cell_marginal {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (a : Vertex (2 * k) ℓ → Vertex (2 * k) ℓ → Bool) (x : LegalFiber δ a)
    (i : Fin (2 * k)) (r : Fin ℓ) :
    let v := (vertexLabel a x (i, r)).val
    let h : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ := meshTime_lt t ht ℓ hℓ r
    let M := (Measure.pi (fun j => (brownianBridgeLaw h
      ((componentEndpointPair a v x).1.val j) ((componentEndpointPair a v x).2.val j)
      (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)))).restrict
          {X | ∀ u, StrictMono (fun j => X j u)}
    (conditionalLaw t ht hℓ δ ⟨x.val, x.property.2⟩).map (fun f =>
      ((f i).restrict (cell t ℓ r)).comp
        ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
          (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩) =
      ((M Set.univ)⁻¹ • M).map (fun Y => Y (vertexIndex a x (i, r))) := by
  intro v h M
  -- Recover the selected bridge by restriction, then translate the full component law.
  rw [conditionalLaw_cell_marginal t ht hℓ δ a x i r]
  rw [← map_varianceTwoBridgeLaw_cell t ht ℓ hℓ r
    (componentEndpointPair a v x).1 (componentEndpointPair a v x).2]
  have hF : Measurable (fun (X : Fin (componentRows a v).card →
      C(Set.Icc (0 : ℝ) (t / ℓ), ℝ)) j => (X j).comp (meshCellClock t ℓ r)) :=
    Measurable.of_eval fun j => (ContinuousMap.continuous_precomp
      (meshCellClock t ℓ r)).measurable.comp (measurable_pi_apply j)
  exact (Measure.map_map (measurable_pi_apply (vertexIndex a x (i, r))) hF).symm

end
end PathLaws.LastPassage.AiryBridgeGridMixture
