/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ForwardMeasurable
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment
public import LeanPool.LPPCommonDirection.Busemann.Process.TiltIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.JointMeasurability
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalBusemannField
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalFutureVariables
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.CoordinateLaw
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.DisjointFamilies

/-!
# Backward independence of directional fields

Forward-measurable directional fields depend only on future environment weights. Independence of
disjoint coordinate sets gives the backward-independence property of Theorem A.1(b) of
arXiv:1908.09040v3. This property supports the coalescence conclusion of Theorem A.4(b).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open LPPDifferentiability LPP.Busemann
open scoped ENNReal

namespace LPP.GeodesicGeometry.Canonical

/-- The environment version of the future observations in Theorem A.1(b) of
arXiv:1908.09040v3, including both signed directional fields. -/
def directionalEnvironmentFutureVariables
    {μ : Measure ℝ}
    (I : Set Lattice) (Bm Bp : StrongField μ)
    (ι : InteriorDirection → Bool → CoalescingTilt μ) (ω : Environment) :
    Sum {x : Lattice // x ∈ I}
      ({p : Lattice × Lattice // p.1 ∈ I ∧ p.1 ≤ p.2} × InteriorDirection × Bool) → ℝ
  | .inl x => ω x.val
  | .inr (p, ξ, right) =>
      _root_.LPP.GeodesicGeometry.directionalBusemannField
        Bm Bp ι ξ right p.val.1 p.val.2 ω

/-- Forward measurability of both branches and independent product
weights give backward independence of the canonical directional future
observations. This gives the environment-space version of Theorem A.1(b)
of arXiv:1908.09040v3. -/
theorem directional_environment_future_indep_past_of_isForwardMeasurable
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Bm Bp : StrongField μ)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hForward : ∀ h : CoalescingTilt μ,
      IsForwardMeasurable (Bm h) ∧ IsForwardMeasurable (Bp h)) :
    ∀ I : Set Lattice,
      let F := directionalEnvironmentFutureVariables I Bm Bp ι
      let T := fun ω : Environment =>
        fun x : {x : Lattice // ∀ z ∈ I, ¬ z ≤ x} => ω x.val
      Measurable F ∧ Measurable T ∧ IndepFun F T (environmentLaw μ) := by
  classical
  intro I
  let J : Set Lattice := {y | ∃ x ∈ I, x ≤ y}
  let FutureIndex := Sum {x : Lattice // x ∈ I}
    ({p : Lattice × Lattice // p.1 ∈ I ∧ p.1 ≤ p.2} × InteriorDirection × Bool)
  let FutureVector := FutureIndex → ℝ
  let FutureWeights : Environment → {x : Lattice // x ∈ J} → ℝ :=
    fun ω x => ω x.val
  let PastIndex := {x : Lattice // ∀ z ∈ I, ¬ z ≤ x}
  let PastWeights : Environment → PastIndex → ℝ := fun ω x => ω x.val
  let F : Environment → FutureVector := directionalEnvironmentFutureVariables I Bm Bp ι
  -- The future weight set is disjoint from the strict past in the statement.
  have hDisjoint : Disjoint J {z : Lattice | ∀ x ∈ I, ¬ x ≤ z} := by
    apply Set.disjoint_left.mpr
    intro z hzJ hzPast
    rcases hzJ with ⟨x, hxI, hxz⟩
    exact hzPast x hxI hxz
  -- Independent i.i.d. coordinates give independence of the complete future
  -- weight array and the complete strict-past array.
  have hArrays : IndepFun FutureWeights PastWeights (environmentLaw μ) := by
    exact ProbabilityBasics.indepFun_restrict_of_iIndepFun
      (environmentLaw μ) (fun z (ω : Environment) => ω z)
      (iIndepFun_environment_eval μ) (fun z => measurable_environment_eval z)
      J {z : Lattice | ∀ x ∈ I, ¬ x ≤ z} hDisjoint
  have hSigmaInd : Indep
      (MeasurableSpace.comap FutureWeights inferInstance)
      (MeasurableSpace.comap PastWeights inferInstance) (environmentLaw μ) := by
    exact (IndepFun_iff_Indep FutureWeights PastWeights (environmentLaw μ)).mp hArrays
  -- Every north-east weight observation belongs to the future weight sigma algebra.
  have hFutureWeightMeas :
      @Measurable Environment ({x : Lattice // x ∈ J} → ℝ)
        (MeasurableSpace.comap FutureWeights inferInstance) inferInstance
        FutureWeights := comap_measurable FutureWeights
  have hConeMeas (u : Lattice) (hu : u ∈ J) :
      @Measurable Environment ({z : Lattice // u ≤ z} → ℝ)
        (MeasurableSpace.comap FutureWeights inferInstance) inferInstance
        (fun ω z => ω z.val) := by
    let : MeasurableSpace Environment := MeasurableSpace.comap FutureWeights inferInstance
    apply measurable_pi_iff.mpr
    intro z
    have hzJ : z.val ∈ J := by
      rcases hu with ⟨x, hxI, hxu⟩
      exact ⟨x, hxI, le_trans hxu z.property⟩
    exact (measurable_pi_apply (⟨z.val, hzJ⟩ : {x : Lattice // x ∈ J})).comp
      hFutureWeightMeas
  have hForwardLe (u : Lattice) (hu : u ∈ J) :
      forwardWeightSigma u ≤ MeasurableSpace.comap FutureWeights inferInstance := by
    change MeasurableSpace.comap
      (fun ω : Environment => fun z : {x : Lattice // u ≤ x} => ω z.val)
      inferInstance ≤ MeasurableSpace.comap FutureWeights inferInstance
    exact (hConeMeas u hu).comap_le
  -- Both the original root weights and every selected increment are measurable
  -- with respect to the complete future weight array.
  have hFMeas : @Measurable Environment FutureVector
      (MeasurableSpace.comap FutureWeights inferInstance) inferInstance F := by
    let : MeasurableSpace Environment := MeasurableSpace.comap FutureWeights inferInstance
    apply measurable_pi_iff.mpr
    intro a
    cases a with
    | inl x =>
        have hxJ : x.val ∈ J := ⟨x.val, x.property, le_rfl⟩
        exact (measurable_pi_apply (⟨x.val, hxJ⟩ : {x : Lattice // x ∈ J})).comp
          hFutureWeightMeas
    | inr q =>
        rcases q with ⟨⟨⟨x, y⟩, hxI, hxy⟩, ξ, right⟩
        have hxJ : x ∈ J := ⟨x, hxI, le_rfl⟩
        have hRaw : Measurable[forwardWeightSigma x]
            (fun ω : Environment =>
              _root_.LPP.GeodesicGeometry.directionalBusemannField
                Bm Bp ι ξ right x y ω) := by
          dsimp [_root_.LPP.GeodesicGeometry.directionalBusemannField]
          split
          · exact (hForward (ι ξ right)).2 x x y le_rfl hxy
          · exact (hForward (ι ξ right)).1 x x y le_rfl hxy
        exact hRaw.mono (hForwardLe x hxJ) le_rfl
  -- The complete strict-past array is measurable with respect to its own sigma algebra.
  have hPastMeas : @Measurable Environment (PastIndex → ℝ)
      (MeasurableSpace.comap PastWeights inferInstance) inferInstance PastWeights :=
    comap_measurable PastWeights
  -- Independence of the generating sigma algebras passes to the two observations.
  have hObservedInd : Indep
      (MeasurableSpace.comap F inferInstance)
      (MeasurableSpace.comap PastWeights inferInstance) (environmentLaw μ) :=
    indep_of_indep_of_le hSigmaInd hFMeas.comap_le hPastMeas.comap_le
  have hFutureAmbient :
      @Measurable Environment ({x : Lattice // x ∈ J} → ℝ)
        inferInstance inferInstance FutureWeights := by
    apply measurable_pi_iff.mpr
    intro x
    exact measurable_environment_eval x.val
  have hPastAmbient : Measurable PastWeights := by
    apply measurable_pi_iff.mpr
    intro x
    exact measurable_environment_eval x.val
  have hFambient : Measurable F :=
    hFMeas.mono hFutureAmbient.comap_le le_rfl
  exact ⟨hFambient, hPastAmbient,
    (IndepFun_iff_Indep F PastWeights (environmentLaw μ)).mpr hObservedInd⟩

/-- For any process law with the canonical environment marginal, the lifted
directional fields satisfy backward independence. This is the independence
property in Theorem A.1(b) of arXiv:1908.09040v3. -/
theorem directional_backward_independence_of_environment_marginal
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (Bm Bp : StrongField μ)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hForward : ∀ h : CoalescingTilt μ,
      IsForwardMeasurable (Bm h) ∧ IsForwardMeasurable (Bp h)) :
    ∀ I : Set Lattice,
      IndepFun
        (directionalFutureVariables I
          (fun ξ right x y s =>
            _root_.LPP.GeodesicGeometry.directionalBusemannField
              Bm Bp ι ξ right x y (processEnvironment s)))
        (pastVariables I) P := by
  classical
  intro I
  let F : Environment →
      Sum {x : Lattice // x ∈ I}
        ({p : Lattice × Lattice // p.1 ∈ I ∧ p.1 ≤ p.2} × InteriorDirection × Bool) → ℝ :=
    directionalEnvironmentFutureVariables I Bm Bp ι
  let T : Environment → {x : Lattice // ∀ z ∈ I, ¬ z ≤ x} → ℝ :=
    fun ω x => ω x.val
  obtain ⟨hFMeas, hTMeas, hEnvInd⟩ :=
    directional_environment_future_indep_past_of_isForwardMeasurable μ Bm Bp ι hForward I
  let f : ProcessSample → _ := F ∘ processEnvironment
  let t : ProcessSample → _ := T ∘ processEnvironment
  -- The observations in Theorem A.1(b) are the environment observations after projection.
  have hFutureEq :
      directionalFutureVariables I
          (fun ξ right x y s =>
            _root_.LPP.GeodesicGeometry.directionalBusemannField
              Bm Bp ι ξ right x y (processEnvironment s)) = f := by
    funext s a
    cases a <;> rfl
  have hPastEq : pastVariables I = t := by
    funext s x
    rfl
  have hProcessMeas : Measurable processEnvironment := measurable_fst
  have hfMeas : Measurable f := hFMeas.comp hProcessMeas
  have htMeas : Measurable t := hTMeas.comp hProcessMeas
  -- The environment marginal identifies the joint and marginal observation laws.
  have hJoint : P.map (fun s => (f s, t s)) =
      (environmentLaw μ).map (fun ω => (F ω, T ω)) := by
    calc
      P.map (fun s => (f s, t s)) =
          (P.map processEnvironment).map (fun ω => (F ω, T ω)) := by
        change P.map (fun s => (F (processEnvironment s), T (processEnvironment s))) = _
        exact (Measure.map_map (hFMeas.prodMk hTMeas) hProcessMeas).symm
      _ = (environmentLaw μ).map (fun ω => (F ω, T ω)) := by
        rw [hWeightLaw]
  have hIdent : IdentDistrib (fun ω => (F ω, T ω))
      (fun s => (f s, t s)) (environmentLaw μ) P := by
    refine ⟨(hFMeas.prodMk hTMeas).aemeasurable,
      (hfMeas.prodMk htMeas).aemeasurable, ?_⟩
    exact hJoint.symm
  have hLiftInd : IndepFun f t P :=
    indepFun_of_identDistrib_pair hEnvInd hIdent
  rw [hFutureEq, hPastEq]
  exact hLiftInd

/-- Embed each environment into the process sample space by adjoining an array
of zeros. The image law has the weight marginal in Theorem A.1(a) of
arXiv:1908.09040v3. -/
theorem canonical_process_lift_has_weight_law
    (μ : Measure ℝ) :
    let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
    let P : Measure ProcessSample := (environmentLaw μ).map lift
    P.map processEnvironment = environmentLaw μ := by
  let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
  let P : Measure ProcessSample := (environmentLaw μ).map lift
  have hLift : Measurable lift := measurable_id.prodMk measurable_const
  change ((environmentLaw μ).map lift).map processEnvironment = environmentLaw μ
  change ((environmentLaw μ).map lift).map Prod.fst = environmentLaw μ
  rw [Measure.map_map measurable_fst hLift]
  change (environmentLaw μ).map id = environmentLaw μ
  rw [Measure.map_id]

/-- The zero-array ProcessSample lift supplies both the weight-law and
backward-independence properties of Theorem A.1(a)-(b) of
arXiv:1908.09040v3, using forward measurability of both branches. -/
theorem canonical_process_lift_has_weight_law_and_backward_independence
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Bm Bp : StrongField μ)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hForward : ∀ h : CoalescingTilt μ,
      IsForwardMeasurable (Bm h) ∧ IsForwardMeasurable (Bp h)) :
    let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
    let P : Measure ProcessSample := (environmentLaw μ).map lift
    P.map processEnvironment = environmentLaw μ ∧
      ∀ I : Set Lattice,
        IndepFun
          (directionalFutureVariables I
            (fun ξ right x y s =>
              _root_.LPP.GeodesicGeometry.directionalBusemannField
                Bm Bp ι ξ right x y (processEnvironment s)))
          (pastVariables I) P := by
  let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
  let P : Measure ProcessSample := (environmentLaw μ).map lift
  have hWeightLaw : P.map processEnvironment = environmentLaw μ :=
    canonical_process_lift_has_weight_law μ
  exact ⟨hWeightLaw,
    directional_backward_independence_of_environment_marginal
      μ P hWeightLaw Bm Bp ι hForward⟩

/-- The jointly measurable Strong Existence process has both branches forward
measurable, so its ProcessSample lift satisfies the backward-independence
property of Theorem A.1(b) of arXiv:1908.09040v3. -/
theorem exists_canonical_process_with_backward_independence
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : LPPStatements.HasAbsoluteMomentAbove μ 2) :
    ∃ Bm Bp : StrongField μ,
      IsCanonicalBusemannProcess μ Bm Bp ∧
      ∀ (ι : InteriorDirection → Bool → CoalescingTilt μ),
        let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
        let P : Measure ProcessSample := (environmentLaw μ).map lift
        P.map processEnvironment = environmentLaw μ ∧
          ∀ I : Set Lattice,
            IndepFun
              (directionalFutureVariables I
                (fun ξ right x y s =>
                  _root_.LPP.GeodesicGeometry.directionalBusemannField
                    Bm Bp ι ξ right x y (processEnvironment s)))
              (pastVariables I) P := by
  obtain ⟨Bm, Bp, hAgreement, hClass, hMean, hWithin, hCross, hLimits,
    hRealization, hUnique, _, hForward⟩ :=
    _root_.LPP.GeodesicGeometry.exists_unique_jointly_measurable_forward_strong_busemann_process
      μ hμ hmoment
  have hCanonical : IsCanonicalBusemannProcess μ Bm Bp :=
    (is_canonical_busemann_process_iff μ Bm Bp).2
      ⟨hAgreement, hClass, hMean, hWithin, hCross, hLimits, hRealization, hUnique⟩
  refine ⟨Bm, Bp, hCanonical, ?_⟩
  intro ι
  exact canonical_process_lift_has_weight_law_and_backward_independence
    μ Bm Bp ι hForward

end LPP.GeodesicGeometry.Canonical
