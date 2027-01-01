/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaBlockBridge
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobTopBridge
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Update
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Exterior
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ProductKernel

/-! Independent endpoint bridge sampling for interior Toda blocks. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- The coordinatewise affine bridge sampler is measurable, by
`continuous_brownianBridgePath_joint_provider`. -/
theorem measurable_block_bridge_sample {J : Type*}
    {a b : ℝ} (hab : a < b) :
    Measurable (fun q : ((J → ℝ × ℝ) × (J → C(ℝ≥0, ℝ))) =>
      fun i => brownianBridgePath hab (q.1 i).1 (q.1 i).2 (q.2 i)) := by
  -- Each output coordinate is the scalar jointly continuous bridge map.
  apply Measurable.of_eval
  intro i
  have hm : Measurable (fun q : (J → ℝ × ℝ) × (J → C(ℝ≥0, ℝ)) =>
      (q.1 i, q.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact (continuous_brownianBridgePath_joint_provider hab).measurable.comp hm

/-- The independent product endpoint sampler uses the scalar affine construction
`BrownianBridgeGibbs.bridgeKernel`. -/
noncomputable def blockBridgeKernel {J : Type*} [Fintype J]
    {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    Kernel (J → ℝ × ℝ) (J → C(Icc a b, ℝ)) :=
  BrownianBridgeGibbs.sampleKernel
    ⟨Measure.pi (fun _ : J => (W : Measure C(ℝ≥0, ℝ))), inferInstance⟩
    (fun p w i => brownianBridgePath hab (p i).1 (p i).2 (w i))
    (measurable_block_bridge_sample hab)

/-- The block sampler is a Markov kernel, by
`BrownianBridgeGibbs.isMarkovKernel_sampleKernel`. -/
instance blockBridgeKernel_isMarkov {J : Type*} [Fintype J]
    {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    IsMarkovKernel (blockBridgeKernel (J := J) hab W) :=
  BrownianBridgeGibbs.isMarkovKernel_sampleKernel _ _ _

/-- The block sampler has the finite product law of the scalar endpoint bridges,
by `Measure.pi_map_pi` and `BrownianBridgeGibbs.bridgeKernel_apply`. -/
theorem blockBridgeKernel_apply {J : Type*} [Fintype J]
    {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (p : J → ℝ × ℝ) :
    blockBridgeKernel hab W p = Measure.pi (fun i =>
      (brownianBridgeLaw hab (p i).1 (p i).2 W : Measure C(Icc a b, ℝ))) := by
  -- Push the independent samples through their coordinate bridge maps.
  change (Measure.pi (fun _ : J => (W : Measure C(ℝ≥0, ℝ)))).map
    (fun w i => brownianBridgePath hab (p i).1 (p i).2 (w i)) = _
  have hm (i : J) : AEMeasurable
      (fun w : C(ℝ≥0, ℝ) => brownianBridgePath hab (p i).1 (p i).2 w) W :=
    ((continuous_brownianBridgePath_joint_provider hab).comp
      ((continuous_const : Continuous (fun _ : C(ℝ≥0, ℝ) => p i)).prodMk
        continuous_id)).measurable.aemeasurable
  rw [Measure.pi_map_pi hm]
  rfl

local instance exterior_locallyCompact (a b : ℝ≥0) :
    LocallyCompactSpace ↥(Iic a ∪ Ici b) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

/-- Independent Brownian paths conditioned on their full exterior pieces have
the product of endpoint bridge laws. This is the finite-vector form of
`BrownianBridgeGibbs.hasCondDistrib_segment_given_exterior`. -/
private theorem free_vector_interior_bridge_joint_finite (J : Type*) [Fintype J]
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : J → ℝ) {a b : ℝ≥0} (hab : a < b) :
    let O := fun (w : J → C(ℝ≥0, ℝ)) i =>
      (⟨fun v : ↥(Iic a ∪ Ici b) => x i + w i v.val, by fun_prop⟩ :
        C(↥(Iic a ∪ Ici b), ℝ))
    let S := fun (w : J → C(ℝ≥0, ℝ)) i =>
      (⟨fun u : Icc (a : ℝ) (b : ℝ) =>
        x i + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩ :
        C(Icc (a : ℝ) (b : ℝ), ℝ))
    let endpoint := fun (o : J → C(↥(Iic a ∪ Ici b), ℝ)) i =>
      (o i ⟨a, Or.inl le_rfl⟩, o i ⟨b, Or.inr le_rfl⟩)
    ∃ K : Kernel (J → C(↥(Iic a ∪ Ici b), ℝ))
        (J → C(Icc (a : ℝ) (b : ℝ), ℝ)),
      IsMarkovKernel K ∧
      (∀ o, K o = blockBridgeKernel (show (a : ℝ) < b from hab) W (endpoint o)) ∧
      (Measure.pi (fun _ : J => W.toMeasure)).map (fun w => (O w, S w)) =
        ((Measure.pi (fun _ : J => W.toMeasure)).map O) ⊗ₘ K := by
  classical
  dsimp only
  let E := C(↥(Iic a ∪ Ici b), ℝ)
  let T := C(Icc (a : ℝ) (b : ℝ), ℝ)
  let O (i : J) (w : C(ℝ≥0, ℝ)) : E :=
    ⟨fun v => x i + w v.val, by fun_prop⟩
  let S (i : J) (w : C(ℝ≥0, ℝ)) : T :=
    ⟨fun u => x i + w ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩
  let ep (o : J → E) i := (o i ⟨a, Or.inl le_rfl⟩, o i ⟨b, Or.inr le_rfl⟩)
  have hO (i) : Measurable (O i) := ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add (ContinuousMap.measurable_eval v.val)
  have hS (i) : Measurable (S i) := ContinuousMap.measurable_iff_eval.mpr fun u =>
    measurable_const.add (ContinuousMap.measurable_eval (⟨u.val,
        a.coe_nonneg.trans u.property.1⟩ : ℝ≥0))
  have hep : Measurable ep := .of_eval fun i =>
    ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).prodMk
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))
  let K := (blockBridgeKernel (show (a : ℝ) < b from hab) W).comap ep hep
  -- Apply the scalar exterior disintegration separately at each starting point.
  have scalar (i : J) :=
    BrownianBridgeGibbs.hasCondDistrib_segment_given_exterior W hW (x i) hab
  choose κ hκ hκapply _ hjoint using scalar
  let (i : J) : IsMarkovKernel (κ i) := hκ i
  have hK (o : J → E) : K o = Measure.pi (fun i => κ i (o i)) := by
    change blockBridgeKernel (show (a : ℝ) < b from hab) W (ep o) = _
    rw [blockBridgeKernel_apply]
    congr 1
    funext i
    exact (hκapply i (o i)).symm
  let μ : J → Measure E := fun i => W.toMeasure.map (O i)
  let (i : J) : IsProbabilityMeasure (μ i) := (Measure.isProbabilityMeasure_map_iff (hO
    i).aemeasurable).2 inferInstance
  -- Map the independent inputs to scalar pairs and regroup their joint laws.
  have hpairs : (Measure.pi (fun _ : J => W.toMeasure)).map
      (fun w i => (O i (w i), S i (w i))) = Measure.pi (fun i => μ i ⊗ₘ κ i) := by
    rw [Measure.pi_map_pi (fun i => ((hO i).prodMk (hS i)).aemeasurable)]
    congr 1
    funext i
    exact hjoint i
  -- Regroup on a Fin enumeration and transport its two vector marginals.
  let e := (Fintype.equivFin J).symm
  let eE := MeasurableEquiv.piCongrLeft (fun _ : J => E) e
  let eT := MeasurableEquiv.piCongrLeft (fun _ : J => T) e
  let eP := MeasurableEquiv.piCongrLeft (fun _ : J => E × T) e
  let Kf := (K.comap eE eE.measurable).map eT.symm
  have hKf (p) : Kf p = Measure.pi (fun i => κ (e i) (p i)) := by
    rw [Kernel.map_apply _ eT.symm.measurable]
    change (K (eE p)).map eT.symm = _
    rw [hK]
    have h := Measure.pi_map_piCongrLeft e.symm (fun i => κ (e i) (p i))
    simp only [Equiv.apply_symm_apply] at h
    have heE (i : J) : eE p i = p (e.symm i) := by
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => E) e p j
    simp_rw [heE]
    have heT : (eT.symm : (J → T) → _) = MeasurableEquiv.piCongrLeft (fun _ => T) e.symm := by
      funext z j
      change (Equiv.piCongrLeft (fun _ => T) e).symm z j =
        Equiv.piCongrLeft (fun _ => T) e.symm z j
      simp [Equiv.piCongrLeft_apply]
    rw [heT]
    exact h
  let : IsMarkovKernel Kf := ⟨fun p => by rw [hKf]; infer_instance⟩
  have hret : Measurable (fun p : (Fin (Fintype.card J) → E) × (Fin (Fintype.card J) → T) =>
      (eE p.1, eT p.2)) :=
    (eE.measurable.comp measurable_fst).prodMk (eT.measurable.comp measurable_snd)
  have hf := PathLaws.ProductKernel.regroup_compProd (fun i => μ (e i))
    (fun i => κ (e i)) Kf hKf
  have ht : ((Measure.pi (fun i => μ (e i))) ⊗ₘ Kf).map
      (fun p => (eE p.1, eT p.2)) = Measure.pi μ ⊗ₘ K := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf hret]
    have hfun : Measurable (fun p : (Fin (Fintype.card J) → E) × (Fin (Fintype.card J) → T) => f (eE
      p.1, eT p.2)) := hf.comp hret
    rw [Measure.lintegral_compProd hfun,
      Measure.lintegral_compProd hf, ← Measure.pi_map_piCongrLeft e μ,
      lintegral_map (hf.lintegral_kernel_prod_right' (κ := K)) eE.measurable]
    apply lintegral_congr
    intro p
    rw [Kernel.map_apply _ eT.symm.measurable]
    change (∫⁻ z, f (eE p, eT z) ∂(K (eE p)).map eT.symm) = _
    have hg : Measurable (fun z : Fin (Fintype.card J) → T => f (eE p, eT z)) :=
      hf.comp (measurable_const.prodMk eT.measurable)
    rw [lintegral_map hg eT.symm.measurable]
    simp only [eT.apply_symm_apply]
    rfl
  have hreg := congrArg (fun m => m.map (fun p => (eE p.1, eT p.2))) hf
  rw [ht, Measure.map_map hret (by fun_prop)] at hreg
  have hmap : Measurable (fun p : J → E × T =>
      (fun i => (p i).1, fun i => (p i).2)) :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hpair : Measurable (fun w : J → C(ℝ≥0, ℝ) =>
      fun i => (O i (w i), S i (w i))) := .of_eval fun i =>
    ((hO i).comp (measurable_pi_apply i)).prodMk ((hS i).comp (measurable_pi_apply i))
  have hobsmap : (Measure.pi (fun _ : J => W.toMeasure)).map
      (fun w i => O i (w i)) = Measure.pi μ := by
    exact Measure.pi_map_pi (fun i => (hO i).aemeasurable)
  refine ⟨K, inferInstance, fun _ => rfl, ?_⟩
  change (Measure.pi (fun _ : J => W.toMeasure)).map
    (fun w => (fun i => O i (w i), fun i => S i (w i))) = _
  rw [hobsmap]
  have hregJ : (Measure.pi fun i => μ i ⊗ₘ κ i).map
      (fun p => (fun i => (p i).1, fun i => (p i).2)) = Measure.pi μ ⊗ₘ K := by
    rw [← Measure.pi_map_piCongrLeft e (fun i => μ i ⊗ₘ κ i), Measure.map_map hmap eP.measurable]
    convert hreg using 2
    funext p
    apply Prod.ext <;> funext i <;> obtain ⟨j, rfl⟩ := e.surjective i <;>
      simp only [Function.comp_apply, eP, eE, eT, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [← hregJ, ← hpairs, Measure.map_map hmap hpair]
  rfl

/-- Independent Brownian paths conditioned on their full exterior pieces have
the product of endpoint bridge laws. This is the finite-vector form of
`BrownianBridgeGibbs.hasCondDistrib_segment_given_exterior`. -/
theorem free_vector_interior_bridge_joint (k : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : Fin k → ℝ) {a b : ℝ≥0} (hab : a < b) :
    let O := fun (w : Fin k → C(ℝ≥0, ℝ)) i =>
      (⟨fun v : ↥(Iic a ∪ Ici b) => x i + w i v.val, by fun_prop⟩ :
        C(↥(Iic a ∪ Ici b), ℝ))
    let S := fun (w : Fin k → C(ℝ≥0, ℝ)) i =>
      (⟨fun u : Icc (a : ℝ) (b : ℝ) =>
        x i + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩ :
        C(Icc (a : ℝ) (b : ℝ), ℝ))
    let endpoint := fun (o : Fin k → C(↥(Iic a ∪ Ici b), ℝ)) i =>
      (o i ⟨a, Or.inl le_rfl⟩, o i ⟨b, Or.inr le_rfl⟩)
    ∃ K : Kernel (Fin k → C(↥(Iic a ∪ Ici b), ℝ))
        (Fin k → C(Icc (a : ℝ) (b : ℝ), ℝ)),
      IsMarkovKernel K ∧
      (∀ o, K o = blockBridgeKernel (show (a : ℝ) < b from hab) W (endpoint o)) ∧
      (Measure.pi (fun _ : Fin k => W.toMeasure)).map (fun w => (O w, S w)) =
        ((Measure.pi (fun _ : Fin k => W.toMeasure)).map O) ⊗ₘ K :=
  free_vector_interior_bridge_joint_finite (Fin k) W hW x hab

-- An independent observation can be adjoined to the conditioning data.
private theorem adjoin_joint {A E L : Type*}
    [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace L]
    (μ : Measure A) (ν : Measure L) [SFinite μ] [SFinite ν]
    (κ : Kernel A E) [IsMarkovKernel κ] :
    ((μ ⊗ₘ κ).prod ν).map (fun p => ((p.1.1, p.2), p.1.2)) =
      (μ.prod ν) ⊗ₘ (κ.comap Prod.fst measurable_fst) := by
  -- Fubini swaps the bridge and independent complement integrations.
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun p : (A × E) × L => f ((p.1.1, p.2), p.1.2)) := by
    fun_prop
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ hm.aemeasurable,
    Measure.lintegral_compProd hm.lintegral_prod_right,
    Measure.lintegral_compProd hf,
    lintegral_prod _ (hf.lintegral_kernel_prod_right'
      (κ := κ.comap Prod.fst measurable_fst)).aemeasurable]
  apply lintegral_congr
  intro e
  rw [lintegral_lintegral_swap]
  · rfl
  · exact (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable

/-- Independent complement paths may be included in the observation without
changing the block bridge kernel, by `free_vector_interior_bridge_joint` and
`Measure.lintegral_compProd`. -/
private theorem free_vector_interior_bridge_with_independent_complement_finite (J : Type*) [Fintype
  J]
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : J → ℝ) {a b : ℝ≥0} (hab : a < b)
    {L : Type*} [MeasurableSpace L] (ν : Measure L) [IsProbabilityMeasure ν] :
    let O := fun (w : J → C(ℝ≥0, ℝ)) i =>
      (⟨fun v : ↥(Iic a ∪ Ici b) => x i + w i v.val, by fun_prop⟩ :
        C(↥(Iic a ∪ Ici b), ℝ))
    let S := fun (w : J → C(ℝ≥0, ℝ)) i =>
      (⟨fun u : Icc (a : ℝ) (b : ℝ) =>
        x i + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩ :
        C(Icc (a : ℝ) (b : ℝ), ℝ))
    ∃ K : Kernel ((J → C(↥(Iic a ∪ Ici b), ℝ)) × L)
        (J → C(Icc (a : ℝ) (b : ℝ), ℝ)),
      IsMarkovKernel K ∧
      (∀ o, K o = blockBridgeKernel (show (a : ℝ) < b from hab) W
        (fun i => (o.1 i ⟨a, Or.inl le_rfl⟩, o.1 i ⟨b, Or.inr le_rfl⟩))) ∧
      ((Measure.pi (fun _ : J => W.toMeasure)).prod ν).map
        (fun p => ((O p.1, p.2), S p.1)) =
      (((Measure.pi (fun _ : J => W.toMeasure)).map O).prod ν) ⊗ₘ K := by
  classical
  dsimp only
  let E := C(↥(Iic a ∪ Ici b), ℝ)
  let T := C(Icc (a : ℝ) (b : ℝ), ℝ)
  let O (w : J → C(ℝ≥0, ℝ)) : J → E := fun i =>
    ⟨fun v => x i + w i v.val, by fun_prop⟩
  let S (w : J → C(ℝ≥0, ℝ)) : J → T := fun i =>
    ⟨fun u => x i + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩
  have hO : Measurable O := .of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add ((ContinuousMap.measurable_eval v.val).comp (measurable_pi_apply i))
  have hS : Measurable S := .of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    measurable_const.add ((ContinuousMap.measurable_eval
      (⟨u.val, a.coe_nonneg.trans u.property.1⟩ : ℝ≥0)).comp (measurable_pi_apply i))
  -- Use the vector bridge law and carry the independent observation alongside it.
  obtain ⟨κ, hκ, hκapply, hjoint⟩ := free_vector_interior_bridge_joint_finite J W hW x hab
  let : IsMarkovKernel κ := hκ
  let μ := Measure.pi (fun _ : J => W.toMeasure)
  let K : Kernel ((J → E) × L) (J → T) :=
    κ.comap Prod.fst measurable_fst
  change μ.map (fun w => (O w, S w)) = (μ.map O) ⊗ₘ κ at hjoint
  refine ⟨K, inferInstance, fun o => hκapply o.1, ?_⟩
  change (μ.prod ν).map (fun p => ((O p.1, p.2), S p.1)) = (μ.map O).prod ν ⊗ₘ K
  have hraw : (μ.prod ν).map (fun p => ((O p.1, S p.1), p.2)) =
      ((μ.map O) ⊗ₘ κ).prod ν := by
    rw [← hjoint]
    have hprod := (Measure.map_prod_map μ ν (hO.prodMk hS) measurable_id).symm
    rw [Measure.map_id] at hprod
    convert hprod using 1
    congr 1
  have hh := congrArg (fun m => m.map (fun p : ((J → E) × (J → T)) × L =>
    ((p.1.1, p.2), p.1.2))) hraw
  have hpair : Measurable (fun p : (J → C(ℝ≥0, ℝ)) × L =>
      ((O p.1, S p.1), p.2)) := by fun_prop
  rw [Measure.map_map (by fun_prop) hpair, adjoin_joint] at hh
  exact hh

/-- Independent complement paths may be included in the observation without
changing the block bridge kernel, by `free_vector_interior_bridge_joint` and
`Measure.lintegral_compProd`. -/
theorem free_vector_interior_bridge_with_independent_complement (k : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : Fin k → ℝ) {a b : ℝ≥0} (hab : a < b)
    {L : Type*} [MeasurableSpace L] (ν : Measure L) [IsProbabilityMeasure ν] :
    let O := fun (w : Fin k → C(ℝ≥0, ℝ)) i =>
      (⟨fun v : ↥(Iic a ∪ Ici b) => x i + w i v.val, by fun_prop⟩ :
        C(↥(Iic a ∪ Ici b), ℝ))
    let S := fun (w : Fin k → C(ℝ≥0, ℝ)) i =>
      (⟨fun u : Icc (a : ℝ) (b : ℝ) =>
        x i + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩ :
        C(Icc (a : ℝ) (b : ℝ), ℝ))
    ∃ K : Kernel ((Fin k → C(↥(Iic a ∪ Ici b), ℝ)) × L)
        (Fin k → C(Icc (a : ℝ) (b : ℝ), ℝ)),
      IsMarkovKernel K ∧
      (∀ o, K o = blockBridgeKernel (show (a : ℝ) < b from hab) W
        (fun i => (o.1 i ⟨a, Or.inl le_rfl⟩, o.1 i ⟨b, Or.inr le_rfl⟩))) ∧
      ((Measure.pi (fun _ : Fin k => W.toMeasure)).prod ν).map
        (fun p => ((O p.1, p.2), S p.1)) =
      (((Measure.pi (fun _ : Fin k => W.toMeasure)).map O).prod ν) ⊗ₘ K :=
  free_vector_interior_bridge_with_independent_complement_finite (Fin k) W hW x hab ν

/-- Continuous paths on the closed window with endpoints `a` and `b`. -/
abbrev InteriorBlockWindow (a b : ℝ≥0) := C(Icc (a : ℝ) (b : ℝ), ℝ)
/-- Times outside the open interior window and at or before `t`. -/
abbrev InteriorBlockExterior (t a b : ℝ≥0) := ↥((Iic a ∪ Ici b) ∩ Iic t)
/-- The selected rows outside the window together with the unselected rows on the full interval. -/
abbrev InteriorBlockObservation {N : ℕ} (I : Finset (Fin (N + 1))) (t a b : ℝ≥0) :=
  ({i // i ∈ I} → C(InteriorBlockExterior t a b, ℝ)) ×
    ({i // i ∉ I} → InteriorBlockWindow 0 t)

local instance exteriorCompact (t a b : ℝ≥0) :
    LocallyCompactSpace (InteriorBlockExterior t a b) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace

/-- Read the exterior observation of the rows translated by the initial Toda state. -/
def observeInteriorBlock {N : ℕ} (I : Finset (Fin (N + 1))) (t a b : ℝ≥0)
    (x : TodaState N) (w : InputPaths N) : InteriorBlockObservation I t a b :=
  (fun i => ⟨fun v => x i + w i v.val, by fun_prop⟩,
    fun i => brownianSegment t (x i) (w i))

/-- Read the translated selected rows on the interior window. -/
def interiorBlockSegment {N : ℕ} (I : Finset (Fin (N + 1))) (a b : ℝ≥0)
    (x : TodaState N) (w : InputPaths N) : {i // i ∈ I} → InteriorBlockWindow a b :=
  fun i => ⟨fun u => x i + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩

/-- The boundary heights at both ends of the window, extracted from the exterior observation. -/
def interiorBlockEndpoints {N : ℕ} {I : Finset (Fin (N + 1))} {t a b : ℝ≥0}
    (hab : a < b) (hbt : b ≤ t) (o : InteriorBlockObservation I t a b) :
    {i // i ∈ I} → ℝ × ℝ :=
  fun i => (o.1 i ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩, o.1 i ⟨b, Or.inr le_rfl, hbt⟩)

/-- The observation in `free_toda_interior_block_joint` is measurable; this
interface permits pushing a density through the observation. -/
theorem measurable_observe {N : ℕ} (I : Finset (Fin (N + 1))) (t a b : ℝ≥0)
    (x : TodaState N) : Measurable (observeInteriorBlock I t a b x) :=
  (Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add ((ContinuousMap.measurable_eval v.val).comp (measurable_pi_apply (X :=
        fun _
      : Fin (N + 1) => C(ℝ≥0, ℝ)) i.val))).prodMk
  (Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add ((ContinuousMap.measurable_eval (⟨v.val, v.property.1⟩ : ℝ≥0)).comp
      (measurable_pi_apply (X := fun _ : Fin (N + 1) => C(ℝ≥0, ℝ)) i.val)))

/-- The segment in `free_toda_interior_block_joint` is measurable; this
interface permits pushing a density through the joint observation. -/
theorem measurable_segment {N : ℕ} (I : Finset (Fin (N + 1))) (a b : ℝ≥0)
    (x : TodaState N) : Measurable (interiorBlockSegment I a b x) :=
  .of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add ((ContinuousMap.measurable_eval
      (⟨v.val, a.coe_nonneg.trans v.property.1⟩ : ℝ≥0)).comp (measurable_pi_apply (X :=
          fun _ : Fin (N + 1)
        => C(ℝ≥0, ℝ)) i.val))

/-- The exterior observation recovers both bridge endpoints by
`ContinuousMap.measurable_eval`, as in `blockBridgeKernel_apply`. -/
theorem measurable_endpoints {N : ℕ} {I : Finset (Fin (N + 1))} {t a b : ℝ≥0}
    (hab : a < b) (hbt : b ≤ t) : Measurable (@interiorBlockEndpoints N I t a b hab hbt) :=
  .of_eval fun i =>
    ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_fst))

/-- The free fixed-start law on the finite horizon, by
`free_vector_interior_bridge_with_independent_complement` and
`measurePreserving_piEquivPiSubtypeProd`. -/
theorem free_toda_interior_block_joint (N : ℕ) (I : Finset (Fin (N + 1)))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t) :
    let P := brownianInputLaw N W
    let O := observeInteriorBlock I t a b x
    let U := interiorBlockSegment I a b x
    let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) W).comap
      (interiorBlockEndpoints hab hbt) (measurable_endpoints hab hbt)
    P.map (fun w => (O w, U w)) = (P.map O) ⊗ₘ κ := by
  classical
  intro P O U κ
  let J := {i // i ∈ I}
  let L := {i // i ∉ I} → C(ℝ≥0, ℝ)
  let A := (J → C(↥(Iic a ∪ Ici b), ℝ)) × L
  let X := J → InteriorBlockWindow a b
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (N + 1) => C(ℝ≥0, ℝ))
    (fun i => i ∈ I)
  let μ := Measure.pi (fun _ : J => W.toMeasure)
  let ν := Measure.pi (fun _ : {i // i ∉ I} => W.toMeasure)
  let O₀ (w : J → C(ℝ≥0, ℝ)) (i : J) : C(↥(Iic a ∪ Ici b), ℝ) :=
    ⟨fun v => x i.val + w i v.val, by fun_prop⟩
  let U₀ (w : J → C(ℝ≥0, ℝ)) (i : J) : InteriorBlockWindow a b :=
    ⟨fun u => x i.val + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩
  let r (p : (J → C(↥(Iic a ∪ Ici b), ℝ)) × L) : InteriorBlockObservation I t a b :=
    (fun (i : J) => ⟨fun v : InteriorBlockExterior t a b => p.1 i ⟨v.val, v.property.1⟩,
        by fun_prop⟩,
      fun (i : {i // i ∉ I}) => brownianSegment t (x i.val) (p.2 i))
  have hr : Measurable r :=
    (Measurable.of_eval fun (i : J) => ContinuousMap.measurable_iff_eval.mpr fun (v :
      InteriorBlockExterior t a b) =>
      (ContinuousMap.measurable_eval (⟨v.val, v.property.1⟩ : ↥(Iic a ∪ Ici b))).comp
        ((measurable_pi_apply i).comp measurable_fst)).prodMk
    (Measurable.of_eval fun (i : {i // i ∉ I}) => ContinuousMap.measurable_iff_eval.mpr fun (v : Icc
      (0 : ℝ) (t : ℝ)) =>
      measurable_const.add ((ContinuousMap.measurable_eval (⟨v.val, v.property.1⟩ : ℝ≥0)).comp
        ((measurable_pi_apply i).comp measurable_snd)))
  -- Split the input coordinate product and apply the free vector joint law.
  have he : P.map e = μ.prod ν := by
    change (Measure.pi (fun _ : Fin (N + 1) => W.toMeasure)).map e = _
    convert (measurePreserving_piEquivPiSubtypeProd (fun _ => W.toMeasure) (fun i => i ∈ I)).map_eq
  obtain ⟨B, hB, hBa, hj⟩ := free_vector_interior_bridge_with_independent_complement_finite
    J W hW (fun i => x i) hab ν
  let : IsMarkovKernel B := hB
  have hO₀ : Measurable O₀ := .of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add ((ContinuousMap.measurable_eval v.val).comp (measurable_pi_apply i))
  have hU₀ : Measurable U₀ := .of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add ((ContinuousMap.measurable_eval
      (⟨v.val, a.coe_nonneg.trans v.property.1⟩ : ℝ≥0)).comp (measurable_pi_apply i))
  have hpair : Measurable (fun p : (J → C(ℝ≥0, ℝ)) × L =>
      ((O₀ p.1, p.2), U₀ p.1)) := by fun_prop
  change (μ.prod ν).map (fun p => ((O₀ p.1, p.2), U₀ p.1)) = (μ.map O₀).prod ν ⊗ₘ B at hj
  -- Truncate the exterior at the horizon, retaining the endpoints used by the kernel.
  have htransport : (((μ.map O₀).prod ν) ⊗ₘ B).map (fun p : A × X => (r p.1, p.2)) =
      (((μ.map O₀).prod ν).map r) ⊗ₘ κ := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop),
      Measure.lintegral_compProd hf, lintegral_map (hf.lintegral_kernel_prod_right' (κ := κ)) hr]
    exact lintegral_congr fun p => by rw [hBa p]; rfl
  have h := congrArg (fun m => m.map (fun p : A × X => (r p.1, p.2))) hj
  rw [htransport, Measure.map_map (by fun_prop) hpair, ← he,
    Measure.map_map (by fun_prop) e.measurable] at h
  change P.map (fun w => (O w, U w)) = _ at h
  have hfst := congrArg Measure.fst h
  rw [Measure.fst_map_prodMk (measurable_observe I t a b x) (measurable_segment I a b x),
    Measure.fst_compProd] at hfst
  rwa [← hfst] at h

/-- The coordinate assembly used by `exists_block_bridge_disintegration`, with
complementary paths restricted to the resampling window. -/
def interiorBlockWindowPaths {N : ℕ} {I : Finset (Fin (N + 1))} {t a b : ℝ≥0}
    (hbt : b ≤ t) (o : InteriorBlockObservation I t a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (i : Fin (N + 1)) :
    InteriorBlockWindow a b :=
  if hi : i ∈ I then z ⟨i, hi⟩ else
    ⟨fun u => o.2 ⟨i, hi⟩ ⟨u.val, a.coe_nonneg.trans u.property.1, u.property.2.trans hbt⟩,
        by fun_prop⟩

/-- The incident-bond potential of `toda_block_weight_factorization`, evaluated
using the proposed block and the observed complementary paths. -/
noncomputable def interiorBlockPotential {N : ℕ} {I : Finset (Fin (N + 1))} {t a b : ℝ≥0}
    (hbt : b ≤ t) (o : InteriorBlockObservation I t a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (u : Icc (a : ℝ) (b : ℝ)) : ℝ :=
  ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then
    Real.exp (interiorBlockWindowPaths hbt o z i.succ u - interiorBlockWindowPaths hbt o z
      i.castSucc u) else 0

/-- Integrability and weight bounds from `toda_block_weight_factorization` on
the proposed block and the observed complementary paths. -/
theorem interior_block_weight_data {N : ℕ} (I : Finset (Fin (N + 1))) {t a b : ℝ≥0}
    (hbt : b ≤ t) :
    let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
    let V := interiorBlockPotential (I := I) hbt
    let ρ := fun o z => Real.exp (-(∫ u, V o z u ∂τ))
    (∀ o z, Integrable (V o z) τ) ∧ Measurable (Function.uncurry ρ) ∧
      (∀ o z, 0 < ρ o z ∧ ρ o z ≤ 1) := by
  intro τ V ρ
  -- Assemble the full window from the two disjoint sets of coordinates.
  have hm : Measurable (Function.uncurry (interiorBlockWindowPaths (I := I) hbt)) := .of_eval fun i
    => by
    by_cases hi : i ∈ I
    · simpa only [Function.comp_def, Function.uncurry, interiorBlockWindowPaths, dite_eq_left hi]
      using
        (measurable_pi_apply (X := fun _ : {i // i ∈ I} => InteriorBlockWindow a b)
          ⟨i, hi⟩).comp (measurable_snd (α := InteriorBlockObservation I t a b))
    · apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      simp only [Function.uncurry, interiorBlockWindowPaths, dite_eq_right hi, ContinuousMap.coe_mk]
      let u' : Icc ((0 : ℝ≥0) : ℝ) (t : ℝ) :=
        ⟨u.val, a.coe_nonneg.trans u.property.1, u.property.2.trans hbt⟩
      exact (ContinuousMap.measurable_eval u').comp
        ((measurable_pi_apply (X := fun _ : {i // i ∉ I} => InteriorBlockWindow 0 t)
          ⟨i, hi⟩).comp (measurable_snd.comp measurable_fst))
  -- Transfer the incident-bond bounds and measurability to the assembled window.
  obtain ⟨_, hi, hρ, _, hb, _⟩ := toda_block_weight_factorization N (a : ℝ) (b : ℝ) I
  dsimp only [V, ρ, interiorBlockPotential]
  exact ⟨fun o z => (hi (interiorBlockWindowPaths hbt o z)).1, hρ.comp hm,
    fun o z => (hb (interiorBlockWindowPaths hbt o z)).1⟩

/-- The incident-bond tilt of the product bridge law, normalized by
`TodaBridgeNormalization.bounded_weight` and
`BrownianBridgeGibbs.tiltedKernel_apply`. The composition-product identity
allows an exterior-measurable density factor. -/
theorem exists_interior_block_tilt (N : ℕ) (I : Finset (Fin (N + 1)))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t) :
    let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
    let ρ := fun (o : InteriorBlockObservation I t a b) z =>
      Real.exp (-(∫ u, interiorBlockPotential hbt o z u ∂τ))
    let F := fun o => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 W : Measure (InteriorBlockWindow a b))
    ∃ B : Kernel (InteriorBlockObservation I t a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel B ∧ (∀ o, Integrable (ρ o) (F o) ∧
        0 < (∫ z, ρ o z ∂F o) ∧
        B o = (ENNReal.ofReal (∫ z, ρ o z ∂F o))⁻¹ •
          (F o).withDensity (fun z => ENNReal.ofReal (ρ o z))) ∧
      ∀ (μ : Measure (InteriorBlockObservation I t a b)) [SFinite μ]
        (c : InteriorBlockObservation I t a b → ℝ≥0∞), Measurable c →
        let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) W).comap
          (interiorBlockEndpoints hab hbt) (measurable_endpoints hab hbt)
        let J := (μ ⊗ₘ κ).withDensity (fun p => c p.1 * ENNReal.ofReal (ρ p.1 p.2))
        J = J.fst ⊗ₘ B := by
  intro τ ρ F
  obtain ⟨_, hm, hb⟩ := interior_block_weight_data I hbt
  let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) W).comap
    (interiorBlockEndpoints (I := I) hab hbt) (measurable_endpoints hab hbt)
  let : IsMarkovKernel κ := inferInstance
  have hκ o : κ o = F o := blockBridgeKernel_apply _ _ _
  let v : InteriorBlockObservation I t a b → ({i // i ∈ I} → InteriorBlockWindow a b) → ℝ≥0 :=
    fun o z => ⟨ρ o z, (hb o z).1.le⟩
  have hv : Measurable (Function.uncurry v) := hm.nnreal_mk
  have hp : ∀ o z, 0 < v o z := fun o z => (hb o z).1
  have hvb : ∀ o z, v o z ≤ 1 := fun o z => (hb o z).2
  -- Tilt the measurable free kernel and use the bounds on each fiber.
  let B := BrownianBridgeGibbs.tiltedKernel κ v hv hp 1 hvb
  let : IsMarkovKernel B := BrownianBridgeGibbs.isMarkovKernel_tiltedKernel κ v hv hp 1 hvb
  refine ⟨B, inferInstance, fun o => ?_, ?_⟩
  · rw [← hκ o]
    have hdata := TodaBridgeNormalization.bounded_weight (κ o) (ρ o)
      hm.of_uncurry_left (fun z => (hb o z).1) (fun z => (hb o z).2)
    refine ⟨hdata.1, hdata.2.1, ?_⟩
    have hm₀ : (BrownianBridgeGibbs.tiltMass κ v hv hp 1 hvb o).val =
        ENNReal.ofReal (∫ z, ρ o z ∂κ o) :=
      (lintegral_congr fun z => ENNReal.ofReal_coe_nnreal.symm).trans
        (ofReal_integral_eq_lintegral_ofReal hdata.1 (ae_of_all _ fun z => (hb o z).1.le)).symm
    -- Express the kernel normalization in terms of the real integral.
    rw [BrownianBridgeGibbs.tiltedKernel_apply κ v hv hp 1 hvb o, hm₀,
      ← withDensity_smul _ hm.of_uncurry_left.ennreal_ofReal]
    congr 1
    funext z
    rw [Pi.smul_apply, smul_eq_mul]
    exact congrArg (_ * ·) (ENNReal.ofReal_coe_nnreal (p := v o z)).symm
  · intro μ _ c hc κ' J
    -- Absorb the normalizing mass into the observed marginal and cancel it in each fiber.
    let m := fun o => (BrownianBridgeGibbs.tiltMass κ v hv hp 1 hvb o).val
    have hm₀ : Measurable m := BrownianBridgeGibbs.measurable_tiltMass κ v hv hp 1 hvb
    have hg : Measurable (Function.uncurry (fun o z => (m o)⁻¹ * (v o z : ℝ≥0∞))) :=
      (hm₀.comp measurable_fst).inv.mul hv.coe_nnreal_ennreal
    have he : (μ.withDensity (fun o => c o * m o)) ⊗ₘ B = J := by
      have : IsSFiniteKernel (κ.withDensity (fun o z => (m o)⁻¹ * (v o z : ℝ≥0∞))) :=
        inferInstanceAs (IsSFiniteKernel B)
      change (μ.withDensity _) ⊗ₘ (κ.withDensity _) = (μ ⊗ₘ κ).withDensity _
      rw [Measure.withDensity_compProd_withDensity (f := fun o => c o * m o) (hc.mul hm₀) hg]
      apply congrArg (μ ⊗ₘ κ).withDensity
      funext p
      rw [mul_assoc, ← mul_assoc (m p.1),
        ENNReal.mul_inv_cancel (BrownianBridgeGibbs.tiltMass κ v hv hp 1 hvb p.1).property.1.ne'
          (BrownianBridgeGibbs.tiltMass κ v hv hp 1 hvb p.1).property.2.ne, one_mul]
      exact congrArg (c p.1 * ·) (ENNReal.ofReal_coe_nnreal (p := v p.1 p.2)).symm
    rw [← he, Measure.fst_compProd]


end PathLaws.Polymer.OCY
