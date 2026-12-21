/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.ScorePartition

/-! Integrate the literal chronological edge score on the original
physical held-block common reference. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B164 U12B167 U12B169
open U12B172 U12B176 U12B179 U12B182 U12B184 U12B188 U12B191
open A62U12.Path hiding flux density
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Evaluate the edge score on the trace carried by a length tag. -/
def allEdgeScore (C : Rival X) (z : AllTraces X) := edgeScore C z.2

omit [DecidableEq X] in
theorem all_edge_meas (C : Rival X) : Measurable (allEdgeScore C) := by
  apply sigma_measurable
  intro n
  have m (i : Fin (n+1)) : Measurable (fun z : Trace X n=>(z i).1) :=
    (measurable_pi_apply i).fst
  exact Finset.measurable_sum Finset.univ fun (i : Fin n) _=>
    (measurable_of_countable (Function.uncurry (affinityQ C))).comp
      ((m i.castSucc).prodMk (m i.succ))

theorem signed_phases_meas (C : Rival X) (d : X → Bool) (seed : X) (j : ℕ) :
    Measurable (signedPhases C seed d j) := by
  have m (c : X→Bool) : Measurable (signedVisit C seed c) :=
    (internal_obs_meas C c).comp ((taggedRead_meas seed c 0).comp wholeMovie_meas)
  exact (Finset.measurable_sum _ (fun i _=>(m d).comp (phaseAction_meas (walk_meas d true i)))).add
    (Finset.measurable_sum _ (fun i _=>(m (opp d)).comp (phaseAction_meas (toCentral_meas d i))))

omit [DecidableEq X] in
theorem zero_cross_meas (C : Rival X) (d : X → Bool) : Measurable (zeroCross C d) := by
  classical
  exact Finset.measurable_sum _ fun x _=>Finset.measurable_sum _ fun e _=>
    measurable_const.indicator (edgeAtZero_meas _ _)

omit [DecidableEq X] in
theorem cross_phases_meas (C : Rival X) (d : X → Bool) (j : ℕ) : Measurable
    (crossPhases C d j) := by
  classical
  exact
    Finset.measurable_sum _ fun i _=>((zero_cross_meas C (opp d)).comp
        (phaseAction_meas (toCentral_meas d i))).add
        ((zero_cross_meas C d).comp (phaseAction_meas (walk_meas d true (i+1))))

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem anchor_measure_finite (seed : X) (d : X → Bool) :
    IsFiniteMeasure (sampledAnchor C P law seed d) := by
  have h := congrArg (fun M : Measure (AllTraces X)=>M univ)
    (sampledAnchor_read_held C P law seed d 1 (by decide))
  rw [Measure.map_apply ((taggedRead_meas seed d 1).comp wholeMovie_meas) MeasurableSet.univ,
    preimage_univ,original_held_total_mass C P law seed d 1 (by decide)] at h
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top⟩

include law in
theorem anchor_ae_from_ingress (seed : X) (d : X → Bool) {S : Set (RegularPath X)}
    (mS : MeasurableSet S) (imp : ∀ᵐ f ∂P, ∀ t ∈ unitCell 0, ingress d f t → timeShift t f ∈ S) :
    ∀ᵐ f ∂sampledAnchor C P law seed d,f∈S := by
  rw [ae_iff]
  change sampledAnchor C P law seed d Sᶜ=0
  rw [sampledAnchor_apply C P law seed d mS.compl]
  have eq : ∀ᵐ f ∂P,nativeCount d 0 (anchored Sᶜ) f=0 := by
    filter_upwards [imp] with f h
    have no : retainedIngress d 0 (anchored Sᶜ) f=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ti,ig,bad⟩
      exact bad (h t ti ig)
    simp [nativeCount,no]
  rw [lintegral_congr_ae eq,lintegral_zero]

include law in
theorem actual_score_ae (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) :
    (fun f=>allEdgeScore C (taggedRead seed d k (wholeMovie f))) =ᵐ[sampledAnchor C P law seed d]
      fun f=>signedPhases C seed d (2*k-1) f+crossPhases C d (2*k-1) f := by
  apply anchor_ae_from_ingress C P law seed d (S := {f | allEdgeScore C (taggedRead seed d k
    (wholeMovie f)) = signedPhases C seed d (2*k-1) f + crossPhases C d (2*k-1) f})
  · exact measurableSet_eq_fun ((all_edge_meas C).comp
    ((taggedRead_meas seed d k).comp wholeMovie_meas))
      ((signed_phases_meas C d seed _).add (cross_phases_meas C d _))
  · filter_upwards [outer_ready_recurrent C P law seed d] with f F t ti ht
    obtain ⟨hr,bd,be,ing⟩ := F t ti ht
    let g := timeShift t f
    obtain ⟨n,p⟩:=physical_stopping_exists d g bd ing hr k hk
    change allEdgeScore C (taggedRead seed d k (wholeMovie g))=_
    rw [tagged_at seed d k n (wholeMovie g) p]
    exact complete_score_partition C seed d g hr bd be ing p

include law in
theorem marked_cross_integral (seed : X) (d c : X → Bool) (r : Points X → ℝ) (mr : Measurable r)
    (central : ℕ) :
    Integrable (fun f=>zeroCross C c (phaseAction r f)) (sampledAnchor C P law seed d) ∧
      (∫ f,zeroCross C c (phaseAction r f) ∂sampledAnchor C P law seed d)=
        ∑ x : Inside (opp c),∑ e : Inside c,
          (sampledMark P d central (rerootEvent r (edgeAtZero x e))).toReal*affinityQ C x e := by
  let μ := sampledAnchor C P law seed d
  let _ : IsFiniteMeasure μ := anchor_measure_finite C P law seed d
  let S (x e : X) := (phaseAction r) ⁻¹' edgeAtZero x e
  have m (x e : X) : MeasurableSet (S x e) := (edgeAtZero_meas x e).preimage (phaseAction_meas mr)
  have mark (x e : X) : μ (S x e)=sampledMark P d central (rerootEvent r (edgeAtZero x e)) := by
    rw [sampledAnchor_apply C P law seed d (m x
      e),sampledMark,←native_outer_central_transport C P law seed d central
      (rerootEvent_meas mr (edgeAtZero_meas x e))]
    rfl
  have int (x e : X) : Integrable ((S x e).indicator (fun _=>affinityQ C x e)) μ :=
    (integrable_const _).indicator (m x e)
  have eq (f : RegularPath X) :
      zeroCross C c (phaseAction r f)=∑ x : Inside (opp c),∑ e : Inside c,
        (S x e).indicator (fun _=>affinityQ C x e) f := rfl
  simp_rw [eq]
  constructor
  · exact integrable_finsetSum _ (fun x _=>integrable_finsetSum _ (fun e _=>int x e))
  · have h (x : Inside (opp c)) :
        Integrable (fun f=>∑ e : Inside c,(S (x:X) (e:X)).indicator (fun _=>affinityQ C x e) f) μ :=
      integrable_finsetSum _ (fun e _=>int x e)
    rw [integral_finsetSum _ (fun x _=>h x)]
    apply Finset.sum_congr rfl
    intro x _
    rw [integral_finsetSum (Finset.univ : Finset (Inside c)) (fun e _=>int (x:X) (e:X))]
    simp_rw [integral_indicator (m _ _),integral_const,
      measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mark]

include law in
theorem physical_cross_price (seed : X) (d : X → Bool) (j : ℕ) :
    Integrable (crossPhases C d j) (sampledAnchor C P law seed d) ∧
      (∫ f,crossPhases C d j f ∂sampledAnchor C P law seed d)=
        (j:ℝ)*crossingEntropy C d := by
  have A (i : ℕ) := marked_cross_integral C P law seed d (opp d) (toCentral d i)
    (toCentral_meas d i) 0
  have B (i : ℕ) := marked_cross_integral C P law seed d d (U12B182.walk d true (i+1))
    (walk_meas d true (i+1)) 0
  have eq (i : ℕ) :
      (∫ f,zeroCross C (opp d) (phaseAction (toCentral d i) f)+
        zeroCross C d (phaseAction (U12B182.walk d true (i+1)) f) ∂sampledAnchor C P law seed d)=
        crossingEntropy C d := by
    rw [integral_add (A i).1 (B i).1,(A i).2,(B i).2]
    convert actual_cross_pair C P law seed d 0 i using 1
    simp only [interveningPair, add_left_inj]
    let ev : Inside (opp (opp d)) ≃ Inside d := Equiv.subtypeEquivRight (fun _=>by rw [double_opp])
    exact Fintype.sum_equiv ev _ _ (fun _=>rfl)
  have I (i : ℕ) : Integrable (fun f=>zeroCross C (opp d) (phaseAction (toCentral d i) f)+
      zeroCross C d (phaseAction (U12B182.walk d true (i+1)) f)) (sampledAnchor C P law seed d) :=
    (A i).1.add (B i).1
  constructor
  · exact integrable_finsetSum _ (fun i _=>I i)
  · unfold crossPhases
    rw [integral_finsetSum _ (fun i _=>I i)]
    simp_rw [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

include law in
theorem held_edge_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) :
    let j := 2*k-1
    Integrable (allEdgeScore C) (U12B169.law C d k) ∧
      (∫ z,allEdgeScore C z ∂U12B169.law C d k)=
        ((j+1:ℕ):ℝ)*internalHazardCharge C d+(j:ℝ)*internalHazardCharge C (opp d)+
          (j:ℝ)*crossingEntropy C d := by
  intro j
  let q := taggedRead seed d k ∘ wholeMovie
  have mq := (taggedRead_meas seed d k).comp wholeMovie_meas
  have eq : (sampledAnchor C P law seed d).map q=U12B169.law C d k :=
    sampledAnchor_read_held C P law seed d k hk
  have E : (allEdgeScore C ∘ q) =ᵐ[sampledAnchor C P law seed d]
      fun f=>signedPhases C seed d j f+crossPhases C d j f :=
    actual_score_ae C P law seed d k hk
  rw [←eq,integrable_map_measure (all_edge_meas C).aestronglyMeasurable mq.aemeasurable,
    integral_map mq.aemeasurable (all_edge_meas C).aestronglyMeasurable]
  have I := physical_phases_signed_price C P law seed d j
  have J := physical_cross_price C P law seed d j
  exact ⟨(I.1.add J.1).congr E.symm,by
    change (∫ f,(allEdgeScore C ∘ q) f ∂_)=_
    rw [integral_congr_ae E,integral_add I.1 J.1,I.2,J.2]
    ⟩

end
end U12B194
