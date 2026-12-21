/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B191.BoundaryIntegral

/-! Expected native ingress counting measure on full actual anchor
paths, and its exact integrated complete-phase reward transport. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 U12B188
  MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Count paths rerooted at each retained ingress of the given trajectory. -/
def anchorPathCount (d : X → Bool) (f : RegularPath X) : Measure (RegularPath X) :=
  (Measure.count.restrict (retainedIngress d 0 univ f)).map (fun t=>timeShift t f)

omit [DecidableEq X] [Fintype X] in
theorem anchorPathCount_apply [Finite X] (d : X → Bool) (f : RegularPath X)
    {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    anchorPathCount d f B=nativeCount d 0 (anchored B) f := by
  classical
  let := Fintype.ofFinite X
  have m : Measurable (fun t=>timeShift t f) :=
    shift_flow_meas.comp (measurable_id.prodMk measurable_const)
  rw [anchorPathCount,Measure.map_apply m mB,Measure.restrict_apply
    (mB.preimage m),nativeCount_as_measure]
  congr 1
  ext t
  exact ⟨fun ⟨b,w,a,_⟩=>⟨w,a,b⟩,fun ⟨w,a,b⟩=>⟨b,w,a,mem_univ _⟩⟩

/-- Reroot a path at the time selected by the phase clock evaluated at its origin. -/
def phaseAction (F : Points X → ℝ) (f : RegularPath X) := timeShift (F (0,f)) f

omit [DecidableEq X] in
omit [Fintype X] in
theorem phaseAction_meas [Finite X] {F : Points X → ℝ} (mF : Measurable F) : Measurable
    (phaseAction F) := by
  classical
  let := Fintype.ofFinite X
  exact
    shift_flow_meas.comp ((mF.comp measurable_prodMk_left).prodMk measurable_id)

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
/-- Average the pathwise counts of ingress-rerooted trajectories under the path law. -/
def sampledAnchor (seed : X) (d : X → Bool) : Measure (RegularPath X) :=
  Measure.ofMeasurable (fun B _=>∫⁻ f,anchorPathCount d f B ∂P) (by simp)
    (fun A mA dis=>by
      simp_rw [measure_iUnion dis mA,anchorPathCount_apply d _ (mA _)]
      exact lintegral_tsum (fun n=>native_count_ae C P law seed d 0 (anchored_meas (mA n))))

include law in
theorem sampledAnchor_apply (seed : X) (d : X → Bool)
    {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    sampledAnchor C P law seed d B=∫⁻ f,nativeCount d 0 (anchored B) f ∂P := by
  rw [sampledAnchor,Measure.ofMeasurable_apply _ mB]
  simp_rw [anchorPathCount_apply d _ mB]

include law in
theorem sampledAnchor_even (seed : X) (d : X → Bool) (i : ℕ) :
    (sampledAnchor C P law seed d).map (phaseAction
      (walk d true i))=sampledAnchor C P law seed d := by
  ext B mB
  rw [Measure.map_apply (phaseAction_meas (walk_meas d true i)) mB,
    sampledAnchor_apply C P law seed d (mB.preimage (phaseAction_meas (walk_meas d true i))),
    sampledAnchor_apply C P law seed d mB]
  exact native_even_phase C P law seed d i mB

include law in
theorem sampledAnchor_odd (seed : X) (d : X → Bool) (i : ℕ) :
    (sampledAnchor C P law seed d).map (phaseAction
      (toCentral d i))=sampledAnchor C P law seed (opp d) := by
  ext B mB
  rw [Measure.map_apply (phaseAction_meas (toCentral_meas d i)) mB,
    sampledAnchor_apply C P law seed d (mB.preimage (phaseAction_meas (toCentral_meas d i))),
    sampledAnchor_apply C P law seed (opp d) mB]
  exact native_odd_phase C P law seed d i mB

include law in
theorem sampledAnchor_read_held (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) :
    (sampledAnchor C P law seed d).map (taggedRead seed d k ∘ wholeMovie)=U12B169.law C d k := by
  ext B mB
  have m := (taggedRead_meas seed d k).comp wholeMovie_meas
  rw [Measure.map_apply m mB,sampledAnchor_apply C P law seed d (mB.preimage m)]
  exact (held_test_as_outer_count C P law seed d k hk mB).symm

/-- Sum the two phase payoffs over alternating rerootings, with one additional visit to the
first side. -/
def phasePay (d : X → Bool) (n : ℕ) (A B : RegularPath X → ℝ≥0∞) (f : RegularPath X) :=
  (∑ i∈Finset.range (n+1),A (phaseAction (walk d true i) f))+
  (∑ i∈Finset.range n,B (phaseAction (toCentral d i) f))

include law in
/-- Integrated native transport of any nonnegative measurable
one-visit reward, with the original multiplicities of both colors.
Identification of a reward's single-visit expectation is separate. -/
theorem integrated_phase_pay (seed : X) (d : X → Bool) (n : ℕ)
    {A B : RegularPath X → ℝ≥0∞} (mA : Measurable A) (mB : Measurable B) :
    (∫⁻ f,phasePay d n A B f ∂sampledAnchor C P law seed d)=
      (n+1:ℕ) • (∫⁻ f,A f ∂sampledAnchor C P law seed d)+
        n • (∫⁻ f,B f ∂sampledAnchor C P law seed (opp d)) := by
  unfold phasePay
  have a (i : ℕ) : Measurable (fun f=>A (phaseAction (walk d true i) f)) :=
    mA.comp (phaseAction_meas (walk_meas d true i))
  have b (i : ℕ) : Measurable (fun f=>B (phaseAction (toCentral d i) f)) :=
    mB.comp (phaseAction_meas (toCentral_meas d i))
  rw [lintegral_add_left (Finset.measurable_sum _ (fun i _=>a i)),
    lintegral_finsetSum _ (fun i _=>a i),lintegral_finsetSum _ (fun i _=>b i)]
  have ar (i : ℕ) :
      (∫⁻ f,A (phaseAction (walk d true i) f) ∂sampledAnchor C P law seed d)=
        ∫⁻ f,A f ∂sampledAnchor C P law seed d := by
    rw [←lintegral_map mA (phaseAction_meas
      (walk_meas d true i)),sampledAnchor_even C P law seed d i]
  have br (i : ℕ) :
      (∫⁻ f,B (phaseAction (toCentral d i) f) ∂sampledAnchor C P law seed d)=
        ∫⁻ f,B f ∂sampledAnchor C P law seed (opp d) := by
    rw [←lintegral_map mB (phaseAction_meas
      (toCentral_meas d i)),sampledAnchor_odd C P law seed d i]
  simp_rw [ar,br,Finset.sum_const,Finset.card_range]

end
end U12B191
