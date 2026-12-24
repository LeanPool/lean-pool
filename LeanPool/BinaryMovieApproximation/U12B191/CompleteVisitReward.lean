/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B191.PhaseMeasure

/-! Actual single completed visit, and the exact additive-reward
transport for every physical phase of the original held block. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 U12B188
  MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The zero-phase CP38 gate is exactly the one physically
completed visit, not a convention about the original k parameter. -/
theorem one_visit_finishes (d : X → Bool) (f : RegularPath X)
    (rec' : Bilateral d f) (p0 : ingress d f 0) (h : fullReady (wholeMovie f)) :
    hasBlock d 0 (wholeMovie f) := by
  let m := wholeMovie f
  have H : ∃ j,1≤switches d m j := physical_flip_reaches d f rec' p0 h 1
  let j := Nat.find H
  have jh : 1≤switches d m j := Nat.find_spec H
  have j0 : j≠0 := by intro eq; rw [eq] at jh; simp [switches] at jh
  obtain ⟨n,eq⟩:=Nat.exists_eq_succ_of_ne_zero j0
  have low : switches d m n<1 := by
    by_contra! no
    have s : j≤n := Nat.find_min' H no
    rw [eq] at s
    omega
  have hi : 1≤switches d m (n+1) := by rw [eq] at jh;exact jh
  have q := switches_succ d m n
  have le := flip_le d m n
  have s : switches d m n=0 := by omega
  have z : switches d m (n+1)=1 := by omega
  have a : d (U12B188.atState 0 m)=true := ingress_right d p0
  have pos := switch_parity d m a n
  have neg := switch_parity d m a (n+1)
  rw [s] at pos
  rw [z] at neg
  have left : d (U12B188.atState n m)=true := by
    cases v : d (U12B188.atState n m) <;> simp [v] at pos ⊢
  have right : d (U12B188.atState (n+1) m)=false := by
    cases v : d (U12B188.atState (n+1) m) <;> simp [v] at neg ⊢
  exact ⟨n,(stop_iff_rank d 0 n m).mpr ⟨by simpa using s,left,right⟩⟩

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_single_ae (seed : X) (d : X → Bool) :
    ∀ᵐ m ∂outerRayLaw C P d,m∈finished d 0 := by
  rw [ae_iff]
  change outerRayLaw C P d (finished d 0)ᶜ=0
  rw [←outerRay_native C P law d (finished_meas d 0).compl]
  have Z : ∀ᵐ f ∂P,nativeCount d 0 (outerFutureMark (finished d 0)ᶜ) f=0 := by
    apply (outer_ready_recurrent C P law seed d).mono
    intro f h
    have no : retainedIngress d 0 (outerFutureMark (finished d 0)ᶜ) f=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨w,it,bad⟩
      obtain ⟨ready,a,_,p0⟩:=h t w it
      exact bad (one_visit_finishes d (timeShift t f) a p0 ready)
    simp [nativeCount,no]
  rw [lintegral_congr_ae Z]
  simp

include law in
theorem native_single_fiber_all (seed : X) (d : X → Bool) {S : Set (AllTraces X)}
    (mS : MeasurableSet S) :
    outerRayLaw C P d (taggedRead seed d 0 ⁻¹' S)=U12B169.law C d 0 S := by
  have mapM := taggedRead_meas seed d 0
  have R := Measure.restrict_eq_self_of_ae_mem (native_single_ae C P law seed d)
  calc
    _=((outerRayLaw C P d).restrict (finished d 0)) (taggedRead seed d 0 ⁻¹' S) :=
      congrArg (fun M : Measure (PositiveRay X)=>M (taggedRead seed d 0 ⁻¹' S)) R.symm
    _=∑' n,outerRayLaw C P d (observedStop d 0 n ((Sigma.mk n : Trace X n→AllTraces X) ⁻¹' S)) := by
      rw [Measure.restrict_apply (mS.preimage mapM),tagged_preimage,
        measure_iUnion (observed_fibers_disjoint d 0 S)
          (fun n=>observedStop_meas d 0 n ((measurable_fiber n) mS))]
    _=_ := by
      rw [tagged_law_decomp (U12B169.law C d 0) mS]
      exact tsum_congr (fun n=>outerRay_CP38_fiber C P law seed d 0 n ((measurable_fiber n) mS))

include law in
theorem actual_complete_visit_law (seed : X) (d : X → Bool) :
    (sampledAnchor C P law seed d).map (taggedRead seed d 0 ∘ wholeMovie)=U12B169.law C d 0 := by
  ext S mS
  rw [Measure.map_apply ((taggedRead_meas seed d 0).comp wholeMovie_meas) mS,
    sampledAnchor_apply C P law seed d (mS.preimage
      ((taggedRead_meas seed d 0).comp wholeMovie_meas))]
  have m := mS.preimage (taggedRead_meas seed d 0)
  change (∫⁻ f,nativeCount d 0 (outerFutureMark (taggedRead seed d 0 ⁻¹' S)) f ∂P)=_
  rw [outerRay_native C P law d m,native_single_fiber_all C P law seed d mS]

/-- Evaluate a trace payoff on the first completed block read from the whole path. -/
def completeReward (seed : X) (d : X → Bool) (F : AllTraces X → ℝ≥0∞) (f : RegularPath X) :=
  F (taggedRead seed d 0 (wholeMovie f))

theorem completeReward_meas (seed : X) (d : X → Bool) {F : AllTraces X → ℝ≥0∞} (mF : Measurable F) :
    Measurable (completeReward seed d F) := mF.comp ((taggedRead_meas seed d 0).comp
      wholeMovie_meas)

include law in
theorem actual_complete_visit_reward (seed : X) (d : X → Bool)
    {F : AllTraces X → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ f,completeReward seed d F f ∂sampledAnchor C P law seed d)=
      ∫⁻ z,F z ∂U12B169.law C d 0 := by
  rw [←actual_complete_visit_law C P law seed d,
    lintegral_map mF ((taggedRead_meas seed d 0).comp wholeMovie_meas)]
  rfl

include law in
/-- Exact integrated additive complete-visit reward reduction for
the physical phases; no independence of their records is used. -/
theorem actual_block_complete_rewards (seed : X) (d : X → Bool) (j : ℕ)
    {F G : AllTraces X → ℝ≥0∞} (mF : Measurable F) (mG : Measurable G) :
    (∫⁻ f,phasePay d j (completeReward seed d F) (completeReward seed (opp d) G) f
      ∂sampledAnchor C P law seed d)=
      (j+1:ℕ) • (∫⁻ z,F z ∂U12B169.law C d 0)+
        j • (∫⁻ z,G z ∂U12B169.law C (opp d) 0) := by
  rw [integrated_phase_pay C P law seed d j (completeReward_meas seed d mF) (completeReward_meas
    seed (opp d) mG),
    actual_complete_visit_reward C P law seed d mF,actual_complete_visit_reward C P law seed (opp
      d) mG]

end
end U12B191
