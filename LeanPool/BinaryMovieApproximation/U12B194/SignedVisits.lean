/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.DirectedCount
public import LeanPool.BinaryMovieApproximation.U12B191.CompleteVisitReward

/-! Signed physical one-visit price, including integrability, and
its exact accumulation on the stationary, reindexed complete visits. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B164 U12B167 U12B169 U12B172
open U12B176 U12B179 U12B182 U12B184 U12B188 U12B191
open A62U12.Path hiding flux density
open scoped ENNReal
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem count_to_real {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {f : Y → ℕ}
    (mf : Measurable f) {v : ℝ} (v0 : 0 ≤ v)
    (hv : (∫⁻ y, (f y : ℝ≥0∞) ∂μ) = ENNReal.ofReal v) :
    Integrable (fun y=>(f y:ℝ)) μ ∧ (∫ y,(f y:ℝ) ∂μ)=v := by
  have mr : Measurable (fun y=>(f y:ℝ)) :=
    (measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp mf
  have eq : (∫⁻ y,ENNReal.ofReal (f y:ℝ) ∂μ)=ENNReal.ofReal v := by simpa using hv
  constructor
  · refine ⟨mr.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have norm (y : Y) : ‖(f y:ℝ)‖=(f y:ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg _)
    simp only [norm,eq,ENNReal.ofReal_lt_top]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y=>Nat.cast_nonneg
    _) mr.aestronglyMeasurable,
      eq,ENNReal.toReal_ofReal v0]

variable (C : Rival X) (d : X → Bool)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem occ_nonneg (a : Inside d) : 0≤occ C d a := by
  rw [complete_occupation C d a]
  split
  · exact (C.positive _).le
  · exact le_rfl

/-- Sum directed internal edge affinities weighted by their counts in the held trace. -/
def internalObs (z : AllTraces X) : ℝ :=
  ∑ a : Inside d,∑ b : Inside d,(heldCount (a:X) (b:X) z:ℝ)*affinityQ C a b

theorem internal_obs_meas : Measurable (internalObs C d) :=
  Finset.measurable_sum _ fun a _=>Finset.measurable_sum _ fun b _=>
    ((measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp (held_count_meas (a:X) (b:X))).mul_const _

theorem one_visit_signed_price :
    Integrable (internalObs C d) (U12B169.law C d 0) ∧
    (∫ z,internalObs C d z ∂U12B169.law C d 0)=internalHazardCharge C d := by
  let Cnt (a b : Inside d) := count_to_real (U12B169.law C d 0)
    (held_count_meas (a:X) (b:X))
    (mul_nonneg (occ_nonneg C d a) (C.nonneg a b)) (held_directed_count (C:=C) (d:=d) a b)
  have integ (a b : Inside d) :=
    ((Cnt a b).1).mul_const (affinityQ C a b)
  constructor
  · exact integrable_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>integ a b))
  · unfold internalObs internalHazardCharge
    rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>integ a b))]
    simp_rw [integral_finsetSum _ (fun b _=>integ _ b),integral_mul_const,fun a b=>(Cnt a b).2]

theorem one_visit_directed_count_real (a b : Inside d) :
    (∫ z,(heldCount (a:X) (b:X) z:ℝ) ∂U12B169.law C d 0)=occ C d a*C.rate a b :=
  (count_to_real (U12B169.law C d 0) (held_count_meas (a:X) (b:X))
    (mul_nonneg (occ_nonneg C d a) (C.nonneg a b)) (held_directed_count (C:=C) (d:=d) a b)).2

variable (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

/-- Read a single completed visit and sum its internal edge affinities. -/
def signedVisit (C : Rival X) (seed : X) (d : X → Bool) (f : RegularPath X) :=
  internalObs C d (taggedRead seed d 0 (wholeMovie f))

include law in
theorem reindexed_visit_price (d : X → Bool) (seed : X)
    (μ : Measure (RegularPath X)) {T : RegularPath X → RegularPath X} (mT : Measurable T)
    (push : μ.map T = sampledAnchor C P law seed d) :
    Integrable (fun f=>signedVisit C seed d (T f)) μ ∧
      (∫ f,signedVisit C seed d (T f) ∂μ)=internalHazardCharge C d := by
  let q := (taggedRead seed d 0 ∘ wholeMovie) ∘ T
  have mQ := (taggedRead_meas seed d 0).comp wholeMovie_meas
  have m : Measurable q := mQ.comp mT
  have e : μ.map q=U12B169.law C d 0 := by
    change μ.map ((taggedRead seed d 0 ∘ wholeMovie) ∘ T)=_
    rw [←Measure.map_map mQ mT,push,actual_complete_visit_law C P law seed d]
  have i := (one_visit_signed_price C d).1
  have r := (one_visit_signed_price C d).2
  change Integrable (internalObs C d ∘ q) _ ∧ (∫ f,internalObs C d (q f) ∂_)=_
  rw [←integrable_map_measure (internal_obs_meas C d).aestronglyMeasurable m.aemeasurable,
    ←integral_map m.aemeasurable (internal_obs_meas C d).aestronglyMeasurable,e]
  exact ⟨i,r⟩

/-- Sum the signed internal rewards of the alternating visits in a block. -/
def signedPhases (C : Rival X) (seed : X) (d : X → Bool) (j : ℕ) (f : RegularPath X) :=
  (∑ i∈Finset.range (j+1),signedVisit C seed d (phaseAction (walk d true i) f))+
    (∑ i∈Finset.range j,signedVisit C seed (opp d) (phaseAction (toCentral d i) f))

include law in
/-- Exact signed silent-jump price of all physically sampled visits,
including the actual CP44 waits and state labels in each directed count.
This is a physical phase sum; its equality with a single global
chronological additive observable is a separate reindexing step. -/
theorem physical_phases_signed_price (seed : X) (d : X → Bool) (j : ℕ) :
    Integrable (signedPhases C seed d j) (sampledAnchor C P law seed d) ∧
      (∫ f,signedPhases C seed d j f ∂sampledAnchor C P law seed d)=
        (j+1:ℕ)*internalHazardCharge C d+(j:ℕ)*internalHazardCharge C (opp d) := by
  have A (i : ℕ) := reindexed_visit_price C P law d seed (sampledAnchor C P law seed d)
    (phaseAction_meas (walk_meas d true i)) (sampledAnchor_even C P law seed d i)
  have B (i : ℕ) := reindexed_visit_price C P law (opp d) seed (sampledAnchor C P law seed d)
    (phaseAction_meas (toCentral_meas d i)) (sampledAnchor_odd C P law seed d i)
  have ha := integrable_finsetSum (Finset.range (j+1)) (fun i _=>(A i).1)
  have hb := integrable_finsetSum (Finset.range j) (fun i _=>(B i).1)
  constructor
  · exact ha.add hb
  · unfold signedPhases
    rw [integral_add ha hb,integral_finsetSum _ (fun i _=>(A i).1),
      integral_finsetSum _ (fun i _=>(B i).1)]
    simp_rw [fun i=>(A i).2,fun i=>(B i).2,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end
end U12B194
