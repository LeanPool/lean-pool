/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.LiteralPrefix
public import LeanPool.BinaryMovieApproximation.U12B169.HeldWeight

/-! The actual chronological held stratum ending at the original
colour-crossing count, with every complete microscopic wait retained.
The payoff integrates exact native gap kernels, not a proxy. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The last held state is inside the gate but the residual ray begins outside it. -/
def finalExit (d : X → Bool) {n : ℕ} (z : MarkedPrefix X (n + 1)) : Prop :=
  d (z.1 (Fin.last n)).1=true ∧ d (stateZero z.2)=false

omit [Fintype X] in
omit [DecidableEq X] in
theorem finalExit_meas [Finite X] (d : X → Bool) (n : ℕ) :
    MeasurableSet {z : MarkedPrefix X (n+1) | finalExit d z} := by
  let : Fintype X := Fintype.ofFinite X
  have a : Measurable (fun z : MarkedPrefix X (n+1)=>d (z.1 (Fin.last n)).1) :=
    (measurable_of_countable d).comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).fst)
  have b : Measurable (fun z : MarkedPrefix X (n+1)=>d (stateZero z.2)) :=
    (measurable_of_countable d).comp (stateZero_meas.comp measurable_snd)
  exact (measurableSet_eq_fun a measurable_const).inter (measurableSet_eq_fun b measurable_const)

/-- Marked prefixes accepted by the phase filter that also carry an actual final exit. -/
def completedGate (d : X → Bool) (k n : ℕ) : Set (MarkedPrefix X (n+1)) :=
  (Prod.fst ⁻¹' U12B169.accepted d k)∩{z | finalExit d z}

omit [DecidableEq X] in
omit [Fintype X] in
theorem completedGate_meas (d : X → Bool) (k n : ℕ) [Finite X] : MeasurableSet
    (completedGate d k n) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((U12B169.accepted_measurable d k).preimage measurable_fst).inter (finalExit_meas d n)

/-- Number of changes of the gate label along adjacent held states before index `j`. -/
def changesBefore (d : X → Bool) {n : ℕ} (z : HeldPrefix X (n + 1)) (j : ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i=>i.val<j),
    if d (z i.castSucc).1=d (z i.succ).1 then 0 else 1

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem changesBefore_le (d : X → Bool) {n : ℕ} (z : HeldPrefix X (n + 1)) (j : ℕ) :
    changesBefore d z j≤U12B169.phases d z := by
  unfold changesBefore U12B169.phases
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

/-- Phase-change count including the boundary from the last held state to the residual ray. -/
def changesWithExit (d : X → Bool) {n : ℕ} (z : MarkedPrefix X (n + 1)) : ℕ :=
  U12B169.phases d z.1 + if d (z.1 (Fin.last n)).1=d (stateZero z.2) then 0 else 1

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The held gate reaches the original number only at the true
terminal exit, never at an interior microscopic jump. -/
theorem complete_rank (d : X → Bool) {k n : ℕ} (hk : 0 < k) {z : MarkedPrefix X (n + 1)}
    (h : z ∈ completedGate d k n) :
    (∀ j,changesBefore d z.1 j<4*k-1) ∧ changesWithExit d z=4*k-1 := by
  have g : U12B169.phases d z.1=2*(2*k-1) := h.1
  have e : finalExit d z := h.2
  refine ⟨fun j=>(changesBefore_le d z.1 j).trans_lt ?_,?_⟩
  · rw [g];omega
  · unfold changesWithExit
    rw [e.1,e.2,ite_eq_right (by decide : ¬(true=false)),g]
    omega

/-- Restrict the completed-exit event to prefixes in the supplied held-record set. -/
def heldTest (d : X → Bool) (k n : ℕ) (A : Set (HeldPrefix X (n + 1))) : Set (MarkedPrefix X
    (n+1)) :=
  completedGate d k n∩Prod.fst ⁻¹' A

omit [DecidableEq X] [Fintype X] in
theorem heldTest_meas [Finite X] (d : X → Bool) (k n : ℕ) {A : Set (HeldPrefix X (n + 1))} (mA :
    MeasurableSet A) :
    MeasurableSet (heldTest d k n A) := by
  classical
  let := Fintype.ofFinite X
  exact
    (completedGate_meas d k n).inter (mA.preimage measurable_fst)

/-- Rays whose first `n + 1` held states meet the test and exhibit the required final exit. -/
def observedStop (d : X → Bool) (k n : ℕ) (A : Set (HeldPrefix X (n + 1))) : Set (PositiveRay X) :=
  readPrefix (n+1) ⁻¹' heldTest d k n A

theorem observedStop_meas (d : X → Bool) (k n : ℕ) {A : Set (HeldPrefix X (n + 1))} (mA :
    MeasurableSet A) :
    MeasurableSet (observedStop d k n A) :=
  (heldTest_meas d k n mA).preimage (prefix_meas (n+1))

/-- Unit payoff on marked prefixes satisfying the held-record test and completed exit. -/
def stopPay (d : X → Bool) (k n : ℕ) (A : Set (HeldPrefix X (n + 1))) : MarkedPrefix X (n+1)→ℝ≥0∞ :=
  (heldTest d k n A).indicator (fun _=>1)

omit [DecidableEq X] [Fintype X] in
theorem stopPay_meas [Finite X] (d : X → Bool) (k n : ℕ) {A : Set (HeldPrefix X (n + 1))} (mA :
    MeasurableSet A) :
    Measurable (stopPay d k n A) := by
  classical
  let := Fintype.ofFinite X
  exact
    measurable_const.indicator (heldTest_meas d k n mA)

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem actual_stopped_stratum (d : X → Bool) (k n : ℕ) (x : X) {A : Set (HeldPrefix X (n + 1))}
    (mA : MeasurableSet A) :
    pinnedFuture C P x (observedStop d k n A)=
      iteratedPay C P (n+1) x (stopPay d k n A) := by
  rw [←native_prefix_law C P law _ x (stopPay_meas d k n mA)]
  have eq : (fun z=>stopPay d k n A (readPrefix (n+1) z))=
      (observedStop d k n A).indicator (fun _=>1) := by
    funext z
    by_cases hz : z∈observedStop d k n A
    · rw [Set.indicator_of_mem hz,stopPay,Set.indicator_of_mem (show readPrefix
      (n+1) z∈heldTest d k n A from hz)]
    · rw [Set.indicator_of_notMem hz,stopPay,Set.indicator_of_notMem (show readPrefix
      (n+1) z∉heldTest d k n A from hz)]
  rw [eq,lintegral_indicator (observedStop_meas d k n mA),setLIntegral_one]

include law in
theorem actual_stopped_literal (d : X → Bool) {k n : ℕ} (hk : 0 < k) (x : X)
    {A : Set (HeldPrefix X (n + 1))} :
    ∀ᵐ f ∂pinned C P 0 x,∀ (_ : wholeMovie f∈observedStop d k n A),
      let z := readPrefix (n+1) (wholeMovie f)
      literal (n+1) f z ∧ (∀ j,changesBefore d z.1 j<4*k-1) ∧
        changesWithExit d z=4*k-1 ∧ z.1∈A := by
  filter_upwards [literal_prefix_pinned_ae C P law (n+1) x] with f actual h
  exact ⟨actual,(complete_rank d hk h.1).1,(complete_rank d hk h.1).2,h.2⟩

include law in
/-- The original physical central-count sample, with its literal
outer anchor and exact stopped microscopic length, has the proved
chronological marked kernel mass for each measurable held record. -/
theorem original_held_stratum (seed : X) (d : X → Bool) (k n : ℕ)
    {A : Set (HeldPrefix X (n + 1))} (mA : MeasurableSet A) :
    (∫⁻ f,nativeCount (opp d) 0
      (pullMark (toOuter d (k-1)) (outerFutureMark (observedStop d k n A))) f ∂P)=
      ∑ e : Inside d,ENNReal.ofReal (entering C d e)*
        iteratedPay C P (n+1) e (stopPay d k n A) := by
  rw [native_central_outer_future C P law seed d _ (observedStop_meas d k n mA)]
  simp_rw [actual_stopped_stratum C P law d k n _ mA]

end
end U12B184
