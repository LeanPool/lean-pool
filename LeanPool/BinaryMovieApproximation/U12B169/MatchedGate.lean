/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B169.ReflectedMeasure

/-! The original arbitrary common outward-duration selector on actual
held records. Visit indices are computed from the color changes of
the record, not taken as an external matching hypothesis. -/

@[expose] public section
namespace U12B169
open Set MeasureTheory A62U12.Ideal
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (d : X → Bool) {n : ℕ}

/-- Index of the observed constant-color run containing a specified trace slot. -/
def runIndex (z : Trace X n) (j : Fin (n + 1)) : ℕ :=
  ∑ i : Fin n, if i.val<j.val then if d (z i.castSucc).1=d (z i.succ).1 then 0 else 1 else 0

/-- Total of the holding times belonging to the indicated observed-color run. -/
def duration (m : ℕ) (z : Trace X n) : ℝ :=
  ∑ j : Fin (n+1),if runIndex d z j=m then (z j).2 else 0

omit [DecidableEq X] in
omit [Fintype X] [MeasurableSingletonClass X] in
theorem index_reverse (z : Trace X n) (j : Fin (n + 1)) :
    runIndex d (revE n z) j+runIndex d z j.rev=phases d z := by
  unfold runIndex
  have eq : (∑ i : Fin n, if i.val<j.val then
      if d ((revE n z) i.castSucc).1=d ((revE n z) i.succ).1 then 0 else 1 else 0)=
      ∑ i : Fin n, if j.rev.val ≤ i.val then if d (z i.castSucc).1=d (z
        i.succ).1 then 0 else 1 else 0 := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    have cut : i.val<j.val ↔ j.rev.val ≤ i.rev.val := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [Fin.val_rev]
      omega
    simp [cut,rev_apply,Fin.rev_castSucc,Fin.rev_succ,eq_comm]
  rw [eq,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_or_gt j.rev.val i.val with h|h
  · simp only [ite_eq_left h,ite_eq_right (not_lt_of_ge h),add_zero]
  · simp only [ite_eq_left h,ite_eq_right (not_le_of_gt h),zero_add]

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem duration_reverse [Finite X] (z : Trace X n) (m : ℕ) (hm : m ≤ phases d z) :
    duration d m (revE n z)=duration d (phases d z-m) z := by
  let : Fintype X := Fintype.ofFinite X
  unfold duration
  apply Fintype.sum_equiv Fin.revPerm
  intro j
  have eq := index_reverse d z j
  have e : runIndex d (revE n z) j=m ↔ runIndex d z j.rev=phases d z-m := by omega
  simp [e,rev_apply]

omit [DecidableEq X] in
omit [Fintype X] in
theorem index_measurable [Finite X] (j : Fin (n + 1)) : Measurable (fun z : Trace
    X n=>runIndex d z j) := by
  classical
  let := Fintype.ofFinite X
  have v (i : Fin (n+1)) : Measurable (fun z : Trace X n=>d (z i).1) :=
    (measurable_of_countable d).comp (measurable_pi_apply i).fst
  apply Finset.measurable_sum
  intro i _
  by_cases h : i.val<j.val
  · simpa only [ite_eq_left h] using (Measurable.ite (measurableSet_eq_fun (v i.castSucc)
    (v i.succ))
        measurable_const measurable_const : Measurable (fun z : Trace X n=>
          if d (z i.castSucc).1=d (z i.succ).1 then (0:ℕ) else 1))
  · simp only [ite_eq_right h]
    exact measurable_const

omit [DecidableEq X] in
omit [Fintype X] in
theorem duration_measurable [Finite X] (m : ℕ) : Measurable (duration (n:=n) d m) := by
  classical
  let := Fintype.ofFinite X
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite ((index_measurable d j) (measurableSet_singleton m))
    (measurable_pi_apply j).snd measurable_const

/-- Run durations read to the left starting just before the center, in outward order. -/
def outwardLeft (l : ℕ) (z : Trace X n) (j : Fin l) := duration d (l-(j.val+1)) z

/-- Run durations read to the right starting just after the center, in outward order. -/
def outwardRight (l : ℕ) (z : Trace X n) (j : Fin l) := duration d (l+(j.val+1)) z

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem left_reverse [Finite X] (l : ℕ) (z : Trace X n) (ok : phases d z = 2 * l) :
    outwardLeft d l (revE n z) = outwardRight d l z := by
  let : Fintype X := Fintype.ofFinite X
  funext j
  unfold outwardLeft outwardRight
  have bj := j.isLt
  rw [duration_reverse _ _ _ (by omega)]
  congr 1
  omega

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem right_reverse [Finite X] (l : ℕ) (z : Trace X n) (ok : phases d z = 2 * l) :
    outwardRight d l (revE n z) = outwardLeft d l z := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have e := left_reverse d l (revE n z) ((phases_reverse d z).trans ok)
  rw [rev_invol n z] at e
  exact e.symm

variable (k : ℕ)

/-- Accepted traces whose two outward duration vectors satisfy the same flank test. -/
def chosen (G : Set (Fin (2 * k - 1) → ℝ)) : Set (AllTraces X) :=
  {z |
    z.2 ∈ accepted d k ∧
      outwardLeft d (2 * k - 1) z.2 ∈ G ∧ outwardRight d (2 * k - 1) z.2 ∈ G}

/-- Duration of the central run in a tagged trace. -/
def center (z : AllTraces X) := duration d (2*k-1) z.2

omit [DecidableEq X] in
omit [Fintype X] in
theorem center_measurable [Finite X] : Measurable (center d k : AllTraces X→ℝ) := by
  classical
  let := Fintype.ofFinite X
  exact
    sigma_measurable _ (fun _=>duration_measurable ..)

omit [Fintype X] in
omit [DecidableEq X] in
theorem chosen_measurable [Finite X] {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) :
    MeasurableSet (chosen d k G) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  apply Measurable.setOf
  apply sigma_measurable
  intro n
  exact
    (accepted_measurable (n := n) d k).mem.and
      ((Measurable.of_eval (fun i => duration_measurable (n := n) d _)) mG |>.mem.and
        ((Measurable.of_eval (fun i => duration_measurable (n := n) d _)) mG).mem)

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem chosen_reverse [Finite X] (G : Set (Fin (2 * k - 1) → ℝ)) (z : AllTraces X) :
    allRev z ∈ chosen d k G ↔ z ∈ chosen d k G := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rcases z with ⟨n, z⟩
  change
    (revE n z ∈ accepted d k ∧
        outwardLeft d (2 * k - 1) (revE n z) ∈ G ∧
          outwardRight d (2 * k - 1) (revE n z) ∈ G) ↔
      _
  rw [accepted_reverse]
  constructor <;> rintro ⟨h, b, c⟩
  · exact ⟨h, (right_reverse d _ z h) ▸ c, (left_reverse d _ z h) ▸ b⟩
  · exact ⟨h, (left_reverse d _ z h).symm ▸ c, (right_reverse d _ z h).symm ▸ b⟩

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem center_reverse_on [Finite X] {G : Set (Fin (2 * k - 1) → ℝ)} {z : AllTraces X}
    (h : z ∈ chosen d k G) : center d k (allRev z) = center d k z := by
  let : Fintype X := Fintype.ofFinite X
  rcases z with ⟨n, z⟩
  have he : phases d z = 2 * (2 * k - 1) := h.1
  change duration d (2 * k - 1) (revE n z) = _
  rw [duration_reverse _ _ _ (by omega), he]
  rw [show 2 * (2 * k - 1) - (2 * k - 1) = 2 * k - 1 by omega]
  rfl

variable (C : Rival X)

/-- Push the selected forward trace law to its central duration. -/
def selectedDuration (G : Set (Fin (2 * k - 1) → ℝ)) : Measure ℝ :=
  ((law C d k).restrict (chosen d k G)).map (center d k)

/-- Push the selected forward/reverse overlap measure to its central duration. -/
def selectedOverlap (G : Set (Fin (2 * k - 1) → ℝ)) : Measure ℝ :=
  ((overlap C d k).restrict (chosen d k G)).map (center d k)

omit [DecidableEq X] in
/-- For every measurable original common-flank selector, the integrated
microscopic overlap projected to duration is dominated by the forward
held law projected to duration. No rectangle condition is imposed. -/
theorem matched_gate_overlap {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) :
    selectedOverlap d k C G≤selectedDuration d k C G := by
  classical
  apply Measure.le_iff.mpr
  intro D mD
  let E := chosen d k G
  let s := (center d k) ⁻¹' D
  have ae : MeasurableSet E := chosen_measurable d k mG
  have hs : MeasurableSet s := center_measurable d k mD
  unfold selectedOverlap selectedDuration
  rw [Measure.map_apply (center_measurable d k) mD,Measure.map_apply (center_measurable d k) mD,
    Measure.restrict_apply hs,Measure.restrict_apply hs]
  apply overlap_on_symmetric C d k (hs.inter ae)
  intro z
  change (center d k (allRev z)∈D ∧ allRev z∈E)↔center d k z∈D ∧ z∈E
  rw [chosen_reverse d k]
  by_cases h : z∈E
  · rw [center_reverse_on d k h]
  · exact ⟨fun t=>(h t.2).elim,fun t=>(h t.2).elim⟩

end
end U12B169
