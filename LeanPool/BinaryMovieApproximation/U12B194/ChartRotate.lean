/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.HeldChart

/-! Reindex only the *reference* coordinates: the head label is
moved to the last slot while each physical time keeps its index.
The translated weight therefore continues to use the departure
state for the wait and the next state for the edge. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory U12B169 U12B172
open scoped ENNReal
noncomputable section


variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

/-- Measurably split a state vector into its first state and the remaining states. -/
def headStates (n : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>X) 0

/-- Measurably split a state vector into its last state and the remaining states. -/
def lastStates (n : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>X) (Fin.last n)

/-- Rotate the first state to the last position by splitting and reassembling the state vector. -/
def turnStates (n : ℕ) : (Fin (n+1)→X) ≃ᵐ (Fin (n+1)→X) :=
  (headStates n).trans (lastStates n).symm

omit [Fintype X] in
theorem turn_states_preserving [Finite X] (n : ℕ) :
    MeasurePreserving (turnStates (X:=X) n)
      (Measure.pi fun _=>Measure.count) (Measure.pi fun _=>Measure.count) := by
  classical
  let := Fintype.ofFinite X
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>Measure.count) 0).trans
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>Measure.count) (Fin.last n)).symm

/-- Rotate the trace's state labels while leaving the holding times in their original positions. -/
def turnTrace (n : ℕ) : Trace X n ≃ᵐ Trace X n :=
  let A := MeasurableEquiv.arrowProdEquivProdArrow X ℝ (Fin (n+1))
  A.trans (((turnStates n).prodCongr (MeasurableEquiv.refl _)).trans A.symm)

omit [Fintype X] in
theorem turn_trace_preserving [Finite X] (n : ℕ) : MeasurePreserving (turnTrace
    (X:=X) n) (ref n) (ref n) := by
  classical
  let := Fintype.ofFinite X
  have h := measurePreserving_arrowProdEquivProdArrow X ℝ (Fin (n+1))
    (fun _=>Measure.count) (fun _=>positiveTime)
  exact h.trans (((turn_states_preserving (X:=X) n).prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin (n+1)=>positiveTime))).trans h.symm)

/-- Reconstruct a chronological trace by prepending the entrance label and appending the final
holding time. -/
def chronological {n : ℕ} (x : X) (v : Prior X n) (r : ℝ) : Trace X n :=
  fun i => ((Fin.cons (α:=fun _=>X) x (fun j=>(v j).1)) i,
    (Fin.snoc (α:=fun _=>ℝ) (fun j=>(v j).2) r) i)

omit [Fintype X] [MeasurableSingletonClass X] in
theorem turn_trace_undo {n : ℕ} (x : X) (v : Prior X n) (r : ℝ) :
    (turnTrace n).symm (appendHold v x r)=chronological x v r := by
  funext i
  apply Prod.ext
  · change ((headStates n).symm (lastStates n (fun j=>(appendHold v x r j).1))) i=_
    have e : lastStates n (fun j=>(appendHold v x r j).1)=(x,fun j=>(v j).1) := by
      apply Prod.ext
      · change (appendHold v x r (Fin.last n)).1=x
        simp [appendHold]
      · funext j
        change (appendHold v x r ((Fin.last n).succAbove j)).1=(v j).1
        simp [appendHold]
    rw [e]
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [headStates,chronological,MeasurableEquiv.piFinSuccAbove]
    · simp [headStates,chronological,MeasurableEquiv.piFinSuccAbove]
  · change (appendHold v x r i).2=(chronological x v r i).2
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [chronological,appendHold]
    · simp [chronological,appendHold]

theorem reindex_held_ref {n : ℕ} {F : Trace X n → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ z,F z ∂ref n)=
      ∑ x : X,∫⁻ p,F (chronological x p.1 p.2) ∂(priorRef n).prod positiveTime := by
  rw [(turn_trace_preserving (X:=X) n).symm.lintegral_map_equiv F (turnTrace n).symm]
  have m : Measurable (fun z=>F ((turnTrace n).symm z)) :=
    mF.comp (turnTrace n).symm.measurable
  rw [split_held_ref m]
  simp_rw [turn_trace_undo]

end
end U12B194
