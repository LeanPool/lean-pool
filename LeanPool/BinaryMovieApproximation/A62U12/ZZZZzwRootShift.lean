/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzvOriginalVisitBlock

/-! Moving the distinguished crossing by one visit changes A-origin into
B-origin and vice versa. On the physical clock it subtracts the actual
old central length, not its expectation. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Shift the origin of an interval-length sequence forward by one index. -/
def next (v : Lengths) : Lengths := fun n => v (n+1)
theorem next_meas : Measurable next := Measurable.of_eval (fun n => measurable_pi_apply (n+1))
theorem slot_root (b : Bool) (n : ℤ) :
    slot b (n+1)=((slot (!b) n).1,(slot (!b) n).2+(if b then 1 else 0)) := by
  cases b <;> apply Prod.ext <;> simp [slot] <;> omega
theorem crossing_next (k c hc b) : MeasurePreserving next (atCross k c hc b) (atCross k c hc
    (!b)) := by
  refine ⟨next_meas,?_⟩
  let z : ℤ := if b then 1 else 0
  let S (v : Holds) : Holds := fun i => v (i.1,i.2+z)
  have ms : Measurable S := Measurable.of_eval (fun i => measurable_pi_apply _)
  have e : next ∘ center b=center (!b) ∘ S := by
    funext v n;change v (slot b (n+1))=v _;rw [slot_root]
  rw [atCross,Measure.map_map next_meas (center_meas _),e,←Measure.map_map (center_meas
    (!b)) ms,indexed_shift];rfl
theorem edge_next_root (v : Lengths) (n : ℤ) :
    edge (next v) n=edge v (n+1)-(v 0:ℝ) := by
  refine Int.inductionOn' (motive:=fun n => edge (next v) n=edge v (n+1)-(v 0:ℝ)) n 0 ?_ ?_ ?_
  · rw [edge_next,edge_zero,edge_zero];ring
  · intro n _ ih;rw [edge_next,ih,edge_next v (n+1)];change _+(v (n+1):ℝ)=_;ring
  · intro n _ ih;have e := edge_next (next v) (n-1)
    rw [show n-1+1=n by omega,ih,edge_next] at e
    change _=edge (next v) (n-1)+(v (n-1+1):ℝ) at e
    rw [show n-1+1=n by omega] at e ⊢;linarith
theorem next_film (b : Bool) (v : Lengths) (a : ℝ) :
    paintAt true b (v,a+(v 0:ℝ))=paintAt true (!b) (next v,a) := by
  funext t;simp only [paintAt,decide_eq_decide,ite_true];constructor
  · rintro ⟨n,hn,lo,hi⟩
    have col := congrArg Prod.fst (slot_root b (n-1))
    rw [show n-1+1=n by omega] at col
    refine ⟨n-1,col.symm.trans hn,?_,?_⟩ <;> rw [edge_next_root,show n-1+1=n by omega] <;> linarith
  · rintro ⟨n,hn,lo,hi⟩
    refine ⟨n+1,(congrArg Prod.fst (slot_root b n)).trans hn,?_,?_⟩ <;>
      rw [edge_next_root] at lo hi <;> linarith
/-- Translate the time coordinate of a whole Boolean film. -/
def slide (d : ℝ) (v : Film) : Film := fun t => v (t+d)
theorem slide_meas (d : ℝ) : Measurable (slide d) := Measurable.of_eval
    (fun _ => measurable_pi_apply _)
theorem slide_age (b : Bool) (v : Lengths) (a d : ℝ) :
    slide d (paintAt true b (v,a))=paintAt true b (v,a+d) := by
  funext t;unfold slide paintAt;rw [show a+(t+d)=a+d+t by ring]
end A62U12.Ideal
