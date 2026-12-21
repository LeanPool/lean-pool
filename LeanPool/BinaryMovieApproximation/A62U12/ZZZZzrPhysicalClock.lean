/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzqOrdinaryOrigin

/-! Paint the actual binary path from cumulative *physical* holding times.
The open-interval version has exact pointwise reflection. Endpoint values
will be restored in law, not by intersecting uncountably many null sets. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Signed location of the indexed interval boundary, summing lengths from the origin. -/
def edge (v : Lengths) : ℤ→ℝ
  | .ofNat n => ∑ j ∈ Finset.range n,(v j:ℝ)
  | .negSucc n => -(∑ j ∈ Finset.range (n+1),(v (Int.negSucc j):ℝ))
theorem edge_zero (v : Lengths) : edge v 0=0 := by simp [edge]
theorem edge_next (v : Lengths) (n : ℤ) : edge v (n+1)=edge v n+v n := by
  cases n with
  | ofNat n => exact Finset.sum_range_succ _ _
  | negSucc n =>
    cases n with
    | zero => simp [edge]
    | succ n =>
      change -(∑ j ∈ Finset.range (n+1),(v (Int.negSucc j):ℝ))=
        -(∑ j ∈ Finset.range ((n+1)+1),(v (Int.negSucc j):ℝ))+(v (Int.negSucc (n+1)):ℝ)
      rw [Finset.sum_range_succ (n:=n+1)];ring
theorem edge_meas (n : ℤ) : Measurable (fun v : Lengths => edge v n) := by
  cases n <;> unfold edge <;> fun_prop
theorem edge_turn (v : Lengths) (n : ℤ) : edge (turn v) n=(v 0:ℝ)-edge v (1-n) := by
  refine Int.inductionOn' (motive:=fun z => edge (turn v) z=(v 0:ℝ)-edge v (1-z)) n 0 ?_ ?_ ?_
  · simp [edge_zero,show edge v 1=edge v 0+v 0 from edge_next v 0]
  · intro n _ ih
    rw [edge_next,ih,show 1-(n+1) = -n by omega,show 1-n=(-n)+1 by omega,edge_next]
    change _ + (v (-n):ℝ)=_;ring
  · intro n _ ih
    have e := edge_next (turn v) (n-1)
    rw [show n-1+1=n by omega,ih] at e
    change _=edge (turn v) (n-1)+(v (-(n-1)):ℝ) at e
    rw [show 1-(n-1)=(1-n)+1 by omega,edge_next]
    rw [show -(n-1)=1-n by omega] at e;linarith
/-- Boolean phase of the indexed interval when starting in phase `b`. -/
def on (b : Bool) (n : ℤ) := (slot b n).1
theorem on_neg (b : Bool) (n : ℤ) : on b (-n)=on b n := by
  have e := congrArg Prod.fst (slot_reverse b n)
  exact e.symm
open Classical in
/-- Paint the alternating intervals onto real time; the flag selects inclusion of the left
endpoint. -/
def paintAt (closed : Bool) (b : Bool) (p : OriginSpace) (t : ℝ) : Bool :=
  decide (∃ n : ℤ,on b n=true ∧ (if closed then edge p.1 n≤p.2+t else edge p.1 n<p.2+t) ∧
    p.2+t<edge p.1 (n+1))
theorem paint_meas (closed b : Bool) : Measurable (paintAt closed b) := by
  classical
  apply Measurable.of_eval; intro t
  let P (p : OriginSpace) :=
    ∃ n : ℤ,
      on b n = true ∧
        (if closed then edge p.1 n ≤ p.2 + t else edge p.1 n < p.2 + t) ∧
          p.2 + t < edge p.1 (n + 1)
  have e :
    (fun p : OriginSpace => paintAt closed b p t) = fun p => if P p then true else false := by
    funext p; by_cases h : P p <;> simp [paintAt, P] at h ⊢
  rw [e]; apply Measurable.ite _ measurable_const measurable_const
  unfold P; rw [Set.ofPred_exists]; apply MeasurableSet.iUnion
  intro n
  rw [Set.ofPred_and]
  apply MeasurableSet.inter (MeasurableSet.const _)
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · cases closed <;>
      first
      |
        exact
          measurableSet_lt ((edge_meas n).comp measurable_fst) (measurable_snd.add_const _)
      |
        exact
          measurableSet_le ((edge_meas n).comp measurable_fst) (measurable_snd.add_const _)
  · exact measurableSet_lt (measurable_snd.add_const _) ((edge_meas _).comp measurable_fst)
theorem paint_turn (b : Bool) (p : OriginSpace) (t : ℝ) :
    paintAt false b (mirror p) t=paintAt false b p (-t) := by
  classical
  simp only [paintAt,decide_eq_decide,Bool.false_eq_true,ite_false];constructor
  · rintro ⟨n,hn,h1,h2⟩
    refine ⟨-n,(on_neg b n).trans hn,?_,?_⟩
    all_goals
      dsimp [mirror] at h1 h2 ⊢
      rw [edge_turn,show 1-n=(-n)+1 by omega] at h1
      rw [edge_turn,show 1-(n+1)= -n by omega] at h2
      linarith
  · rintro ⟨n,hn,h1,h2⟩;refine ⟨-n,(on_neg b n).trans hn,?_,?_⟩ <;>
      dsimp [mirror] at h1 h2 ⊢ <;> rw [edge_turn] <;>
      first | rw [show 1- -n=n+1 by omega];linarith | rw [show 1-(-n+1)=n by omega];linarith
end A62U12.Ideal
