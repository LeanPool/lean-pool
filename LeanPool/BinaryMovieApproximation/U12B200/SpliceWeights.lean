/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.ReferenceSplice

/-! Literal rates, clock order, and phase-indexed duration under the
chronological reference split. The two join edges are not erased. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory A62U12.Ideal U12B161 U12B169
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Apply a two-state observable to the adjacent labels of a specified trace edge. -/
def edgeEval {Y : Type*} {n : ℕ} (w : X → X → Y) (z : Trace X n) (i : Fin n) :=
  w (z i.castSucc).1 (z i.succ).1

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem join_edge_left {Y : Type*} {a b : ℕ} (f : X → X → Y) (z : Trace X a) (w : Trace X b)
    (i : Fin a) :
    edgeEval f (join z w) (Fin.castAdd b i.castSucc)=edgeEval f z i := by
  unfold edgeEval
  rw [show (Fin.castAdd b i.castSucc).castSucc=Fin.castAdd (b+1) i.castSucc from Fin.ext rfl,
    show (Fin.castAdd b i.castSucc).succ=Fin.castAdd (b+1) i.succ from Fin.ext rfl,
    join_left,join_left]

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem join_edge_right {Y : Type*} {a b : ℕ} (f : X → X → Y) (z : Trace X a) (w : Trace X b)
    (i : Fin b) :
    edgeEval f (join z w) (Fin.natAdd (a+1) i)=edgeEval f w i := by
  unfold edgeEval
  rw [show (Fin.natAdd (a+1) i).castSucc=Fin.natAdd (a+1) i.castSucc from Fin.ext rfl,
    show (Fin.natAdd (a+1) i).succ=Fin.natAdd (a+1) i.succ from Fin.ext rfl,
    join_right,join_right]

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem join_edge_bridge {Y : Type*} {a b : ℕ} (f : X → X → Y) (z : Trace X a) (w : Trace X b) :
    edgeEval f (join z w) (Fin.castAdd b (Fin.last a))=
      f (z (Fin.last a)).1 (w 0).1 := by
  unfold edgeEval
  rw [show (Fin.castAdd b (Fin.last a)).castSucc=Fin.castAdd (b+1) (Fin.last a) from Fin.ext rfl,
    show (Fin.castAdd b (Fin.last a)).succ=Fin.natAdd (a+1) (0:Fin (b+1)) from Fin.ext rfl,
    join_left,join_right]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem holds_join (C : Rival X) {a b : ℕ} (z : Trace X a) (w : Trace X b) :
    holdProd C (join z w)=holdProd C z*holdProd C w := by
  let f (i : Fin ((a+1)+(b+1))) := Real.exp (-exits C (join z w i).1*(join z w i).2)
  change (∏ i,f i)=_
  rw [Fin.prod_univ_add (a:=a+1) (b:=b+1) f]
  simp only [f,join_left,join_right,holdProd]

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem steps_join {a b : ℕ} (q : X → X → ℝ) (z : Trace X a) (w : Trace X b) :
    stepProd q (join z w)=stepProd q z*q (z (Fin.last a)).1 (w 0).1*stepProd q w := by
  change (∏ i : Fin (joined a b),edgeEval q (join z w) i)=
    (∏ i : Fin a,edgeEval q z i)*q (z (Fin.last a)).1 (w 0).1*(∏ i : Fin b,edgeEval q w i)
  rw [Fin.prod_univ_add (a:=a+1) (b:=b),Fin.prod_univ_castSucc]
  simp_rw [join_edge_left,join_edge_right,join_edge_bridge]

open scoped Classical in
/-- One for a change of gate label across an edge and zero otherwise. -/
def colorEdge (d : X → Bool) (x y : X) : ℕ := if d x=d y then 0 else 1

open scoped Classical in
/-- Phase-rank offset for the second trace, including any change of gate label at the join. -/
def offset {a b : ℕ} (d : X → Bool) (z : Trace X a) (w : Trace X b) :=
  phases d z+colorEdge d (z (Fin.last a)).1 (w 0).1

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem phases_join {a b : ℕ} (d : X → Bool) (z : Trace X a) (w : Trace X b) :
    phases d (join z w)=offset d z w+phases d w := by
  change (∑ i : Fin (joined a b),edgeEval (colorEdge d) (join z w) i)=
    (∑ i : Fin a,edgeEval (colorEdge d) z i)+colorEdge d (z (Fin.last a)).1 (w 0).1+
      (∑ i : Fin b,edgeEval (colorEdge d) w i)
  rw [Fin.sum_univ_add (a:=a+1) (b:=b),Fin.sum_univ_castSucc]
  simp_rw [join_edge_left,join_edge_right,join_edge_bridge]

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rank_le_phases {n : ℕ} (d : X → Bool) (z : Trace X n) (i : Fin (n + 1)) :
    runIndex d z i ≤ phases d z := by
  unfold runIndex phases
  apply Finset.sum_le_sum
  intro j _
  split <;> omega

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem rank_join_left {a b : ℕ} (d : X → Bool) (z : Trace X a) (w : Trace X b) (i : Fin (a + 1)) :
    runIndex d (join z w) (Fin.castAdd (b+1) i)=runIndex d z i := by
  change (∑ j : Fin (joined a b),if j.val < i.val then edgeEval (colorEdge d) (join z w) j else 0)=
    ∑ j : Fin a,if j.val < i.val then edgeEval (colorEdge d) z j else 0
  rw [Fin.sum_univ_add (a:=a+1) (b:=b),Fin.sum_univ_castSucc]
  have h : ¬a < i.val := by have i0 := i.isLt;omega
  have k (j : Fin b) : ¬(a+1+j.val) < i.val := by have i0 := i.isLt;omega
  simp_rw [Fin.val_castAdd,Fin.val_castSucc,Fin.val_last,Fin.val_natAdd,k,h,ite_false,
    Finset.sum_const_zero,add_zero,join_edge_left]

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem rank_join_right {a b : ℕ} (d : X → Bool) (z : Trace X a) (w : Trace X b) (i : Fin (b + 1)) :
    runIndex d (join z w) (Fin.natAdd (a+1) i)=offset d z w+runIndex d w i := by
  change (∑ j : Fin (joined a b),if j.val < a+1+i.val then edgeEval (colorEdge d)
    (join z w) j else 0)=
    (∑ j : Fin a,edgeEval (colorEdge d) z j)+colorEdge d (z (Fin.last a)).1 (w 0).1+
      (∑ j : Fin b,if j.val < i.val then edgeEval (colorEdge d) w j else 0)
  rw [Fin.sum_univ_add (a:=a+1) (b:=b),Fin.sum_univ_castSucc]
  have h (j : Fin a) : j.val < a+1+i.val := by have j0 := j.isLt;omega
  have B : a < a+1+i.val := by omega
  simp_rw [Fin.val_castAdd,Fin.val_castSucc,Fin.val_last,Fin.val_natAdd,h,B,ite_true,
      Nat.add_lt_add_iff_left,
    join_edge_left,join_edge_right,join_edge_bridge]

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem duration_join {a b : ℕ} (d : X → Bool) (z : Trace X a) (w : Trace X b) (r : ℕ) :
    duration d r (join z w)=duration d r z+
      ∑ i : Fin (b+1),if offset d z w+runIndex d w i=r then (w i).2 else 0 := by
  let f (i : Fin ((a+1)+(b+1))) := if runIndex d (join z w) i=r then (join z w i).2 else 0
  change (∑ i,f i)=_
  rw [Fin.sum_univ_add (a:=a+1) (b:=b+1) f]
  simp only [f,rank_join_left,rank_join_right,join_left,join_right,duration]

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem duration_before_join {a b : ℕ} (d : X → Bool) (z : Trace X a)
    (w : Trace X b) {r : ℕ}
    (lo : r < offset d z w) : duration d r (join z w)=duration d r z := by
  classical
  rw [duration_join]
  have no (i : Fin (b+1)) : offset d z w+runIndex d w i≠r := by omega
  simp_rw [no,ite_false,Finset.sum_const_zero,add_zero]

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem duration_after_join {a b : ℕ} (d : X → Bool) (z : Trace X a)
    (w : Trace X b) (r : ℕ)
    (bridge : colorEdge d (z (Fin.last a)).1 (w 0).1 = 1) :
    duration d (offset d z w+r) (join z w)=duration d r w := by
  classical
  rw [duration_join]
  have A : duration d (offset d z w+r) z=0 := by
    unfold duration
    apply Finset.sum_eq_zero
    intro i _
    have q := rank_le_phases d z i
    have no : runIndex d z i≠offset d z w+r := by
      unfold offset
      omega
    simp [no]
  rw [A,zero_add]
  simp [duration]

open scoped Classical in
/-- Trace holding weight times the product of symmetrized transition rates along its edges. -/
def coreWeight (C : Rival X) {n : ℕ} (z : Trace X n) :=
  holdProd C z*stepProd (symRate C) z

open scoped Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem core_weight_nn (C : Rival X) {n : ℕ} (z : Trace X n) : 0 ≤ coreWeight C z :=
  mul_nonneg (Finset.prod_nonneg (fun _ _=>(Real.exp_pos _).le))
    (Finset.prod_nonneg (fun _ _=>symRate_nonneg C _ _))

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem core_join (C : Rival X) {a b : ℕ} (z : Trace X a) (w : Trace X b) :
    coreWeight C (join z w)=coreWeight C z*symRate C (z (Fin.last a)).1 (w 0).1*coreWeight C w := by
  unfold coreWeight
  rw [holds_join,steps_join]
  ring

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem core_reverse (C : Rival X) {n : ℕ} (z : Trace X n) :
    coreWeight C (revE n z)=coreWeight C z := by
  unfold coreWeight
  rw [hold_reverse,step_reverse]
  have q : (fun i j=>symRate C j i)=symRate C := by funext i j;simp [symRate,mul_comm]
  rw [q]

end
end U12B200
