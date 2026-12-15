/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185End.Physical
public import LeanPool.C185WholeSquare.C185Multi.Limit

/-!
# Square in end
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185Collar C185Screen
namespace C185End
variable {N k : ℕ} (a : Start N (k + 21))
/-- The starting vertex of this antidiagonal has no previous edge in the square. -/
def onBoundary := a.1.val=0 ∨ a.2.val+(k+21)=N
/-- Square edges outside the given terminal antidiagonal segment. -/
abbrev OuterEdge := {e : Edge N // e ∉ range (edge N (k+21) a)}
/-- Observed ternary letters of the square outside the terminal segment. -/
def outsideData (s : ℝ) (x : Site N → ℝ) (e : OuterEdge a) := squareField N s x e.val
private theorem outerEnds (b : onBoundary a) (e : OuterEdge a) :
    protect (walk N (k+21) a) (e.val.1.castSucc,e.val.2.succ) ∧
    protect (walk N (k+21) a) (e.val.1.succ,e.val.2.castSucc) := by
  constructor
  · intro j h; by_contra hj
    have x := congrArg (fun i : Site N => i.1.val) h
    have y := congrArg (fun i : Site N => i.2.val) h
    change a.1.val+j.val=e.val.1.val at x
    change a.2.val+(k+21-j.val)=e.val.2.val+1 at y
    apply e.property; refine ⟨⟨j.val,by omega⟩,?_⟩
    apply Prod.ext <;> apply Fin.ext
    · exact x
    · change a.2.val+(k+21-(j.val+1)) = _; omega
  · intro j h; by_contra hj
    have x := congrArg (fun i : Site N => i.1.val) h
    have y := congrArg (fun i : Site N => i.2.val) h
    change a.1.val+j.val=e.val.1.val+1 at x
    change a.2.val+(k+21-j.val)=e.val.2.val at y
    have hp : 0 < j.val := by rcases b with bb|bb <;> omega
    apply e.property; refine ⟨⟨j.val-1,by omega⟩,?_⟩
    apply Prod.ext <;> apply Fin.ext
    · change a.1.val+(j.val-1) = _; omega
    · change a.2.val+(k+21-(j.val-1+1)) = _; omega
theorem free_exterior (b : onBoundary a) (s : ℝ) : freeExt (walk N (k+21) a) (outsideData a s) := by
  intro x y h; funext e
  simp only [outsideData,squareField,h _ (outerEnds a b e).1,h _ (outerEnds a b e).2]
theorem meas_out (s : ℝ) (y) : MeasurableSet (fiber (outsideData a s) y) := by
  have hm : Measurable (outsideData a s) := by
    apply Measurable.of_eval; intro e
    unfold outsideData squareField C185Square.code
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        measurable_const)
  exact hm (measurableSet_singleton y)
/-- Split a full field into its terminal buffer, exterior, and omitted terminal letter. -/
def readEnd (w : Edge N → Fin 3) :=
  ((fun i : Buf k => w (edge N (k+21) a i.val), fun e : OuterEdge a => w e.val),
    w (edge N (k+21) a (central k)))
theorem all_letters (w z : Edge N → Fin 3) (h : readEnd a w = readEnd a z) : w=z := by
  funext e
  by_cases hi : e ∈ range (edge N (k+21) a)
  · obtain ⟨j,rfl⟩ := hi
    by_cases hc : j=central k
    · subst j; exact congrArg Prod.snd h
    · exact congrArg (fun y => y.1.1 ⟨j,hc⟩) h
  · exact congrArg (fun y => y.1.2 ⟨e,hi⟩) h
theorem read_end_physical (s : ℝ) (x : Site N → ℝ) :
    readEnd a (squareField N s x) =
    (keep (rawBuf (walk N (k+21) a) s) (outsideData a s) x,
      raw (walk N (k+21) a) s x (central k)) := by
  have he := read_eq_cell N (k+21) a s x
  exact Prod.ext (Prod.ext (funext fun e => congrFun he e.val) rfl) (congrFun he (central k))
end C185End
