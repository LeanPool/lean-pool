/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field

/-! The layers of the prefixes and suffixes terminating at visiting dart segments. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- All darts at or before the last visiting dart lie before the row's upper face. -/
theorem restore_take_through_row {L : ℕ} {a b c d : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hseg : IsLayeredWalk L c d ((p.drop i).take (j - i))) :
    IsLayeredWalk L a d (p.take j) := by
  have hj' : j - 1 < p.darts.length := by rw [Walk.length_darts]; omega
  let e := getElem p.darts (j - 1) hj'
  have hes : e ∈ ((p.drop i).take (j - i)).darts := by
    rw [Walk.darts_take, Walk.darts_drop]
    have hn : j - 1 - i < ((p.darts.drop i).take (j - i)).length := by
      simp only [List.length_take, List.length_drop]
      omega
    simpa only [e, List.getElem_take, List.getElem_drop, Nat.add_sub_of_le (show i ≤
      j - 1 by omega)]
      using List.getElem_mem (l := (p.darts.drop i).take (j - i)) hn
  have he : e ∈ (p.drop (j - 1)).darts := by
    rw [Walk.darts_drop, List.drop_eq_getElem_cons hj']
    exact List.mem_cons_self
  have hb : j - 1 + 1 = j := by omega
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x ∈ p.darts := by rw [Walk.darts_take] at hx; exact List.mem_of_mem_take hx
    refine ⟨(hp.1 x hx').1, (hp.1 x hx').2.1, ?_⟩
    rw [Walk.darts_take, ← hb, List.take_succ_eq_append_getElem hj', List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (outside_take_layer_le hp he (by simpa only [Walk.darts_take] using hx)).trans_lt
        (hseg.1 _ hes).2.2
    · exact (hseg.1 _ hes).2.2
  · rw [Walk.darts_take]
    exact hp.2.sublist ((List.take_sublist _ _).map _)

/-- All darts at or after the first visiting dart lie at or after the row's lower face. -/
theorem restore_drop_from_row {L : ℕ} {a b c d : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hseg : IsLayeredWalk L c d ((p.drop i).take (j - i))) :
    IsLayeredWalk L c b (p.drop i) := by
  have hi : i < p.darts.length := by rw [Walk.length_darts]; omega
  let e := getElem p.darts i hi
  have hes : e ∈ ((p.drop i).take (j - i)).darts := by
    rw [Walk.darts_take, Walk.darts_drop]
    have hn : 0 < ((p.darts.drop i).take (j - i)).length := by
      simp only [List.length_take, List.length_drop]
      omega
    simpa only [e, List.getElem_take, List.getElem_drop, Nat.add_zero]
      using List.getElem_mem (l := (p.darts.drop i).take (j - i)) hn
  have he : e ∈ (p.take (i + 1)).darts := by
    rw [Walk.darts_take, List.take_succ_eq_append_getElem hi]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x ∈ p.darts := by rw [Walk.darts_drop] at hx; exact List.mem_of_mem_drop hx
    refine ⟨(hp.1 x hx').1, ?_, (hp.1 x hx').2.2⟩
    rw [Walk.darts_drop, List.drop_eq_getElem_cons hi, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (hseg.1 _ hes).2.1
    · exact (hseg.1 _ hes).2.1.trans
        (outside_le_layer_drop hp he (by simpa only [Walk.darts_drop] using hx))
  · rw [Walk.darts_drop]
    exact hp.2.sublist ((List.drop_sublist _ _).map _)

end FPPCurvature
