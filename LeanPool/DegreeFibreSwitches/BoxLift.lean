/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore

/-!
# Translation by the complete lower multiset

The background of a switch contains every required copy: for each edge,
at least one endpoint state has no extra copy of that edge outside the
background. The same argument applies to a discrepancy decomposition.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {L X Y R B U V : Graph n} {c : Caps n}

private theorem splitLower (le : ∀ e, L.count e ≤ X.count e) :
    ∃ R : Graph n, X.Perm (L ++ R) := by
  induction L generalizing X with
  | nil => exact ⟨X, List.Perm.refl _⟩
  | cons a L ih =>
    have pos : 0 < X.count a := by
      have t := le a
      simp only [List.count_cons_self] at t
      omega
    have pm := List.perm_cons_erase (List.count_pos_iff.mp pos)
    have tail (e : Edge n) : L.count e ≤ (X.erase a).count e := by
      have t := le e
      rw [pm.count_eq e, List.count_cons, List.count_cons] at t
      omega
    obtain ⟨R, hp⟩ := ih tail
    exact ⟨R, pm.trans (List.Perm.cons a hp)⟩

private theorem commonLower (hx : InBox L c X) (hy : InBox L c Y)
    (px : X.Perm (U ++ R)) (py : Y.Perm (U ++ B)) (dis : Apart R B) :
    ∃ V : Graph n, U.Perm (L ++ V) := by
  apply splitLower
  intro e
  by_cases hr : e ∈ R
  · have t := (hy.2 e).1
    rw [py.count_eq e, List.count_append, List.count_eq_zero_of_not_mem (dis e hr),
      Nat.add_zero] at t
    exact t
  · have t := (hx.2 e).1
    rw [px.count_eq e, List.count_append, List.count_eq_zero_of_not_mem hr,
      Nat.add_zero] at t
    exact t

private theorem cancelLower (h : (L ++ X).Perm (L ++ Y)) : X.Perm Y := by
  induction L with
  | nil => exact h
  | cons a l ih => exact ih h.cons_inv

private theorem exposeLower (p : X.Perm (U ++ R)) (u : U.Perm (L ++ V)) :
    X.Perm (L ++ (V ++ R)) := by
  rw [← List.append_assoc]
  exact p.trans (u.append_right R)

private theorem addLower (hL : Clean L) (h : Fits c R) : InBox L c (L ++ R) := by
  constructor
  · intro e he
    exact (List.mem_append.mp he).elim (hL e) (h.1 e)
  · intro e
    rw [List.count_append]
    have t := h.2 e
    omega

private theorem removeLower (h : InBox L c X) (p : X.Perm (L ++ R)) : Fits c R := by
  constructor
  · intro e he
    exact h.1 e (p.mem_iff.mpr (List.mem_append.mpr (.inr he)))
  · intro e
    have t := (h.2 e).2
    rw [p.count_eq e, List.count_append] at t
    exact Nat.le_of_add_le_add_left t

private theorem apartFour {a b d e : Fin n} (h : [a,b,d,e].Nodup) :
    Apart [edge a b, edge d e] [edge b d, edge e a] := by
  simp [List.nodup_cons] at h
  intro x hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h' | h'
  all_goals
    unfold edge at h'
    split at h' <;> split at h' <;> simp only [Prod.mk.injEq] at h' <;> omega

private theorem moveTwo (x y : Edge n) (L U : Graph n) :
    (L ++ x :: y :: U).Perm (x :: y :: (L ++ U)) := by
  have p : (L ++ [x,y]).Perm ([x,y] ++ L) := List.perm_append_comm
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using p.append_right U

private theorem stepUp (L : Graph n) (h : Switch X Y) : Switch (L ++ X) (L ++ Y) := by
  obtain ⟨a,b,d,e,U,nd,px,py⟩ := h
  exact ⟨a,b,d,e,L ++ U,nd,(px.append_left L).trans (moveTwo _ _ _ _),
    (py.append_left L).trans (moveTwo _ _ _ _)⟩

private theorem stepDown (hx : InBox L c X) (hy : InBox L c Y) (h : Switch X Y)
    (rx : X.Perm (L ++ R)) (ry : Y.Perm (L ++ B)) : Switch R B := by
  obtain ⟨a,b,d,e,U,nd,px,py⟩ := h
  have ux : X.Perm (U ++ [edge a b, edge d e]) :=
    (show X.Perm ([edge a b, edge d e] ++ U) from px).trans List.perm_append_comm
  have uy : Y.Perm (U ++ [edge b d, edge e a]) :=
    (show Y.Perm ([edge b d, edge e a] ++ U) from py).trans List.perm_append_comm
  obtain ⟨V, uv⟩ := commonLower hx hy ux uy (apartFour nd)
  refine ⟨a,b,d,e,V,nd,?_,?_⟩
  · have p := cancelLower (rx.symm.trans (exposeLower ux uv))
    exact p.trans (show (V ++ [edge a b, edge d e]).Perm ([edge a b, edge d e] ++ V)
      from List.perm_append_comm)
  · have p := cancelLower (ry.symm.trans (exposeLower uy uv))
    exact p.trans (show (V ++ [edge b d, edge e a]).Perm ([edge b d, edge e a] ++ V)
      from List.perm_append_comm)

private theorem reachUp (hL : Clean L) (h : Reach (Fits c) X Y) :
    Reach (InBox L c) (L ++ X) (L ++ Y) := by
  induction h with
  | perm hx hy p => exact .perm (addLower hL hx) (addLower hL hy) (p.append_left L)
  | step hx hy s => exact .step (addLower hL hx) (addLower hL hy) (stepUp L s)
  | trans _ _ left right => exact .trans left right

private theorem validStart {P : Graph n → Prop} (h : Reach P X Y) : P X := by
  induction h with
  | perm hx _ _ => exact hx
  | step hx _ _ => exact hx
  | trans _ _ left _ => exact left

/-- A path can be lowered with any choice of representatives at its two ends.
At a composite path we choose the same representative for the shared state. -/
private theorem reachDown (h : Reach (InBox L c) X Y)
    (px : X.Perm (L ++ R)) (py : Y.Perm (L ++ B)) : Reach (Fits c) R B := by
  induction h generalizing R B with
  | perm hx hy p =>
    exact .perm (removeLower hx px) (removeLower hy py)
      (cancelLower (px.symm.trans (p.trans py)))
  | step hx hy s =>
    exact .step (removeLower hx px) (removeLower hy py) (stepDown hx hy s px py)
  | trans _ second left right =>
    have mid := validStart second
    obtain ⟨V, pv⟩ := splitLower (fun e => (mid.2 e).1)
    exact .trans (left px pv) (right pv py)

private theorem degreeShift (h : X.Perm (L ++ R)) (v : Fin n) :
    deg X v = deg L v + deg R v := by
  have eq := (h.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length_eq
  simpa only [deg, List.filter_append, List.length_append] using eq

private theorem sameShift (px : X.Perm (L ++ R)) (py : Y.Perm (L ++ B)) :
    Same X Y ↔ Same R B := by
  unfold Same
  constructor
  · intro h v
    have eq := h v
    rw [degreeShift px, degreeShift py] at eq
    exact Nat.add_left_cancel eq
  · intro h v
    rw [degreeShift px, degreeShift py, h v]

/-- Translation by the full lower multiset preserves disconnected witnesses
at every discrepancy budget. No positivity assumption is made on a width. -/
theorem broken_lift {L : Graph n} (hL : Clean L) (c : Caps n) (k : Nat) :
    Broken (InBox L c) k ↔ Broken (Fits c) k := by
  constructor
  · rintro ⟨X,Y,hx,hy,hs,hn,U,R,B,px,py,dis,le⟩
    obtain ⟨V, hv⟩ := commonLower hx hy px py dis
    have rx := exposeLower px hv
    have ry := exposeLower py hv
    have fx := removeLower hx rx
    have fy := removeLower hy ry
    refine ⟨V ++ R, V ++ B, fx, fy, (sameShift rx ry).mp hs, ?_,
      V, R, B, List.Perm.refl _, List.Perm.refl _, dis, le⟩
    intro path
    apply hn
    exact .trans (.perm hx (addLower hL fx) rx)
      (.trans (reachUp hL path) (.perm (addLower hL fy) hy ry.symm))
  · rintro ⟨X,Y,hx,hy,hs,hn,U,R,B,px,py,dis,le⟩
    have sx := List.Perm.refl (L ++ X)
    have sy := List.Perm.refl (L ++ Y)
    refine ⟨L ++ X, L ++ Y, addLower hL hx, addLower hL hy,
      (sameShift sx sy).mpr hs, fun path => hn (reachDown path sx sy),
      L ++ U, R, B, ?_, ?_, dis, le⟩
    · rw [List.append_assoc]
      exact px.append_left L
    · rw [List.append_assoc]
      exact py.append_left L

end DegreeBox
end
