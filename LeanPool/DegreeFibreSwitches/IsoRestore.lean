/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoParts
public import LeanPool.DegreeFibreSwitches.IsoParity

/-!
# Restoring the two original red copies

The two noncrossing copies lie in a single trail. In its red part, replace
those copies by the two removed ones. This preserves the labelled degrees
and the number of nonempty parts, but need not preserve a traversal order.
-/

@[expose] public section
namespace DegreeBox.Flip
open DegreeBox.Parts

variable {n : Nat} {X Y Z : Graph n} {p : Nat}

-- Move the restored copies past the unchanged first part, preserving all
-- multiplicities even if that first part contains copies of the same edges.
private theorem place_after {U A V : Graph n} {k l : Edge n}
    (x : X.Perm (k :: l :: U)) (u : U.Perm (A ++ V)) :
    X.Perm (A ++ k :: l :: V) := by
  have sw : (([k, l] ++ A) ++ V).Perm ((A ++ [k, l]) ++ V) :=
    List.perm_append_comm.append_right V
  rw [List.append_assoc, List.append_assoc] at sw
  exact x.trans (((u.cons l).cons k).trans sw)

/-- Restore the removed red pair in one part without losing any parts. -/
theorem restore (h : Internal X Z Y) (parts : Pieces Trail p Z Y) : Pieces Block p X Y := by
  induction p generalizing X Z Y with
  | zero =>
    obtain ⟨rfl, _⟩ := parts
    obtain ⟨_, _, _, _, _, _, z, _⟩ := h.data
    have bad := z.length_eq
    simp at bad
  | succ p ih =>
    obtain ⟨A, D, Q, T, r, b, tr, tail⟩ := parts
    obtain ⟨S, i, j, k, l, U, z, x, hi, hj, us, ys⟩ := h.data
    have ds : Across S D := fun e he =>
      ys e (b.mem_iff.mpr (List.mem_append_left _ he))
    rcases split_two tr ds (r.symm.trans z) hi hj us with
      ⟨V, _, u⟩ | ⟨V, q, u⟩
    · -- The first trail contains both noncrossing copies.
      have xr : X.Perm ((k :: l :: V) ++ Q) := x.trans ((u.cons l).cons k)
      have cl := (clean_append.mp ((clean_perm xr).mp h.clean)).1
      have same : Same (k :: l :: V) D := by
        intro v
        have eq := h.same v
        rw [deg_perm xr, deg_perm r, deg_append, deg_append] at eq
        exact (Nat.add_right_cancel eq).trans (tr.info.1.1.same v)
      have apart : Apart (k :: l :: V) D := by
        intro e he hd
        exact h.old e (xr.mem_iff.mpr (List.mem_append_left _ he))
          (b.mem_iff.mpr (List.mem_append_left _ hd))
      exact ⟨_, D, Q, T, xr, b, ⟨⟨cl, tr.info.1.1.blue, apart, same⟩,
        List.cons_ne_nil _ _⟩, forget_order tail⟩
    · -- The first trail is unchanged. Restrict the switch to the tail.
      have xr := place_after x u
      have cl := (clean_append.mp ((clean_perm xr).mp h.clean)).2
      have same : Same (k :: l :: V) Q := by
        intro v
        have eq := h.same v
        rw [deg_perm xr, deg_perm r, deg_append, deg_append] at eq
        exact Nat.add_left_cancel eq
      have old : Apart (k :: l :: V) T := fun e he ht =>
        h.old e (xr.mem_iff.mpr (List.mem_append_right _ he))
          (b.mem_iff.mpr (List.mem_append_right _ ht))
      have fresh : Apart Q T := fun e he ht =>
        h.next e (r.mem_iff.mpr (List.mem_append_right _ he))
          (b.mem_iff.mpr (List.mem_append_right _ ht))
      have vs : Across S V := fun e he =>
        us e (u.mem_iff.mpr (List.mem_append_right _ he))
      have ts : Across S T := fun e he =>
        ys e (b.mem_iff.mpr (List.mem_append_right _ he))
      have sub : Internal (k :: l :: V) Q T :=
        ⟨cl, same, old, fresh, S, i, j, k, l, V, q, List.Perm.refl _, hi, hj, vs, ts⟩
      exact ⟨A, D, _, T, xr, b, tr.info.1, ih sub tail⟩

end DegreeBox.Flip
