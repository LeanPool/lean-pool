/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxRotate
public import LeanPool.DegreeFibreSwitches.BoxWitness
public import LeanPool.DegreeFibreSwitches.BoxCapacity
public import LeanPool.DegreeFibreSwitches.BoxCut

/-! # The two possible obstructions in a minimum disconnected difference -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a : Fin n} {u v w : List (Fin n)}

private theorem simple_case (h : Critical c a w) (d : (a :: w).Nodup) : Hole c a w := by
  have r := h.regular
  have cap := h.cap r
  refine ⟨d,h.long,h.1,⟨cap.1,fun e => Nat.le_trans (cap.2 e) (Nat.min_le_left _ _)⟩,?_⟩
  intro s hs t ht hc
  have split := (alt_perm (a :: w)).nodup_iff.mpr d
  have apart := (List.pairwise_append.mp split).2.2
  exact r.uses s hs t ht (apart s hs t ht) hc

private theorem repeated_case (h : Critical c a (u ++ a :: v)) : Separated c a u v := by
  have no := h.at_pair
  have hu : u.length % 2 = 0 := by
    have hn : ¬ u.length % 2 = 1 := fun he => no.1 he rfl
    omega
  have hl := h.1
  rw [List.length_append, List.length_cons] at hl
  have hv : v.length % 2 = 0 := by omega
  have cap := h.cap h.regular
  rw [walk_split] at cap
  exact separated_cut hu hv cap h.regular (h.reflect hu).regular

theorem obstruction_of_broken {k : Nat} (h : Broken (Fits c) k) : Obstruction c k := by
  obtain ⟨z,x,crit,le⟩ := critical_of_broken h
  by_cases nd : (z :: x).Nodup
  · exact Or.inl ⟨z,x,simple_case crit nd,le⟩
  obtain ⟨pre,s,left,right,order⟩ := repeat_split _ nd
  have rot := (crit.restart order).1
  rw [List.append_assoc, List.cons_append] at rot
  refine Or.inr ⟨s,left,right ++ pre,repeated_case rot,?_⟩
  have len := congrArg List.length order
  simp only [List.length_append, List.length_cons] at len ⊢
  omega

end DegreeBox
