/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxTransport
public import LeanPool.DegreeFibreSwitches.BoxMinimal
public import LeanPool.DegreeFibreSwitches.BoxDegrees
public import LeanPool.DegreeFibreSwitches.BoxExtract

/-! # A single alternating walk accounts for every difference copy -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {U R B : Graph n}

private theorem red_nonempty (h : Minimal c U R B) : R ≠ [] := by
  rintro rfl
  cases B with
  | nil => exact h.bad (.perm h.left h.right (List.Perm.refl _))
  | cons e B =>
    have pos : 0 < deg (e :: B) e.1 := by simp [deg]
    rw [← h.same e.1, deg_nil] at pos
    omega

theorem critical_of_broken {k : Nat} (h : Broken (Fits c) k) :
    ∃ a w, Critical c a w ∧ w.length + 1 ≤ k := by
  obtain ⟨W,S,T,hm,le⟩ := minimal_of_broken h
  have hs := (fits_right hm.left).1
  have ht := (fits_right hm.right).1
  obtain ⟨a,w,S',T',odd,p,q⟩ := extract_walk hs ht hm.same (red_nonempty hm)
  have cr := (clean_append.mp ((clean_perm p).mp hs)).1
  have cb := (clean_append.mp ((clean_perm q).mp ht)).1
  have clean := (clean_perm (alt_perm (walk a w a))).mp (clean_append.mpr ⟨cr,cb⟩)
  have pos : 0 < (evens (walk a w a)).length + (odds (walk a w a)).length := by
    rw [alt_length, walk_length]
    omega
  obtain ⟨rfl,rfl⟩ := hm.whole p q (closed_same clean odd) pos
  rw [List.append_nil] at p q
  refine ⟨a,w,⟨odd,W,hm.reorder p q⟩,?_⟩
  rw [p.length_eq, q.length_eq, alt_length, walk_length] at le
  exact le

end DegreeBox
