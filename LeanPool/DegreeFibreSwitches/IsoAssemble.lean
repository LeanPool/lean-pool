/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoAssembleLift
public import LeanPool.DegreeFibreSwitches.IsoRoute
public import LeanPool.DegreeFibreSwitches.IsoParts

/-! # Assembling a path for a partition of the fully cancelled difference -/

@[expose] public section
namespace DegreeBox.Upper

open DegreeBox.Parts

variable {n : Nat}

/-- Each trail saves one step against half its length. The partition need not be optimal. -/
theorem blocks {U R B : Graph n} {c : Caps n} {p : Nat}
    (one : ∀ {U R B : Graph n}, Fits c (U ++ R) → Fits c (U ++ B) →
      Apart R B → One R B → Fast c (U ++ R) (U ++ B) (R.length + B.length))
    (left : Fits c (U ++ R)) (right : Fits c (U ++ B)) (apart : Apart R B)
    (parts : Pieces Trail p R B) :
    ∃ k, Path (Fits c) (U ++ R) (U ++ B) k ∧ 2 * (k + p) ≤ R.length + B.length := by
  induction p generalizing U R B with
  | zero =>
    obtain ⟨rfl, rfl⟩ := parts
    exact ⟨0, .perm left right (List.Perm.refl _), by simp⟩
  | succ p ih =>
    obtain ⟨A, D, S, T, red, blue, trail, rest⟩ := parts
    obtain ⟨a, w, odd, _, headDis, ea, ed⟩ := trail
    have word : One A D := by
      rw [ea, ed]
      exact ⟨a, w, odd, List.Perm.refl _, List.Perm.refl _⟩
    have tailDis : Apart S T := by
      intro e hs ht
      exact apart e (red.mem_iff.mpr (List.mem_append_right _ hs))
        (blue.mem_iff.mpr (List.mem_append_right _ ht))
    -- Replace A by D with S fixed, then S by T with D fixed. No disjointness
    -- between two different red parts or two different blue parts is used.
    have mid := mix left right apart (MinMix.swap red) blue
    have start := groupPart U (MinMix.swap red)
    have stop := groupPart U blue
    have mid₁ := groupPart U (List.Perm.refl (S ++ D))
    have mid₂ := groupPart U (MinMix.swap (List.Perm.refl (S ++ D)))
    obtain ⟨i, first, hi⟩ :=
      one ((fits_perm start).mp left) ((fits_perm mid₁).mp mid) headDis word
    obtain ⟨j, second, hj⟩ :=
      ih ((fits_perm mid₂).mp mid) ((fits_perm stop).mp right) tailDis rest
    refine ⟨i + j, (first.reorder left mid start mid₁).trans
      (second.reorder mid right mid₂ stop), ?_⟩
    rw [red.length_eq, blue.length_eq, List.length_append, List.length_append]
    omega

/-- Apply the single-trail bound to an attained maximum and restore the lower copies. -/
theorem box_upper {L X Y : Graph n} {c : Caps n} {p : Nat}
    (one : ∀ {U R B : Graph n}, Fits c (U ++ R) → Fits c (U ++ B) →
      Apart R B → One R B → Fast c (U ++ R) (U ++ B) (R.length + B.length))
    (hL : Clean L) (hx : InBox L c X) (hy : InBox L c Y) (hp : IsP X Y p) :
    ∃ m, Path (InBox L c) X Y m ∧ m + p ≤ full X Y / 2 := by
  obtain ⟨R, B, res, parts⟩ := hp.1
  obtain ⟨U, px, py, apart⟩ := res.background
  obtain ⟨V, lower, left, right⟩ := expose hx hy px py apart
  obtain ⟨m, path, bound⟩ := blocks one left right apart parts
  refine ⟨m, (lift hL path).reorder hx hy (expose_perm px lower) (expose_perm py lower), ?_⟩
  rw [full_of_apart px py apart]
  omega

end DegreeBox.Upper
