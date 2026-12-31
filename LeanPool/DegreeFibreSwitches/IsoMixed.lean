/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoFinite
public import LeanPool.DegreeFibreSwitches.IsoLimits
public import LeanPool.DegreeFibreSwitches.IsoNoGain

/-!
# Finite paths and unbounded multiplicities

Every path has finite length and hence fits in one sufficiently large
finite replacement of all the infinite widths. The alternating witnesses
survive increasing this replacement bound.
-/

@[expose] public section
namespace DegreeBox
open Parts
variable {n : Nat} {L X Y R B : Graph n} {C : Limits n} {t p : Nat}

private theorem insert_base (l : Clean L) (x : Fits (cap C t) X) :
    InMixed L C (L ++ X) := by
  apply box_mixed (t := t)
  refine ⟨clean_append.mpr ⟨l, x.1⟩, ?_⟩
  intro e
  rw [List.count_append]
  have le := x.2 e
  omega

/-- A common lower multiset has no effect on the residual copies. -/
private theorem remove_base (hp : IsP (L ++ X) (L ++ Y) p) :
    IsP X Y p ∧ full (L ++ X) (L ++ Y) = full X Y := by
  have iff (R B : Graph n) : Residue (L ++ X) (L ++ Y) R B ↔ Residue X Y R B :=
    residue_shift (U := L) (.refl _) (.refl _)
  obtain ⟨R, B, res, parts⟩ := hp.1
  have bare := (iff R B).mp res
  have small : IsP X Y p := by
    refine ⟨⟨R, B, bare, parts⟩, ?_⟩
    rintro q ⟨A, D, r, pieces⟩
    exact hp.2 q ⟨A, D, (iff A D).mpr r, pieces⟩
  exact ⟨small, (hp.size res).2.1.trans (small.size bare).2.1.symm⟩

private theorem compact_formula (l : Clean L) (iso : Isometric (InMixed L C))
    (x : Fits (cap C t) X) (y : Fits (cap C t) Y) (s : Same X Y) :
    ∃ m p, t ≤ m ∧ IsP X Y p ∧ Path (Fits (cap C m)) X Y (full X Y / 2 - p) := by
  obtain ⟨p, hp, h, _⟩ := iso _ _ (insert_base l x) (insert_base l y) (same_append L s)
  obtain ⟨small, eq⟩ := remove_base hp
  obtain ⟨j, hj⟩ := h.1.compact
  refine ⟨j+t, p, by omega, small, ?_⟩
  rw [← eq]
  exact (hj (j+t) (by omega)).down

private theorem mixed_necessary (l : Clean L) (iso : Isometric (InMixed L C)) :
    MixedCriteria C := by
  intro j
  constructor
  · intro a w hole
    have fit := hole.2.2.2.1
    have perm := (fits_perm (alt_perm _)).mpr fit
    have same := closed_same fit.1 hole.2.2.1
    obtain ⟨m, p, le, hp, path⟩ :=
      compact_formula l iso (fits_left perm) (fits_right perm) same
    exact Nat.lt_irrefl _ (Flip.hole_slow (cap_hole hole (by omega) le) hp path)
  · intro a u v split
    have fit := split.2.2.1
    have perm := (fits_perm (alt_perm _)).mpr fit
    have same : Same (evens (walk a u a ++ walk a v a)) (odds (walk a u a ++ walk a v a)) := by
      rw [← walk_split]
      apply closed_same
      · rw [walk_split]
        exact fit.1
      · rw [List.length_append, List.length_cons]
        have hu := split.1
        have hv := split.2.1
        omega
    obtain ⟨m, p, le, _, path⟩ :=
      compact_formula l iso (fits_left perm) (fits_right perm) same
    exact SplitProof.disconnected (cap_split split (by omega) le) path.leaves

private theorem mixed_sufficient (l : Clean L) (good : MixedCriteria C) :
    Isometric (InMixed L C) := by
  intro X Y x y same
  obtain ⟨a, left⟩ := mixed_finite x
  obtain ⟨b, right⟩ := mixed_finite y
  obtain ⟨p, hp, h, unrestricted⟩ := from_free l (good (a+b)).free X Y
    (left _ (by omega)) (right _ (by omega)) same
  exact ⟨p, hp, exact_cost hp h.1.promote, unrestricted⟩

/-- With arbitrary infinite upper bounds, the exact distance formula on all
    fibres is still equivalent to the tests, determined by widths capped at two. -/
theorem mixed_isometry {n : Nat} (L : Graph n) (C : Limits n) (hL : Clean L) :
    (Isometric (InMixed L C) ↔ MixedCriteria C) ∧
    (MixedCriteria C ↔ Criteria (fun e => min (cap C 2 e) 2)) := by
  refine ⟨⟨mixed_necessary hL, mixed_sufficient hL⟩, ?_⟩
  have eq (j : Nat) (e : Edge n) :
      min (cap C (j + 2) e) 2 = min (min (cap C 2 e) 2) 2 := by
    unfold cap
    cases C e <;> simp only [Option.getD] <;> omega
  exact ⟨fun h => change_widths (eq 0) (h 0),
    fun h j => change_widths (fun e => (eq j e).symm) h⟩

end DegreeBox
