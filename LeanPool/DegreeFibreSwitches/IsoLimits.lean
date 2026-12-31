/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCriterion

/-!
# Finite bounds for mixed boxes

The replacement bound applies only to infinite widths. A finite path
requires just one bound for all its states. Positive replacement bounds
also preserve the support used in both structural tests.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {L X Y : Graph n} {a : Fin n} {u v w : List (Fin n)}
  {C : Limits n} {m t : Nat}

/-- The total number of copies bounds the use of each unbounded coordinate. -/
theorem mixed_finite (h : InMixed L C X) :
    ∃ j, ∀ m, j ≤ m → InBox L (cap C m) X := by
  refine ⟨X.length, ?_⟩
  intro m hm
  refine ⟨h.1, ?_⟩
  intro e
  refine ⟨(h.2 e).1, ?_⟩
  unfold cap
  cases he : C e with
  | none =>
    have count : X.count e ≤ X.length := by apply List.count_le_length
    change X.count e ≤ L.count e + m
    omega
  | some k => exact (h.2 e).2 k he

/-- Removing the replacement upper bounds preserves all finite bounds. -/
theorem box_mixed (h : InBox L (cap C t) X) : InMixed L C X := by
  refine ⟨h.1, ?_⟩
  intro e
  obtain ⟨lo, hi⟩ := h.2 e
  refine ⟨lo, ?_⟩
  intro k hk
  unfold cap at hi
  rw [hk] at hi
  exact hi

/-- Both subpaths must use the same finite replacement bound. -/
private theorem common_bound {P Q : Nat → Prop}
    (p : ∃ i, ∀ t, i ≤ t → P t) (q : ∃ j, ∀ t, j ≤ t → Q t) :
    ∃ j, ∀ t, j ≤ t → P t ∧ Q t := by
  obtain ⟨i, left⟩ := p
  obtain ⟨j, right⟩ := q
  exact ⟨max i j, fun t ht =>
    ⟨left t (Nat.le_trans (Nat.le_max_left i j) ht),
      right t (Nat.le_trans (Nat.le_max_right i j) ht)⟩⟩

/-- Every finite mixed path works at the same length for all large enough bounds. -/
theorem Path.compact (h : Path (InMixed L C) X Y m) :
    ∃ j, ∀ t, j ≤ t → Path (InBox L (cap C t)) X Y m := by
  induction h with
  | perm x y p =>
    obtain ⟨j, ok⟩ := common_bound (mixed_finite x) (mixed_finite y)
    exact ⟨j, fun t ht => .perm (ok t ht).1 (ok t ht).2 p⟩
  | step x y s =>
    obtain ⟨j, ok⟩ := common_bound (mixed_finite x) (mixed_finite y)
    exact ⟨j, fun t ht => .step (ok t ht).1 (ok t ht).2 s⟩
  | trans _ _ left right =>
    obtain ⟨j, ok⟩ := common_bound left right
    exact ⟨j, fun t ht => .trans (ok t ht).1 (ok t ht).2⟩

/-- A path in a finite replacement box also works in the mixed box. -/
theorem Path.promote (h : Path (InBox L (cap C t)) X Y m) :
    Path (InMixed L C) X Y m := by
  induction h with
  | perm x y p => exact .perm (box_mixed x) (box_mixed y) p
  | step x y s => exact .step (box_mixed x) (box_mixed y) s
  | trans _ _ left right => exact .trans left right

private theorem cap_order (C : Limits n) (e : Edge n) (lo : 0 < t) (le : t ≤ m) :
    cap C t e ≤ cap C m e ∧ (0 < cap C m e → 0 < cap C t e) := by
  unfold cap
  cases C e with
  | none => exact ⟨le, fun _ => lo⟩
  | some k => exact ⟨Nat.le_refl _, id⟩

private theorem cap_fits (h : Fits (cap C t) X) (lo : 0 < t) (le : t ≤ m) :
    Fits (cap C m) X :=
  ⟨h.1, fun e => Nat.le_trans (h.2 e) (cap_order C e lo le).1⟩

/-- Increasing a positive replacement bound adds no chord to a hole. -/
theorem cap_hole (h : Hole (cap C t) a w) (lo : 0 < t) (le : t ≤ m) :
    Hole (cap C m) a w := by
  obtain ⟨nd, long, odd, fits, test⟩ := h
  exact ⟨nd, long, odd, cap_fits fits lo le, fun s hs r hr pos =>
    test s hs r hr ((cap_order C _ lo le).2 pos)⟩

/-- Increasing a positive replacement bound preserves both trails and their separation. -/
theorem cap_split (h : SplitOdd (cap C t) a u v) (lo : 0 < t) (le : t ≤ m) :
    SplitOdd (cap C m) a u v := by
  obtain ⟨hu, hv, fits, sep⟩ := h
  refine ⟨hu, hv, cap_fits fits lo le, ?_⟩
  intro s hs sa r hr ra
  obtain ⟨ne, zero⟩ := sep s hs sa r hr ra
  refine ⟨ne, ?_⟩
  have back := (cap_order C (edge s r) lo le).2
  omega

end DegreeBox
