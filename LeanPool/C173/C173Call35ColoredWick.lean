/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call17WickSlots
import Init.Data.List.Perm

/-! Literal identity, adjacency and all-ones selections of the Wick recurrence. -/

@[expose] public section
namespace C173.Call35

open C173.Call17 (chooseOne wickFuel wick_matches_moment)
open Lean.Grind

/-- One of the three summands of the dark covariance entry. -/
inductive Color
  | identity | adjacency | free
deriving DecidableEq, Repr

/-- A selected factor: a singleton mean, or a pair with one covariance color. -/
inductive Atom (L : Type)
  | mean (a : L)
  | pair (k : Color) (a b : L)
deriving DecidableEq, Repr

/-- Ordered row of selected factors, with occurrence multiplicity intact. -/
abbrev Row (L : Type) := List (Atom L)

/-- All three literal selections of one pair factor. -/
def pairChoices (a b : L) (r : Row L) : List (Row L) :=
  [Atom.pair .identity a b :: r, Atom.pair .adjacency a b :: r, Atom.pair .free a b :: r]

/-- Expand the frozen first-occurrence recursion without coalescing duplicates.
Two equal labels in different slots are still different occurrences. -/
def coloredRows {L : Type} : Nat → List L → List (Row L)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n+1, a :: as =>
      (coloredRows n as).map (Atom.mean a :: ·) ++
      (chooseOne as).flatMap fun p ↦
        (coloredRows n p.2).flatMap (pairChoices a p.1)

variable {L R : Type} [CommRing R]

/-- Evaluate one selected monomial on its literal factor arrays. -/
def rowValue (μ : L → R) (cov : Color → L → L → R) : Row L → R
  | [] => 1
  | Atom.mean a :: r => μ a * rowValue μ cov r
  | Atom.pair k a b :: r => cov k a b * rowValue μ cov r

/-- Sum the evaluated rows, retaining all multiplicity. -/
def sumRows (v : L → R) (xs : List L) : R := (xs.map v).sum

private theorem sumRows_append (v : L → R) (xs ys : List L) :
    sumRows v (xs ++ ys) = sumRows v xs + sumRows v ys := by
  induction xs with
  | nil => simp only [sumRows, List.nil_append, List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    change v x + sumRows v (xs ++ ys) = v x + sumRows v xs + sumRows v ys
    rw [ih]
    grind

omit [CommRing R] in
private theorem sumRows_map (v : R → S) [CommRing S] (f : L → R) (xs : List L) :
    sumRows v (xs.map f) = sumRows (fun x ↦ v (f x)) xs := by
  simp only [sumRows, List.map_map, Function.comp_def]

private theorem sumRows_flatMap {X Y : Type} (v : Y → R) (f : X → List Y) (xs : List X) :
    sumRows v (xs.flatMap f) = sumRows (fun x ↦ sumRows v (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, sumRows_append, ih]
    rfl

private theorem sumRows_mul (z : R) (v : L → R) (xs : List L) :
    sumRows (fun x ↦ z * v x) xs = z * sumRows v xs := by
  induction xs with
  | nil => simp only [sumRows, List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    change z * v x + sumRows (fun a ↦ z * v a) xs = z * (v x + sumRows v xs)
    rw [ih]
    grind

private theorem sumRows_congr (v w : L → R) (xs : List L)
    (h : ∀ a ∈ xs, v a = w a) : sumRows v xs = sumRows w xs :=
  congrArg List.sum (List.map_congr_left h)

private theorem sumRows_zero (xs : List L) : sumRows (fun _ ↦ (0 : R)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 0 + sumRows (fun _ ↦ (0 : R)) xs = 0
    rw [ih]
    grind

private theorem sumRows_add (f g : L → R) (xs : List L) :
    sumRows (fun a ↦ f a + g a) xs = sumRows f xs + sumRows g xs := by
  induction xs with
  | nil => simp only [sumRows, List.map_nil, List.sum_nil]; grind
  | cons a xs ih =>
    change f a + g a + sumRows (fun a ↦ f a + g a) xs =
      (f a + sumRows f xs) + (g a + sumRows g xs)
    rw [ih]
    grind

/-- Interchange finite sums over literal rows and literal site assignments,
without sorting or deduplicating either input. -/
theorem sumRows_swap {X Y : Type} (f : X → Y → R) (xs : List X) (ys : List Y) :
    sumRows (fun x ↦ sumRows (f x) ys) xs =
      sumRows (fun y ↦ sumRows (fun x ↦ f x y) xs) ys := by
  induction xs with
  | nil =>
    change (0 : R) = sumRows (fun _ ↦ (0 : R)) ys
    exact (sumRows_zero ys).symm
  | cons x xs ih =>
    change sumRows (f x) ys + sumRows (fun x ↦ sumRows (f x) ys) xs =
      sumRows (fun y ↦ f x y + sumRows (fun x ↦ f x y) xs) ys
    rw [ih, sumRows_add]

private theorem pairChoices_value (μ : L → R) (cov : Color → L → L → R)
    (a b : L) (r : Row L) :
    sumRows (rowValue μ cov) (pairChoices a b r) =
      (cov .identity a b + cov .adjacency a b + cov .free a b) * rowValue μ cov r := by
  simp only [sumRows, pairChoices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rowValue]
  grind

/-- Exact colored expansion of the frozen occurrence recurrence, for
arbitrary means and three separate arrays. This is a literal polynomial
identity, not an assumed graph-row expansion. -/
theorem coloredRows_value (μ : L → R) (cov : Color → L → L → R) :
    ∀ n xs, sumRows (rowValue μ cov) (coloredRows n xs) =
      wickFuel μ (fun a b ↦ cov .identity a b + cov .adjacency a b + cov .free a b) n xs := by
  intro n
  induction n with
  | zero =>
    intro xs
    cases xs <;> simp [coloredRows, wickFuel, sumRows, rowValue] <;> grind
  | succ n ih =>
    intro xs
    cases xs with
    | nil => simp [coloredRows, wickFuel, sumRows, rowValue]; grind
    | cons a as =>
      rw [coloredRows, wickFuel, sumRows_append, sumRows_map, sumRows_flatMap]
      have hs : sumRows (fun x ↦ rowValue μ cov (Atom.mean a :: x)) (coloredRows n as) =
          μ a * wickFuel μ (fun a b ↦ cov .identity a b + cov .adjacency a b + cov .free a b)
            n as := by
        simp only [rowValue, sumRows_mul, ih]
      rw [hs]
      congr 1
      apply sumRows_congr
      intro p _
      rw [sumRows_flatMap]
      simp only [pairChoices_value, sumRows_mul, ih]

/-- Connect the literal colored rows to an actual moment functional supplied
with the first-occurrence recurrence, such as the native conditional moments. -/
theorem coloredRows_uses_moment (μ : L → R) (cov : Color → L → L → R)
    (M : List L → R) (h0 : M [] = 1)
    (hstep : ∀ a as, M (a :: as) = μ a * M as +
      ((chooseOne as).map (fun p ↦
        (cov .identity a p.1 + cov .adjacency a p.1 + cov .free a p.1) * M p.2)).sum)
    (xs : List L) :
    sumRows (rowValue μ cov) (coloredRows xs.length xs) = M xs := by
  rw [coloredRows_value]
  exact wick_matches_moment μ (fun a b ↦
    cov .identity a b + cov .adjacency a b + cov .free a b) M h0 hstep _ _ (Nat.le_refl _)

/-- The ordered list of all original endpoints used by a colored row. -/
def usedLabels : Row L → List L
  | [] => []
  | Atom.mean a :: r => a :: usedLabels r
  | Atom.pair _ a b :: r => a :: b :: usedLabels r

private theorem chooseOne_perm (xs : List L) (p : L × List L) (h : p ∈ chooseOne xs) :
    List.Perm (p.1 :: p.2) xs := by
  induction xs generalizing p with
  | nil => simp [chooseOne] at h
  | cons a as ih =>
    simp only [chooseOne, List.mem_cons, List.mem_map] at h
    rcases h with h | ⟨q,hq,he⟩
    · subst p
      exact List.Perm.refl _
    · subst p
      exact (List.Perm.swap a q.1 q.2).trans ((ih q hq).cons a)

/-- Every selected row uses each original occurrence exactly once. In
particular a covariance choice cannot fabricate an extra spatial center. -/
theorem coloredRows_preserve_occurrences {n : Nat} {xs : List L} {r : Row L}
    (hr : r ∈ coloredRows n xs) : List.Perm (usedLabels r) xs := by
  induction n generalizing xs r with
  | zero =>
    cases xs with
    | nil =>
      have he : r = [] := by simpa [coloredRows] using hr
      subst r
      exact List.Perm.refl _
    | cons a as => simp [coloredRows] at hr
  | succ n ih =>
    cases xs with
    | nil =>
      have he : r = [] := by simpa [coloredRows] using hr
      subst r
      exact List.Perm.refl _
    | cons a as =>
      simp only [coloredRows, List.mem_append, List.mem_map, List.mem_flatMap] at hr
      rcases hr with ⟨q,hq,rfl⟩ | ⟨p,hp,q,hq,hr⟩
      · exact (ih hq).cons a
      · have hh := ((ih hq).cons p.1).trans (chooseOne_perm as p hp)
        simp only [pairChoices, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> exact hh.cons a

end C173.Call35
