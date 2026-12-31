/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Paired cuts and the two kinds of pieces

The vertex marks are read in cyclic order. The count includes the
last-to-first edge. Its parity is proved from the marks themselves.

Only edge uniqueness and avoidance of forbidden pairs are needed from
the simple cycle. The cyclic successor has the same definition as in
SunCycle. Given its incidence hypotheses, labels_injective and avoids
supply the two fields of Admissible. There is no import of that module.

The internal A-piece calculation is separate. Its interface here is a
positive witness of a forbidden pair when the entire cycle lies in A.
-/

@[expose] public section
namespace SunCut

universe u v w z
variable {k : Nat} {E : Type u} {V : Type v}

/-- The edge at position i goes from i to step i. -/
def step (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

/-- The marks at position i and its cyclic successor differ. -/
def Cross (mark : Fin k → Bool) (i : Fin k) : Prop :=
  mark i ≠ mark (step i)

/-- Every position of the cyclic word is marked true. -/
def Inside (mark : Fin k → Bool) : Prop := ∀ i, mark i = true
/-- Every position of the cyclic word is marked false. -/
def Outside (mark : Fin k → Bool) : Prop := ∀ i, mark i = false

/-- Beyond the last index read the opening mark. For k = 0 the default
is immaterial because there are no steps to count. -/
def extendMark (mark : Fin k → Bool) (i : Nat) : Bool :=
  if h : i < k then mark ⟨i,h⟩ else
    if p : 0 < k then mark ⟨0,p⟩ else false

private theorem readHere (mark : Fin k → Bool) (i : Fin k) :
    extendMark mark i.val = mark i := by
  simp [extendMark,i.isLt]

private theorem readNext (mark : Fin k → Bool) (i : Fin k) :
    extendMark mark (i.val + 1) = mark (step i) := by
  have p : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases h : i.val + 1 < k <;> simp [extendMark,step,h,p]

private theorem readEnd (mark : Fin k → Bool) :
    extendMark mark k = extendMark mark 0 := by
  by_cases p : 0 < k <;> simp [extendMark,p]

/-- The indicator of a change between two Boolean marks. -/
def jump (a b : Bool) : Nat := if a = b then 0 else 1

/-- The number of changes in f over the given number of successive steps from index zero. -/
def changes (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => changes f t + jump (f t) (f (t + 1))

private theorem jumpAdd (a b c : Bool) :
    (jump a b + jump b c % 2) % 2 = jump a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem prefixParity (f : Nat → Bool) (t : Nat) :
    changes f t % 2 = jump (f 0) (f t) := by
  induction t with
  | zero => simp [changes,jump]
  | succ t ih =>
    rw [changes,Nat.add_mod,ih]
    exact jumpAdd _ _ _

/-- Number of indices whose two successive marks differ. -/
def cutCount (mark : Fin k → Bool) : Nat := changes (extendMark mark) k

/-- No parity or cut traversal hypothesis is assumed. -/
theorem cutCount_even (mark : Fin k → Bool) : cutCount mark % 2 = 0 := by
  rw [cutCount,prefixParity,readEnd]
  simp [jump]

private theorem unchangedCount (f : Nat → Bool) (t : Nat)
    (same : ∀ i, i < t → f i = f (i + 1)) : changes f t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun i hi => same i (by omega))
    have last := same t (by omega)
    rw [changes,prev,jump,ite_eq_left last]

private theorem atMostOneChange (f : Nat → Bool) (t : Nat)
    (unique : ∀ i j : Nat, i < t → j < t →
      f i ≠ f (i + 1) → f j ≠ f (j + 1) → i = j) : changes f t ≤ 1 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    by_cases last : f t = f (t + 1)
    · rw [changes,jump,ite_eq_left last,Nat.add_zero]
      exact ih (fun i j hi hj => unique i j (by omega) (by omega))
    have prev : changes f t = 0 := by
      apply unchangedCount
      intro i hi
      by_cases h : f i = f (i + 1)
      · exact h
      have bad := unique i t (by omega) (by omega) h last
      omega
    rw [changes,prev,jump,ite_eq_right last]
    exact Nat.le_refl 1

private theorem readConstant (f : Nat → Bool) (t : Nat) (zero : changes f t = 0) :
    ∀ i, i ≤ t → f i = f 0 := by
  induction t with
  | zero =>
    intro i hi
    have e : i = 0 := by omega
    rw [e]
  | succ t ih =>
    rw [changes] at zero
    have prev : changes f t = 0 := by omega
    have last : f t = f (t + 1) := by
      by_cases h : f t = f (t + 1)
      · exact h
      rw [jump,ite_eq_right h] at zero
      omega
    intro i hi
    by_cases before : i ≤ t
    · exact ih prev i before
    have e : i = t + 1 := by omega
    exact (congrArg f e).trans (last.symm.trans (ih prev t (Nat.le_refl t)))

variable {mark : Fin k → Bool}

private theorem pullCross {i : Nat} (hi : i < k)
    (h : extendMark mark i ≠ extendMark mark (i + 1)) : Cross mark ⟨i,hi⟩ := by
  intro eq
  exact h ((readHere mark ⟨i,hi⟩).trans (eq.trans (readNext mark ⟨i,hi⟩).symm))

/-- An even number of crossings supported on at most one index is zero. -/
theorem cutCount_zero_of_unique
    (unique : ∀ i j, Cross mark i → Cross mark j → i = j) :
    cutCount mark = 0 := by
  have bound : cutCount mark ≤ 1 := by
    unfold cutCount
    apply atMostOneChange
    intro i j hi hj a b
    exact congrArg Fin.val (unique _ _ (pullCross hi a) (pullCross hj b))
  have even := cutCount_even mark
  omega

/-- A single possible crossing position cannot separate a cyclic word. -/
theorem constant_of_unique
    (unique : ∀ i j, Cross mark i → Cross mark j → i = j) :
    ∀ i j, mark i = mark j := by
  have zero := cutCount_zero_of_unique unique
  have atStart (i : Fin k) : mark i = extendMark mark 0 :=
    (readHere mark i).symm.trans
      (readConstant (extendMark mark) k zero i.val (Nat.le_of_lt i.isLt))
  exact fun i j => (atStart i).trans (atStart j).symm

private theorem sides (same : ∀ i j, mark i = mark j) : Inside mark ∨ Outside mark := by
  by_cases hit : ∃ i, mark i = true
  · obtain ⟨i,hi⟩ := hit
    exact Or.inl (fun j => (same j i).trans hi)
  right
  intro i
  cases h : mark i with
  | false => rfl
  | true => exact False.elim (hit ⟨i,h⟩)

/-- Edge labels refer to undirected edges. No orientation or symmetry
property of the conflict relation is used. -/
structure Admissible (conf : E → E → Prop) (e : Fin k → E) : Prop where
  /-- Each edge label occurs at most once in the cyclic word. -/
  once : ∀ i j, e i = e j → i = j
  /-- No ordered pair of distinct positions carries conflicting labels. -/
  avoids : ∀ i j, i ≠ j → ¬ conf (e i) (e j)

/-- Some ordered pair of distinct positions carries conflicting labels. -/
def HasPair (conf : E → E → Prop) (e : Fin k → E) : Prop :=
  ∃ i j, i ≠ j ∧ conf (e i) (e j)

/-- A cut can have fewer than two edges. It is enough for all traversed
cut edges to belong to one specified forbidden pair. -/
def PairedBoundary (conf : E → E → Prop) (e : Fin k → E) (mark : Fin k → Bool) : Prop :=
  ∃ a b, conf a b ∧ ∀ i, Cross mark i → e i = a ∨ e i = b

variable {conf : E → E → Prop} {e : Fin k → E}

theorem Admissible.not_pair (ok : Admissible conf e) : ¬ HasPair conf e := by
  rintro ⟨i,j,ne,bad⟩
  exact ok.avoids i j ne bad

/-- Every crossing of a graph cut is among its two permitted boundary
labels. This transfers the graph hypothesis to an ordered cycle. -/
theorem boundary_of_incidence {inc : E → V → Prop} {x : Fin k → V} {side : V → Bool}
    (ends : ∀ i, inc (e i) (x i) ∧ inc (e i) (x (step i)))
    {a b : E} (pair : conf a b)
    (boundary : ∀ l u v, inc l u → inc l v → side u ≠ side v → l = a ∨ l = b) :
    PairedBoundary conf e (fun i => side (x i)) := by
  exact ⟨a,b,pair,fun i h => boundary _ _ _ (ends i).1 (ends i).2 h⟩

theorem paired_constant (ok : Admissible conf e) (cut : PairedBoundary conf e mark) :
    ∀ i j, mark i = mark j := by
  obtain ⟨a,b,pair,ports⟩ := cut
  have opposite (i j : Fin k) (p : e i = a) (q : e j = b) : i = j := by
    apply Classical.byContradiction
    intro ne
    apply ok.avoids i j ne
    rw [p,q]
    exact pair
  apply constant_of_unique
  intro i j ci cj
  rcases ports i ci with ia | ib <;> rcases ports j cj with ja | jb
  · exact ok.once i j (ia.trans ja.symm)
  · exact opposite i j ia jb
  · exact (opposite j i ja ib).symm
  · exact ok.once i j (ib.trans jb.symm)

theorem one_side (ok : Admissible conf e) (cut : PairedBoundary conf e mark) :
    Inside mark ∨ Outside mark :=
  sides (paired_constant ok cut)

/-- The B piece. The two internal A tests are invoked only after the
outer two-edge cut and then the inner two-edge cut have been closed. -/
structure DoublePiece (conf : E → E → Prop) (e : Fin k → E)
    (whole half : Fin k → Bool) : Prop where
  /-- Some ordered conflict pair covers every crossing of the outer cut. -/
  outer : PairedBoundary conf e whole
  /-- If all positions lie in the whole piece, a conflict pair covers every crossing of the half. -/
  inner : Inside whole → PairedBoundary conf e half
  /-- If all positions lie in the whole piece and the half, some distinct pair conflicts. -/
  first : Inside whole → Inside half → HasPair conf e
  /-- If all positions lie in the whole piece and outside the half, some distinct pair conflicts. -/
  second : Inside whole → Outside half → HasPair conf e

theorem avoid_double (ok : Admissible conf e) {whole half : Fin k → Bool}
    (piece : DoublePiece conf e whole half) : Outside whole := by
  rcases one_side ok piece.outer with inside | outside
  · rcases one_side ok (piece.inner inside) with first | second
    · exact False.elim (ok.not_pair (piece.first inside first))
    · exact False.elim (ok.not_pair (piece.second inside second))
  · exact outside

/-- A crossing of the central A piece must meet one of the already
excluded B pieces. The index type can be Fin 3 or a larger family. -/
def ProtectedExits {I : Type w} (center : Fin k → Bool) (blocks : I → Fin k → Bool) : Prop :=
  ∀ i, Cross center i →
    ∃ t, blocks t i = true ∨ blocks t (step i) = true

theorem avoid_center {I : Type w} (ok : Admissible conf e)
    {center : Fin k → Bool} {blocks : I → Fin k → Bool}
    (closed : ∀ t, Outside (blocks t)) (ports : ProtectedExits center blocks)
    (internal : Inside center → HasPair conf e) : Outside center := by
  have no (i : Fin k) (h : Cross center i) : False := by
    obtain ⟨t,hit⟩ := ports i h
    rcases hit with hit | hit
    · have bad := closed t i
      rw [hit] at bad
      cases bad
    · have bad := closed t (step i)
      rw [hit] at bad
      cases bad
  have same := constant_of_unique (mark := center)
    (fun i _ h _ => False.elim (no i h))
  rcases sides same with inside | outside
  · exact False.elim (ok.not_pair (internal inside))
  · exact outside

/-- Three local two-edge cuts suffice to close all three outlets of A. -/
theorem three_exits (ok : Admissible conf e)
    {center : Fin k → Bool} {blocks halves : Fin 3 → Fin k → Bool}
    (pieces : ∀ t, DoublePiece conf e (blocks t) (halves t))
    (ports : ProtectedExits center blocks)
    (internal : Inside center → HasPair conf e) :
    Outside center ∧ ∀ t, Outside (blocks t) := by
  have closed := fun t => avoid_double ok (pieces t)
  exact ⟨avoid_center ok closed ports internal,closed⟩

/-- Global no-entry statement for arbitrarily many B pieces and
additional A pieces. The marks can overlap. The new graph can have
arbitrary edges between the added pieces subject to the boundary data.
The last hypothesis asserts that the old graph is induced. -/
theorem old_support {I : Type w} {J : Type z} (ok : Admissible conf e)
    {old : Fin k → Bool} {blocks halves : I → Fin k → Bool}
    {centers : J → Fin k → Bool} (oldEdge : E → Prop)
    (pieces : ∀ t, DoublePiece conf e (blocks t) (halves t))
    (ports : ∀ j, ProtectedExits (centers j) blocks)
    (internal : ∀ j, Inside (centers j) → HasPair conf e)
    (cover : ∀ i, old i = true ∨ (∃ t, blocks t i = true) ∨ (∃ j, centers j i = true))
    (induced : ∀ i, old i = true → old (step i) = true → oldEdge (e i)) :
    Inside old ∧ ∀ i, oldEdge (e i) := by
  have closed := fun t => avoid_double ok (pieces t)
  have excluded := fun j => avoid_center ok closed (ports j) (internal j)
  have stays : Inside old := by
    intro i
    rcases cover i with h | ⟨t,h⟩ | ⟨j,h⟩
    · exact h
    · have bad := closed t i
      rw [h] at bad
      cases bad
    · have bad := excluded j i
      rw [h] at bad
      cases bad
  exact ⟨stays,fun i => induced i (stays i) (stays (step i))⟩

end SunCut
