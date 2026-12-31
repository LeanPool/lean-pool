/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Small

/-!
# The finite core of Lemma 5 in WOW281-v2

A mark at a vertex is either blank, a direct leaf (possibly with other
branches), or a path of length two and no direct leaf. There is no bound
on branch multiplicities. The local checks range over the 27 markings
of one triangle. The argument at the center combines the two sides by
inequalities and keeps track of all possible zero costs.

The matching and the selected set below live on the seven core vertices.
The final interface specifies precisely how the branch extension must
bound the two parameters of the attached graph.
-/

@[expose] public section
namespace TotalDominationError.WOW281.Core

/-- The attachment type at a core vertex, with direct leaves taking precedence. -/
inductive Mark where
  /-- The vertex has neither a direct leaf nor a branch of length two. -/
  | blank
  /-- The vertex has a direct leaf and may have other branches. -/
  | leaf
  /-- The vertex has a branch of length two and no direct leaf. -/
  | path
  deriving DecidableEq

/-- One of the three positions in a triangle of the core. -/
inductive Slot where
  /-- The triangle vertex adjacent to the center. -/
  | tip
  /-- The first of the two triangle vertices away from the center. -/
  | x
  /-- The second of the two triangle vertices away from the center. -/
  | y
  deriving DecidableEq

/-- The attachment marks at the three vertices of one core triangle. -/
structure Triangle where
  /-- The attachment mark at the tip adjacent to the center. -/
  tip : Mark
  /-- The attachment mark at x on the edge opposite the tip. -/
  x : Mark
  /-- The attachment mark at y on the edge opposite the tip. -/
  y : Mark
  deriving DecidableEq

/-- The attachment marks on the center and both triangles of the seven-vertex core. -/
structure Marking where
  /-- The attachment mark at the center z. -/
  z : Mark
  /-- The marked triangle on side a, indexed by false. -/
  a : Triangle
  /-- The marked triangle on side b, indexed by true. -/
  b : Triangle
  deriving DecidableEq

/-- The triangle with all three vertices blank. -/
def bare : Triangle := ⟨.blank, .blank, .blank⟩
/-- The triangle with all three vertices marked for paths of length two. -/
def full : Triangle := ⟨.path, .path, .path⟩
/-- The triangle with a blank tip and a path mark at each other vertex. -/
def wings : Triangle := ⟨.blank, .path, .path⟩

/-- The natural number one for true and zero for false. -/
def flag (b : Bool) : Nat := if b then 1 else 0
/-- The indicator of a direct leaf at the marked vertex. -/
def L (m : Mark) : Nat := if m = .leaf then 1 else 0
/-- The indicator of a path of length two without a direct leaf at this vertex. -/
def F (m : Mark) : Nat := if m = .path then 1 else 0

/-- Read the mark at a specified position of the triangle. -/
def color (t : Triangle) : Slot → Mark
  | .tip => t.tip
  | .x => t.x
  | .y => t.y

/-- The number of triangle vertices with at least one direct leaf. -/
def leaves (t : Triangle) := L t.tip + L t.x + L t.y
/-- The number of triangle vertices with a path mark. -/
def paths (t : Triangle) := F t.tip + F t.x + F t.y
/-- Half the number of triangle vertices without leaf marks, rounded down. -/
def internal (t : Triangle) := (3 - leaves t) / 2

/-- The only extra vertex selected locally can be the tip. -/
def extra (t : Triangle) : Bool :=
  decide (t.tip = .blank ∧ paths t = 0 ∧ leaves t ≤ 1)

/-- Select each nonblank slot and also the tip when the extra selection is needed. -/
def keep (t : Triangle) (i : Slot) : Bool :=
  decide (color t i ≠ .blank ∨ (i = .tip ∧ extra t = true))

/-- Request the center if x and y are blank and the tip lacks a path mark. -/
def needs (t : Triangle) : Bool :=
  decide (t.x = .blank ∧ t.y = .blank ∧ t.tip ≠ .path)

/-- The matching tries the edge opposite the tip first. -/
def free (t : Triangle) : Bool :=
  decide (t.tip ≠ .leaf ∧
    ((t.x ≠ .leaf ∧ t.y ≠ .leaf) ∨ (t.x = .leaf ∧ t.y = .leaf)))

/-- Take 3 per matched edge plus leaf marks and subtract path marks and 3 per extra tip. -/
def surplus (t : Triangle) : Nat :=
  3 * internal t + leaves t - (paths t + 3 * flag (extra t))

/-- The three entries in a row are the cost of extra selections,
the surplus delta and the request for the center to be selected. -/
def table (p l : Nat) (v : Mark) : Nat × Nat × Bool :=
  match p, l with
  | 0, 0 => (1, 0, true)
  | 1, 0 => (0, 2, false)
  | 0, 1 => if v = .leaf then (0, 4, true) else (1, 1, false)
  | 2, 0 => (0, 1, false)
  | 1, 1 => (0, 3, false)
  | 0, 2 => (0, 2, false)
  | 3, 0 => (0, 0, false)
  | 2, 1 => (0, 2, false)
  | 1, 2 => (0, 1, false)
  | 0, 3 => (0, 3, false)
  | _, _ => (0, 0, false)

theorem triangleTable (t : Triangle) :
    paths t + leaves t ≤ 3 ∧
    table (paths t) (leaves t) t.tip = (flag (extra t), surplus t, needs t) ∧
    surplus t + paths t + 3 * flag (extra t) = 3 * internal t + leaves t := by
  cases t with
  | mk v x y => cases v <;> cases x <;> cases y <;> decide

theorem triangleCases (t : Triangle) :
    (surplus t = 0 → (t = bare ∨ t = full) ∧ free t = true ∧ keep t .tip = true) ∧
    (keep t .tip = false → surplus t = 1 → t = wings ∧ free t = true) ∧
    (needs t = true → keep t .tip = true ∧ (t = bare ∨ 4 ≤ surplus t)) := by
  cases t with
  | mk v x y => cases v <;> cases x <;> cases y <;> decide

theorem notFree {t : Triangle} (h : ¬ free t = true) : 1 ≤ surplus t := by
  by_cases he : surplus t = 0
  · exact False.elim (h ((triangleCases t).1 he).2.1)
  · omega

theorem skipped {t : Triangle} (h : keep t .tip = false) : 1 ≤ surplus t := by
  by_cases he : surplus t = 0
  · have ht := ((triangleCases t).1 he).2.2
    rw [h] at ht
    cases ht
  · omega

theorem skippedNotFree {t : Triangle} (h : keep t .tip = false)
    (hf : ¬ free t = true) : 2 ≤ surplus t := by
  have hpos := skipped h
  by_cases he : surplus t = 1
  · exact False.elim (hf ((triangleCases t).2.1 h he).2)
  · omega

theorem needNotFree {t : Triangle} (h : needs t = true)
    (hf : ¬ free t = true) : 4 ≤ surplus t := by
  rcases ((triangleCases t).2.2 h).2 with he | he
  · subst t
    exact False.elim (hf (by decide))
  · exact he

/-! ## Completing the selections and matching at z -/

/-- At least one triangle requests that the center be selected. -/
abbrev Asked (a b : Triangle) := needs a = true ∨ needs b = true
/-- Neither triangle selects its tip in the local step. -/
abbrev Missing (a b : Triangle) := keep a .tip = false ∧ keep b .tip = false
/-- At least one triangle leaves its tip available for matching to the center. -/
abbrev Available (a b : Triangle) := free a = true ∨ free b = true

/-- Count one extra selection for a blank center if either triangle requests it. -/
def extraZ (z : Mark) (a b : Triangle) : Nat :=
  if z = .blank ∧ Asked a b then 1 else 0

/-- Count one extra tip on side a if neither tip was kept and z has no path mark. -/
def extraA (z : Mark) (a b : Triangle) : Nat :=
  if z ≠ .path ∧ Missing a b then 1 else 0

/-- Count one center edge if a tip is free and the center has no leaf mark. -/
def bonus (z : Mark) (a b : Triangle) : Nat :=
  if z ≠ .leaf ∧ Available a b then 1 else 0

/-- The equality markings, with both orientations of case II. -/
abbrev Forms (z : Mark) (a b : Triangle) : Prop :=
  (z = .blank ∧ ((a = bare ∧ b = bare) ∨ (a = full ∧ b = bare) ∨
    (a = bare ∧ b = full))) ∨
  (z = .leaf ∧ a = wings ∧ b = wings)

theorem askedVisible {a b : Triangle} (h : Asked a b) : ¬ Missing a b := by
  intro hm
  rcases h with h | h
  · have he := ((triangleCases a).2.2 h).1
    rw [hm.1] at he
    cases he
  · have he := ((triangleCases b).2.2 h).1
    rw [hm.2] at he
    cases he

theorem neitherFree {a b : Triangle} (h : ¬ Available a b) :
    ¬ free a = true ∧ ¬ free b = true :=
  ⟨fun ha => h (.inl ha), fun hb => h (.inr hb)⟩

theorem zeroAsked {a b : Triangle} (h : Asked a b) (ha : surplus a = 0)
    (hb : surplus b = 0) : Forms .blank a b := by
  rcases ((triangleCases a).1 ha).1 with rfl | rfl <;>
    rcases ((triangleCases b).1 hb).1 with rfl | rfl
  · exact .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact .inl ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩
  · exact .inl ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact False.elim ((show ¬ Asked full full by decide) h)

theorem centerCost (z : Mark) (a b : Triangle) :
    F z + 3 * (extraZ z a b + extraA z a b) ≤
      surplus a + surplus b + L z + 3 * bonus z a b ∧
    (F z + 3 * (extraZ z a b + extraA z a b) =
      surplus a + surplus b + L z + 3 * bonus z a b → Forms z a b) := by
  cases z with
  | path =>
    have hz : extraZ .path a b = 0 := by simp [extraZ]
    have ha : extraA .path a b = 0 := by simp [extraA]
    rw [hz, ha, show F .path = 1 by decide, show L .path = 0 by decide]
    by_cases hf : Available a b
    · have hb : bonus .path a b = 1 := ite_eq_left ⟨by decide, hf⟩
      rw [hb]
      exact ⟨by omega, fun h => False.elim (by omega)⟩
    · have h₁ := notFree (neitherFree hf).1
      have h₂ := notFree (neitherFree hf).2
      exact ⟨by omega, fun h => False.elim (by omega)⟩
  | leaf =>
    have hz : extraZ .leaf a b = 0 := by simp [extraZ]
    have hb : bonus .leaf a b = 0 := by simp [bonus]
    rw [hz, hb, show F .leaf = 0 by decide, show L .leaf = 1 by decide]
    by_cases hm : Missing a b
    · have ha : extraA .leaf a b = 1 := ite_eq_left ⟨by decide, hm⟩
      have h₁ := skipped hm.1
      have h₂ := skipped hm.2
      rw [ha]
      refine ⟨by omega, ?_⟩
      intro he
      exact .inr ⟨rfl, ((triangleCases a).2.1 hm.1 (by omega)).1,
        ((triangleCases b).2.1 hm.2 (by omega)).1⟩
    · have ha : extraA .leaf a b = 0 := ite_eq_right (fun h => hm h.2)
      rw [ha]
      exact ⟨by omega, fun h => False.elim (by omega)⟩
  | blank =>
    rw [show F .blank = 0 by decide, show L .blank = 0 by decide]
    by_cases hr : Asked a b
    · have hz : extraZ .blank a b = 1 := ite_eq_left ⟨rfl, hr⟩
      have ha : extraA .blank a b = 0 := ite_eq_right (fun h => askedVisible hr h.2)
      rw [hz, ha]
      by_cases hf : Available a b
      · have hb : bonus .blank a b = 1 := ite_eq_left ⟨by decide, hf⟩
        rw [hb]
        exact ⟨by omega, fun he => zeroAsked hr (by omega) (by omega)⟩
      · have hd : 4 ≤ surplus a + surplus b := by
          rcases hr with hr | hr
          · have := needNotFree hr (neitherFree hf).1
            omega
          · have := needNotFree hr (neitherFree hf).2
            omega
        exact ⟨by omega, fun h => False.elim (by omega)⟩
    · have hz : extraZ .blank a b = 0 := ite_eq_right (fun h => hr h.2)
      rw [hz]
      by_cases hm : Missing a b
      · have ha : extraA .blank a b = 1 := ite_eq_left ⟨by decide, hm⟩
        rw [ha]
        by_cases hf : Available a b
        · have hb : bonus .blank a b = 1 := ite_eq_left ⟨by decide, hf⟩
          have := skipped hm.1
          rw [hb]
          exact ⟨by omega, fun h => False.elim (by omega)⟩
        · have h₁ := skippedNotFree hm.1 (neitherFree hf).1
          have h₂ := skippedNotFree hm.2 (neitherFree hf).2
          exact ⟨by omega, fun h => False.elim (by omega)⟩
      · have ha : extraA .blank a b = 0 := ite_eq_right (fun h => hm h.2)
        rw [ha]
        by_cases hf : Available a b
        · have hb : bonus .blank a b = 1 := ite_eq_left ⟨by decide, hf⟩
          rw [hb]
          exact ⟨by omega, fun h => False.elim (by omega)⟩
        · have := notFree (neitherFree hf).1
          exact ⟨by omega, fun h => False.elim (by omega)⟩

/-- The number of core vertices bearing a direct leaf, regardless of multiplicity. -/
def leafCount (g : Marking) := L g.z + leaves g.a + leaves g.b
/-- The number of core vertices bearing a path mark, counted once per vertex. -/
def pathCount (g : Marking) := F g.z + paths g.a + paths g.b
/-- The number of selected core vertices beyond those with nonblank marks. -/
def additions (g : Marking) := flag (extra g.a) + flag (extra g.b) +
  extraZ g.z g.a g.b + extraA g.z g.a g.b
/-- The size of the two internal matchings plus any matched edge at the center. -/
def edgeCount (g : Marking) := internal g.a + internal g.b + bonus g.z g.a g.b

theorem cost (g : Marking) :
    pathCount g + 3*additions g ≤ 3*edgeCount g + leafCount g ∧
    (pathCount g + 3*additions g = 3*edgeCount g + leafCount g →
      Forms g.z g.a g.b) := by
  have ha := (triangleTable g.a).2.2
  have hb := (triangleTable g.b).2.2
  obtain ⟨hc, he⟩ := centerCost g.z g.a g.b
  unfold pathCount leafCount additions edgeCount
  exact ⟨by omega, fun h => he (by omega)⟩

/-- This equivalence concerns the cost of the explicit core plan.
The extension to the whole graph still needs the attachment bounds. -/
theorem zeroCostIff (g : Marking) :
    pathCount g + 3*additions g = 3*edgeCount g + leafCount g ↔ Forms g.z g.a g.b := by
  refine ⟨(cost g).2, ?_⟩
  cases g with
  | mk z a b =>
    intro h
    change Forms z a b at h
    rcases h with ⟨rfl, ha⟩ | ⟨rfl, rfl, rfl⟩
    · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · decide

/-! ## Explicit matching on the seven vertices -/

/-- A vertex of the seven-vertex core, either the center or a slot on one side. -/
inductive Root where
  /-- The center vertex joining the two triangle tips. -/
  | z
  /-- The vertex in slot i on side s of the core. -/
  | side (s : Bool) (i : Slot)
  deriving DecidableEq

/-- All seven core vertices in order, starting at the center and then sides a and b. -/
def roots : List Root :=
  [.z, .side false .tip, .side false .x, .side false .y,
       .side true .tip, .side true .x, .side true .y]

theorem enum_nodup : roots.Nodup := by decide

theorem enum_cover (v : Root) : v ∈ roots := by
  cases v with
  | z => decide
  | side s i => cases s <;> cases i <;> decide

/-- Choose triangle a for false and triangle b for true. -/
def sideOf (g : Marking) : Bool → Triangle
  | false => g.a
  | true => g.b

/-- Read the attachment mark at a specified core vertex. -/
def tag (g : Marking) : Root → Mark
  | .z => g.z
  | .side s i => color (sideOf g s) i

/-- Test adjacency within either triangle or between the center and a tip. -/
def link : Root → Root → Bool
  | .z, .z => false
  | .z, .side _ i => decide (i = .tip)
  | .side _ i, .z => decide (i = .tip)
  | .side s i, .side r j => decide (s = r ∧ i ≠ j)

/-- Two core vertices are adjacent along a triangle edge or a center-to-tip edge. -/
def adj (u v : Root) : Prop := link u v = true

/-- Choose one edge avoiding leaf marks if possible, preferring the edge opposite the tip. -/
def inner (s : Bool) (t : Triangle) : List (Root × Root) :=
  if t.x ≠ .leaf ∧ t.y ≠ .leaf then [(.side s .x, .side s .y)]
  else if t.tip ≠ .leaf ∧ t.x ≠ .leaf then [(.side s .tip, .side s .x)]
  else if t.tip ≠ .leaf ∧ t.y ≠ .leaf then [(.side s .tip, .side s .y)]
  else []

/-- Test membership in the given triangle at a position without a leaf mark. -/
def onSide (s : Bool) (t : Triangle) : Root → Bool
  | .z => false
  | .side r i => decide (r = s ∧ color t i ≠ .leaf)

theorem innerCheck (s : Bool) (t : Triangle) :
    (inner s t).length = internal t ∧
    (endpoints (inner s t)).Nodup ∧
    (inner s t).all (fun e => link e.1 e.2) = true ∧
    (endpoints (inner s t)).all (onSide s t) = true ∧
    (free t = true → t.tip ≠ .leaf ∧ Root.side s .tip ∉ endpoints (inner s t)) := by
  cases t with
  | mk v x y => cases s <;> cases v <;> cases x <;> cases y <;> decide

theorem innerEnd {v : Root} {s : Bool} {t : Triangle}
    (h : v ∈ endpoints (inner s t)) : ∃ i, v = .side s i ∧ color t i ≠ .leaf := by
  have ho := List.all_eq_true.mp (innerCheck s t).2.2.2.1 v h
  cases v with
  | z => cases ho
  | side r i =>
    change decide (r = s ∧ color t i ≠ .leaf) = true at ho
    obtain ⟨he, hi⟩ := of_decide_eq_true ho
    subst r
    exact ⟨i, rfl, hi⟩

theorem endpointsAppend (E T : List (Root × Root)) :
    endpoints (E ++ T) = endpoints E ++ endpoints T := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change e.1 :: e.2 :: endpoints (E ++ T) = e.1 :: e.2 :: (endpoints E ++ endpoints T)
    rw [ih]

/-- Concatenate the two internal triangle matchings. -/
def both (g : Marking) := inner false g.a ++ inner true g.b

/-- The listed edges form a core matching avoiding all vertices with a leaf mark. -/
def Allowed (g : Marking) (E : List (Root × Root)) : Prop :=
  matching adj E ∧ ∀ v, v ∈ endpoints E → tag g v ≠ .leaf

theorem bothSafe (g : Marking) : Allowed g (both g) := by
  have ha := innerCheck false g.a
  have hb := innerCheck true g.b
  unfold both
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact List.all_eq_true.mp ha.2.2.1 e h
    · exact List.all_eq_true.mp hb.2.2.1 e h
  · rw [endpointsAppend]
    refine List.nodup_append.mpr ⟨ha.2.1, hb.2.1, ?_⟩
    intro x hx y hy he
    obtain ⟨i, hi, _⟩ := innerEnd hx
    obtain ⟨j, hj, _⟩ := innerEnd hy
    rw [hi, hj] at he
    cases he
  · intro v hv
    rw [endpointsAppend] at hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨i, he, hi⟩ := innerEnd h
      subst v
      exact hi
    · obtain ⟨i, he, hi⟩ := innerEnd h
      subst v
      exact hi

theorem centerFree (g : Marking) : Root.z ∉ endpoints (both g) := by
  intro h
  rw [both, endpointsAppend] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, he, _⟩ := innerEnd h
    cases he
  · obtain ⟨_, he, _⟩ := innerEnd h
    cases he

theorem tipFree (g : Marking) (s : Bool) (h : free (sideOf g s) = true) :
    tag g (.side s .tip) ≠ .leaf ∧ Root.side s .tip ∉ endpoints (both g) := by
  have hlocal := (innerCheck s (sideOf g s)).2.2.2.2 h
  refine ⟨hlocal.1, ?_⟩
  intro he
  rw [both, endpointsAppend] at he
  cases s
  · rcases List.mem_append.mp he with hm | hm
    · exact hlocal.2 hm
    · obtain ⟨_, hbad, _⟩ := innerEnd hm
      cases hbad
  · rcases List.mem_append.mp he with hm | hm
    · obtain ⟨_, hbad, _⟩ := innerEnd hm
      cases hbad
    · exact hlocal.2 hm

/-- Choose side a if its tip is free and side b otherwise. -/
def pick (a : Triangle) : Bool := !(free a)

theorem pickFree (g : Marking) (h : Available g.a g.b) :
    free (sideOf g (pick g.a)) = true := by
  cases ha : free g.a with
  | false =>
    have hb := h.resolve_left (fun ht => by rw [ha] at ht; cases ht)
    rw [pick, ha]
    exact hb
  | true =>
    rw [pick, ha]
    exact ha

/-- Use both inner matchings and match z to a free tip if possible and z has no leaf mark. -/
def chosenEdges (g : Marking) : List (Root × Root) :=
  if g.z ≠ .leaf ∧ Available g.a g.b then
    (.z, .side (pick g.a) .tip) :: both g
  else both g

theorem edgesSafe (g : Marking) : Allowed g (chosenEdges g) := by
  have hbase := bothSafe g
  unfold chosenEdges
  split
  next h =>
    have ht := tipFree g (pick g.a) (pickFree g h.2)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        rfl
      · exact hbase.1.1 e he
    · change (Root.z :: Root.side (pick g.a) .tip :: endpoints (both g)).Nodup
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨ht.2, hbase.1.2⟩⟩
      intro hm
      rcases List.mem_cons.mp hm with he | he
      · cases he
      · exact centerFree g he
    · intro v hv
      change v ∈ Root.z :: Root.side (pick g.a) .tip :: endpoints (both g) at hv
      rcases List.mem_cons.mp hv with he | he
      · subst v
        exact h.1
      · rcases List.mem_cons.mp he with he | he
        · subst v
          exact ht.1
        · exact hbase.2 v he
  next => exact hbase

theorem edgesLength (g : Marking) : (chosenEdges g).length = edgeCount g := by
  have hlen : (both g).length = internal g.a + internal g.b := by
    rw [both, List.length_append, (innerCheck false g.a).1, (innerCheck true g.b).1]
  by_cases h : g.z ≠ .leaf ∧ Available g.a g.b
  · simp only [chosenEdges, edgeCount, bonus, ite_eq_left h, List.length_cons, hlen]
  · simp only [chosenEdges, edgeCount, bonus, ite_eq_right h, hlen, Nat.add_zero]

/-! ## The core vertices selected for total domination -/

/-- Select a slot if it was kept locally or if it is the tip and d equals one. -/
def chooseSlot (t : Triangle) (d : Nat) (i : Slot) : Bool :=
  decide (keep t i = true ∨ (d = 1 ∧ i = .tip))

/-- Test membership in the core selection after accounting for the center and both tips. -/
def selected (g : Marking) : Root → Bool
  | .z => decide (g.z ≠ .blank ∨ Asked g.a g.b)
  | .side false i => chooseSlot g.a (extraA g.z g.a g.b) i
  | .side true i => chooseSlot g.b 0 i

theorem keepsLocal (g : Marking) (s : Bool) (i : Slot)
    (h : keep (sideOf g s) i = true) : selected g (.side s i) = true := by
  cases s
  · change keep g.a i = true at h
    simp [selected, chooseSlot, h]
  · change keep g.b i = true at h
    simp [selected, chooseSlot, h]

theorem keepsMarks (g : Marking) (v : Root) (h : tag g v ≠ .blank) :
    selected g v = true := by
  cases v with
  | z =>
    change g.z ≠ .blank at h
    simp [selected, h]
  | side s i =>
    change color (sideOf g s) i ≠ .blank at h
    exact keepsLocal g s i (by simp [keep, h])

/-- Except for path roots, a vertex already sees a local selection,
or it is a tip requesting z. -/
theorem sideCover (t : Triangle) (i : Slot) :
    color t i = .path ∨ (i = .tip ∧ needs t = true) ∨
    (i ≠ .tip ∧ keep t .tip = true) ∨ (i ≠ .x ∧ keep t .x = true) ∨
    (i ≠ .y ∧ keep t .y = true) := by
  cases t with
  | mk v x y => cases v <;> cases x <;> cases y <;> cases i <;> decide

theorem selectTip (g : Marking) (hz : g.z ≠ .path) :
    ∃ w, selected g w = true ∧ adj .z w := by
  cases ha : keep g.a .tip with
  | true => exact ⟨.side false .tip, keepsLocal g false .tip ha, rfl⟩
  | false =>
    cases hb : keep g.b .tip with
    | true => exact ⟨.side true .tip, keepsLocal g true .tip hb, rfl⟩
    | false =>
      have hd : extraA g.z g.a g.b = 1 := ite_eq_left ⟨hz, ha, hb⟩
      exact ⟨.side false .tip, by simp [selected, chooseSlot, hd], rfl⟩

theorem coversCore (g : Marking) (v : Root) (hv : tag g v ≠ .path) :
    ∃ w, selected g w = true ∧ adj v w := by
  cases v with
  | z => exact selectTip g hv
  | side s i =>
    rcases sideCover (sideOf g s) i with hp | ⟨he, hn⟩ | ⟨he, hk⟩ |
      ⟨he, hk⟩ | ⟨he, hk⟩
    · exact False.elim (hv hp)
    · subst i
      have hr : Asked g.a g.b := by
        cases s
        · exact .inl hn
        · exact .inr hn
      exact ⟨.z, by simp [selected, hr], rfl⟩
    · exact ⟨.side s .tip, keepsLocal g s .tip hk, by simp [adj, link, he]⟩
    · exact ⟨.side s .x, keepsLocal g s .x hk, by simp [adj, link, he]⟩
    · exact ⟨.side s .y, keepsLocal g s .y hk, by simp [adj, link, he]⟩

theorem gateFlag (b : Bool) : gate (b = true) 1 = flag b := by
  cases b <;> simp [flag, gate]

/-- Count the selected slots of one triangle after applying the tip rule for d. -/
def slotsTotal (t : Triangle) (d : Nat) : Nat :=
  flag (chooseSlot t d .tip) + flag (chooseSlot t d .x) + flag (chooseSlot t d .y)

theorem slotsCount (t : Triangle) :
    slotsTotal t 0 = leaves t + paths t + flag (extra t) ∧
    (keep t .tip = false → slotsTotal t 1 = leaves t + paths t + flag (extra t) + 1) := by
  cases t with
  | mk v x y => cases v <;> cases x <;> cases y <;> decide

theorem leftCount (g : Marking) :
    slotsTotal g.a (extraA g.z g.a g.b) =
      leaves g.a + paths g.a + flag (extra g.a) + extraA g.z g.a g.b := by
  by_cases h : g.z ≠ .path ∧ Missing g.a g.b
  · have hd : extraA g.z g.a g.b = 1 := ite_eq_left h
    rw [hd]
    exact (slotsCount g.a).2 h.2.1
  · have hd : extraA g.z g.a g.b = 0 := ite_eq_right h
    rw [hd]
    exact (slotsCount g.a).1

theorem centerCount (g : Marking) :
    flag (selected g .z) = L g.z + F g.z + extraZ g.z g.a g.b := by
  cases g with
  | mk z a b =>
    cases z <;> by_cases h : Asked a b <;> simp [selected, flag, L, F, extraZ, h]

theorem selectedSize (g : Marking) :
    sz roots (fun v => selected g v = true) = leafCount g + pathCount g + additions g := by
  have hc : sz roots (fun v => selected g v = true) =
      flag (selected g .z) + slotsTotal g.a (extraA g.z g.a g.b) + slotsTotal g.b 0 := by
    simp only [roots, sz, tot_cons, tot_nil, gateFlag, selected, slotsTotal]
    omega
  rw [hc, centerCount, leftCount, (slotsCount g.b).1]
  unfold leafCount pathCount additions
  omega

theorem leafSize (g : Marking) : sz roots (fun v => tag g v = .leaf) = leafCount g := by
  have h : ∀ m : Mark, gate (m = .leaf) 1 = L m := by
    intro m
    cases m <;> simp [gate, L]
  simp only [roots, sz, tot_cons, tot_nil, h, tag, sideOf, color, leafCount, leaves]
  omega

theorem pathSize (g : Marking) : sz roots (fun v => tag g v = .path) = pathCount g := by
  have h : ∀ m : Mark, gate (m = .path) 1 = F m := by
    intro m
    cases m <;> simp [gate, F]
  simp only [roots, sz, tot_cons, tot_nil, h, tag, sideOf, color, pathCount, paths]
  omega

/-! ## Extension interface

Use the edges above, one leaf edge at each leaf root, and the terminal
edges of all t paths. Extend the selected set by all t middle vertices.
The two resulting bounds refer to the same marking. -/

/-- The matching, coverage and size constraints on a plan for the seven core vertices. -/
structure Plan (g : Marking) (E : List (Root × Root)) (S : Root → Prop) : Prop where
  /-- The listed edges form a matching under core adjacency. -/
  valid : matching adj E
  /-- No endpoint of a matching edge bears a leaf mark. -/
  avoids : ∀ v, v ∈ endpoints E → tag g v ≠ .leaf
  /-- Every core vertex with a nonblank mark belongs to the selected set. -/
  includes : ∀ v, tag g v ≠ .blank → S v
  /-- Every core vertex without a path mark has a selected neighbor in the core. -/
  dominates : ∀ v, tag g v ≠ .path → ∃ w, S w ∧ adj v w
  /-- The matching has the edge count prescribed by the marking. -/
  edges : E.length = edgeCount g
  /-- The selected size is the sum of leaf marks, path marks and extra selections. -/
  card : sz roots S = leafCount g + pathCount g + additions g

theorem explicitPlan (g : Marking) :
    Plan g (chosenEdges g) (fun v => selected g v = true) :=
  ⟨(edgesSafe g).1, (edgesSafe g).2, keepsMarks g, coversCore g,
    edgesLength g, selectedSize g⟩

/-- Numeric outputs for each possible equality marking. The output
includes the actual parameters, conditional on equality of D. -/
def EqualityRows (s t gamma mu : Nat) : Prop :=
  (s = 0 ∧ t = 0 ∧ gamma = 3 ∧ mu = 3) ∨
  (s = 0 ∧ t = 3 ∧ gamma = 8 ∧ mu = 6) ∨
  (s = 1 ∧ t = 4 ∧ gamma = 10 ∧ mu = 7)

theorem formRows (g : Marking) (h : Forms g.z g.a g.b) :
    EqualityRows (leafCount g) (pathCount g)
      (pathCount g + leafCount g + pathCount g + additions g)
      (pathCount g + leafCount g + edgeCount g) := by
  cases g with
  | mk z a b =>
    change Forms z a b at h
    rcases h with ⟨rfl, ha⟩ | ⟨rfl, rfl, rfl⟩
    · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        unfold EqualityRows <;> decide
    · unfold EqualityRows
      decide

theorem attachedCost (g : Marking) (s t gamma mu : Nat)
    (hl : leafCount g ≤ s) (hf : pathCount g ≤ t)
    (hm : t + leafCount g + (chosenEdges g).length ≤ mu)
    (hg : gamma ≤ t + sz roots (fun v => selected g v = true)) :
    7 ≤ Arithmetic.deficit (7+s+2*t) gamma mu ∧
    (Arithmetic.deficit (7+s+2*t) gamma mu = 7 →
      s = leafCount g ∧ t = pathCount g ∧ Forms g.z g.a g.b ∧
      EqualityRows s t gamma mu) := by
  rw [edgesLength] at hm
  rw [selectedSize] at hg
  have hg' : gamma ≤ t + leafCount g + pathCount g + additions g := by omega
  obtain ⟨hb, he⟩ := Arithmetic.coreCost s t (leafCount g) (pathCount g)
    (edgeCount g) (additions g) gamma mu hl hf hm hg' (cost g).1
  refine ⟨hb, ?_⟩
  intro hd
  obtain ⟨hs, ht, hzero, hmu, hgamma⟩ := he hd
  have hp := (cost g).2 hzero
  refine ⟨hs, ht, hp, ?_⟩
  rw [hgamma, hmu, hs, ht]
  exact formRows g hp

theorem extendPlan (g : Marking) (s t gamma mu : Nat)
    (hl : leafCount g ≤ s) (hf : pathCount g ≤ t)
    (extend : ∀ E S, Plan g E S →
      t + leafCount g + E.length ≤ mu ∧ gamma ≤ t + sz roots S) :
    7 ≤ Arithmetic.deficit (7+s+2*t) gamma mu ∧
    (Arithmetic.deficit (7+s+2*t) gamma mu = 7 →
      s = leafCount g ∧ t = pathCount g ∧ Forms g.z g.a g.b ∧
      EqualityRows s t gamma mu) := by
  obtain ⟨hm, hg⟩ := extend _ _ (explicitPlan g)
  exact attachedCost g s t gamma mu hl hf hm hg

/-! ## Extracting the seven named vertices from a graph

The embedding only preserves edges in the forward direction. Extra
edges are allowed. Its injectivity transports the explicit matching
to the original vertex type.
-/

variable {V : Type} {K : List V} {A : V → V → Prop}

/-- Place x at the tip and y and w in the two remaining slots in that order. -/
def three (x y w : V) : Slot → V
  | .tip => x
  | .x => y
  | .y => w

theorem throughTip (hn : K.Nodup) (hc : ∀ x, x ∈ K)
    {S : V → Prop} (hS : Small.LargeClique K A S)
    {x : V} (hx : S x) :
    ∃ f : Slot → V, f .tip = x ∧ (∀ i, S (f i)) ∧
      (∀ i j, f i = f j → i = j) ∧ (∀ i j, i ≠ j → A (f i) (f j)) := by
  have hbig := hS.2
  have hy : ∃ y, S y ∧ y ≠ x := by
    apply Classical.byContradiction
    intro hno
    have h := sz_mono K (P := S) (Q := fun y => y = x)
      (fun y hsy => Classical.byContradiction (fun he => hno ⟨y, hsy, he⟩))
    rw [sz_singleton K hn hc x] at h
    omega
  obtain ⟨y, hsy, hyx⟩ := hy
  have hw : ∃ w, S w ∧ w ≠ x ∧ w ≠ y := by
    apply Classical.byContradiction
    intro hno
    have hsub : ∀ w, S w → w = x ∨ w = y := by
      intro w hsw
      by_cases he : w = x
      · exact .inl he
      · exact .inr (Classical.byContradiction (fun h => hno ⟨w, hsw, he, h⟩))
    have h := sz_mono K (P := S) (Q := fun w => w = x ∨ w = y) hsub
    rw [sz_pairPoints K hn hc (Ne.symm hyx)] at h
    omega
  obtain ⟨w, hsw, hwx, hwy⟩ := hw
  have hmem : ∀ i, S (three x y w i) := by
    intro i
    cases i with
    | tip => exact hx
    | x => exact hsy
    | y => exact hsw
  have hinj : ∀ i j, three x y w i = three x y w j → i = j := by
    intro i j
    cases i <;> cases j <;>
      simp [three, hyx, hwx, hwy, Ne.symm hyx, Ne.symm hwx, Ne.symm hwy]
  refine ⟨three x y w, rfl, hmem, hinj, ?_⟩
  intro i j hij
  apply Classical.byContradiction
  intro hno
  exact hS.1 _ _ (hmem i) (hmem j) ⟨fun e => hij (hinj i j e), hno⟩

/-- Map the center to z and each side vertex to its prescribed slot image. -/
def assemble (z : V) (t : Bool → Slot → V) : Root → V
  | .z => z
  | .side s i => t s i

theorem joinedCore (hn : K.Nodup) (hc : ∀ x, x ∈ K)
    (hs : ∀ x y, A x y → A y x) {z : V} {S T : V → Prop}
    (H : Small.JoinedPair K A z S T) :
    ∃ f : Root → V, f .z = z ∧ (∀ x y, f x = f y → x = y) ∧
      (∀ x y, adj x y → A (f x) (f y)) := by
  obtain ⟨a, ha, hza⟩ := H.touchesLeft
  obtain ⟨b, hb, hzb⟩ := H.touchesRight
  obtain ⟨p, hpa, hp, hpi, hpe⟩ := throughTip hn hc H.pair.left ha
  obtain ⟨q, hqb, hq, hqi, hqe⟩ := throughTip hn hc H.pair.right hb
  let t := fun (s : Bool) (i : Slot) => if s then q i else p i
  have hout : ∀ s i, t s i ≠ z := by
    intro s i he
    cases s
    · change p i = z at he
      exact H.outLeft (he ▸ hp i)
    · change q i = z at he
      exact H.outRight (he ▸ hq i)
  have htip : ∀ s, A z (t s .tip) := by
    intro s
    cases s
    · change A z (p .tip)
      rw [hpa]
      exact hza
    · change A z (q .tip)
      rw [hqb]
      exact hzb
  have hsep : ∀ i j, p i ≠ q j := by
    intro i j he
    exact H.pair.disjoint (q j) (he ▸ hp i) (hq j)
  refine ⟨assemble z t, rfl, ?_, ?_⟩
  · intro x y he
    cases x with
    | z =>
      cases y with
      | z => rfl
      | side s i => exact False.elim (hout s i he.symm)
    | side s i =>
      cases y with
      | z => exact False.elim (hout s i he)
      | side r j =>
        cases s <;> cases r
        · exact congrArg (Root.side false) (hpi i j he)
        · exact False.elim (hsep i j he)
        · exact False.elim (hsep j i he.symm)
        · exact congrArg (Root.side true) (hqi i j he)
  · intro x y he
    cases x with
    | z =>
      cases y with
      | z => cases he
      | side s i =>
        change decide (i = Slot.tip) = true at he
        have hi := of_decide_eq_true he
        subst i
        exact htip s
    | side s i =>
      cases y with
      | z =>
        change decide (i = Slot.tip) = true at he
        have hi := of_decide_eq_true he
        subst i
        exact hs _ _ (htip s)
      | side r j =>
        change decide (s = r ∧ i ≠ j) = true at he
        obtain ⟨hsr, hij⟩ := of_decide_eq_true he
        subst r
        cases s
        · exact hpe i j hij
        · exact hqe i j hij

/-- Map both endpoints of a core edge by the given vertex map. -/
def sendEdge (f : Root → V) (e : Root × Root) := (f e.1, f e.2)

theorem endpointsMap (f : Root → V) (E : List (Root × Root)) :
    endpoints (E.map (sendEdge f)) = (endpoints E).map f := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change f e.1 :: f e.2 :: endpoints (E.map (sendEdge f)) =
      f e.1 :: f e.2 :: (endpoints E).map f
    rw [ih]

theorem transferEdges (g : Marking) (f : Root → V)
    (hinj : ∀ x y, f x = f y → x = y)
    (hedge : ∀ x y, adj x y → A (f x) (f y)) :
    matching A ((chosenEdges g).map (sendEdge f)) ∧
    ((chosenEdges g).map (sendEdge f)).length = edgeCount g ∧
    (∀ v, v ∈ endpoints ((chosenEdges g).map (sendEdge f)) →
      ∃ u, f u = v ∧ tag g u ≠ .leaf) := by
  have hp := edgesSafe g
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp he
    subst e
    exact hedge u.1 u.2 (hp.1.1 u hu)
  · rw [endpointsMap]
    unfold List.Nodup
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hp.1.2
    intro x y _ _ hne he
    exact hne (hinj x y he)
  · rw [List.length_map, edgesLength]
  · intro v hv
    rw [endpointsMap] at hv
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hv
    exact ⟨u, he, hp.2 u hu⟩

end TotalDominationError.WOW281.Core
