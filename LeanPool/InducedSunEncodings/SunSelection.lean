/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunFormula

/-!
# From indexed bans to disjoint private edges

Each path has its own local coordinates. Coordinate zero and the last
coordinate are junctions. All other vertices belong to that path only.
The incidence rank counts earlier list positions, including repeated bans.
-/

@[expose] public section
namespace SunSelection
open SunFormula

variable {q r : Nat}

/-- A choice of path in a variable, clause or padding segment of the junction ring. -/
inductive Branch (q r : Nat) where
  /-- The path representing value v for variable x. -/
  | varPath (x : Fin q) (v : Bool)
  /-- The path representing the choice of occurrence i in clause j. -/
  | clausePath (j : Fin r) (i : Pos)
  /-- The sole path in padding segment k. -/
  | padding (k : Fin 3)
  deriving DecidableEq

/-- One of the two sides of an ordered ban record. -/
inductive Side where
  /-- The side corresponding to the first branch of a ban record. -/
  | left
  /-- The side corresponding to the second branch of a ban record. -/
  | right
  deriving DecidableEq

/-- Exchange the two sides of a ban record. -/
def other : Side → Side
  | .left => .right
  | .right => .left

/-- The ordered pair of branches that a ban forbids selecting together for formula F. -/
def paths (F : Formula q r) : Ban q r → Branch q r × Branch q r
  | .varBoth x => (.varPath x false, .varPath x true)
  | .clauseBoth j i k => (.clausePath j i, .clausePath j k)
  | .falseAt j i => (.clausePath j i, .varPath (F j i).idx (!(F j i).value))
  | .earlier j i k => (.clausePath j i, .varPath (F j k).idx (F j k).value)

theorem paths_ne (F : Formula q r) (b : Ban q r) (hb : b ∈ bans q r) :
    (paths F b).1 ≠ (paths F b).2 := by
  unfold bans at hb
  rcases List.mem_append.mp hb with hv | hc
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    simp [paths]
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
  unfold clauseBans at hj
  rcases List.mem_append.mp hj with hs | hx
  · obtain ⟨⟨i, k⟩, hik, rfl⟩ := List.mem_map.mp hs
    have hlt := (mem_increasing i k).mp hik
    have hne : i ≠ k := (by decide : ∀ x y : Pos, x < y → x ≠ y) i k hlt
    simp [paths, hne]
  unfold crossBans at hx
  rcases List.mem_append.mp hx with hn | he
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
    simp [paths]
  · obtain ⟨⟨k, i⟩, _, rfl⟩ := List.mem_map.mp he
    simp [paths]

/-- A zero-based ban list index distinguishing records even when their branch pairs agree. -/
abbrev Row (q r : Nat) := Fin (bans q r).length

/-- The ban record at position t in the ordered list. -/
def recordAt (t : Row q r) : Ban q r := (bans q r)[t.val]'t.isLt

theorem record_mem (t : Row q r) : recordAt t ∈ bans q r :=
  List.getElem_mem (l := bans q r) t.isLt

/-- The branch named by the specified side of the ban at position t. -/
def owner (F : Formula q r) (t : Row q r) : Side → Branch q r
  | .left => (paths F (recordAt t)).1
  | .right => (paths F (recordAt t)).2

theorem owners_ne (F : Formula q r) (t : Row q r) (s : Side) :
    owner F t s ≠ owner F t (other s) := by
  have h := paths_ne F _ (record_mem t)
  cases s
  · exact h
  · exact Ne.symm h

/-! ## Compact allocation within each branch -/

/-- Return one if record n names p on either side and zero otherwise, even out of range. -/
def incidence (F : Formula q r) (p : Branch q r) (n : Nat) : Nat :=
  match (bans q r)[n]? with
  | none => 0
  | some b => if (paths F b).1 = p ∨ (paths F b).2 = p then 1 else 0

/-- Count list positions strictly below the given bound whose ban names branch p. -/
def prior (F : Formula q r) (p : Branch q r) : Nat → Nat
  | 0 => 0
  | n + 1 => prior F p n + incidence F p n

theorem prior_succ (F : Formula q r) (p : Branch q r) (n : Nat) :
    prior F p (n + 1) = prior F p n + incidence F p n := by
  rw [prior]

/-- The number of ban records involving branch p, counting each list position separately. -/
def degree (F : Formula q r) (p : Branch q r) : Nat :=
  prior F p (bans q r).length

/-- The number of edges on branch p, twice its count of incident ban records plus one. -/
def pathLength (F : Formula q r) (p : Branch q r) : Nat :=
  2 * degree F p + 1

theorem incidence_owner (F : Formula q r) (t : Row q r) (s : Side) :
    incidence F (owner F t s) t.val = 1 := by
  unfold incidence
  rw [List.getElem?_eq_getElem t.isLt]
  cases s <;> simp [owner, recordAt]

theorem prior_mono (F : Formula q r) (p : Branch q r) {m n : Nat} (h : m ≤ n) :
    prior F p m ≤ prior F p n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    exact Nat.le_of_eq (congrArg (prior F p) hm)
  | succ n ih =>
    by_cases e : m = n + 1
    · exact Nat.le_of_eq (congrArg (prior F p) e)
    have hle := ih (by omega)
    rw [prior_succ]
    omega

theorem prior_strict (F : Formula q r) (t : Row q r) (s : Side)
    {n : Nat} (h : t.val < n) :
    prior F (owner F t s) t.val < prior F (owner F t s) n := by
  have hm := prior_mono F (owner F t s) (show t.val + 1 ≤ n from h)
  rw [prior_succ, incidence_owner] at hm
  exact hm

theorem degree_le (F : Formula q r) (p : Branch q r) : degree F p ≤ q + 9 * r := by
  have aux : ∀ n, prior F p n ≤ n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have small : incidence F p n ≤ 1 := by
        unfold incidence
        split
        · omega
        · split <;> omega
      rw [prior_succ]
      omega
  exact Nat.le_trans (aux _) (Nat.le_of_eq (bans_length q r))

/-- The slot is zero-based. Each slot reserves two consecutive interior vertices. -/
def slot (F : Formula q r) (t : Row q r) (s : Side) :
    Fin (degree F (owner F t s)) :=
  ⟨prior F (owner F t s) t.val, prior_strict F t s t.isLt⟩

/-- A branch and starting coordinate for a candidate edge, with validity checked separately. -/
structure Edge (q r : Nat) where
  /-- The branch carrying the candidate edge. -/
  branch : Branch q r
  /-- The local coordinate from which the edge runs to the next coordinate on its branch. -/
  start : Nat

/-- The edge starting at twice the slot index plus one on this record side's branch. -/
def assigned (F : Formula q r) (t : Row q r) (s : Side) : Edge q r :=
  ⟨owner F t s, 2 * (slot F t s).val + 1⟩

theorem interior (F : Formula q r) (t : Row q r) (s : Side) :
    0 < (assigned F t s).start ∧
    (assigned F t s).start + 1 < pathLength F (assigned F t s).branch := by
  have ht := (slot F t s).isLt
  change 0 < 2 * (slot F t s).val + 1 ∧
    2 * (slot F t s).val + 1 + 1 < 2 * degree F (owner F t s) + 1
  omega

/-- On a shared path the earlier slot ends strictly before the later one starts. -/
theorem separated (F : Formula q r) {t u : Row q r} {s v : Side}
    (h : t.val < u.val) (he : owner F t s = owner F u v) :
    (assigned F t s).start + 1 < (assigned F u v).start := by
  have ht := prior_strict F t s h
  change 2 * prior F (owner F t s) t.val + 1 + 1 < 2 * prior F (owner F u v) u.val + 1
  rw [← he]
  omega

/-- The branch and coordinate in x describe one of the two local endpoints of e. -/
def Touches (e : Edge q r) (x : Branch q r × Nat) : Prop :=
  e.branch = x.1 ∧ (e.start = x.2 ∨ e.start + 1 = x.2)

/-- Even one shared interior vertex determines the list position and the side. -/
theorem endpoint_unique (F : Formula q r) {t u : Row q r} {s v : Side}
    {x : Branch q r × Nat} (ht : Touches (assigned F t s) x)
    (hu : Touches (assigned F u v) x) : t = u ∧ s = v := by
  have ho : owner F t s = owner F u v := ht.1.trans hu.1.symm
  have left := ht.2
  have right := hu.2
  have hn : ¬ t.val < u.val := by
    intro h
    have gap := separated F h ho
    omega
  have hm : ¬ u.val < t.val := by
    intro h
    have gap := separated F h ho.symm
    omega
  have eq : t = u := Fin.ext (by omega)
  subst u
  refine ⟨rfl, ?_⟩
  cases s <;> cases v
  · rfl
  · exact False.elim (owners_ne F t .left ho)
  · exact False.elim (owners_ne F t .right ho)
  · rfl

theorem assigned_injective (F : Formula q r) {t u : Row q r} {s v : Side}
    (he : assigned F t s = assigned F u v) : t = u ∧ s = v := by
  let x := ((assigned F t s).branch, (assigned F t s).start)
  have ht : Touches (assigned F t s) x := ⟨rfl, Or.inl rfl⟩
  exact endpoint_unique F ht (show Touches (assigned F u v) x from he ▸ ht)

/-! ## The conflict matching on private edge labels -/

/-- The two edges are assigned to opposite sides of a single ban record, in either order. -/
def Paired (F : Formula q r) (e f : Edge q r) : Prop :=
  ∃ (t : Row q r) (s : Side), e = assigned F t s ∧ f = assigned F t (other s)

theorem assigned_pair (F : Formula q r) (t : Row q r) :
    Paired F (assigned F t .left) (assigned F t .right) :=
  ⟨t, .left, rfl, rfl⟩

theorem paired_symm (F : Formula q r) {e f : Edge q r} (h : Paired F e f) :
    Paired F f e := by
  obtain ⟨t, s, rfl, rfl⟩ := h
  exact ⟨t, other s, rfl, by cases s <;> rfl⟩

theorem paired_distinct_paths (F : Formula q r) {e f : Edge q r} (h : Paired F e f) :
    e.branch ≠ f.branch := by
  obtain ⟨t, s, rfl, rfl⟩ := h
  exact owners_ne F t s

theorem paired_irrefl (F : Formula q r) (e : Edge q r) : ¬ Paired F e e :=
  fun h => paired_distinct_paths F h rfl

theorem paired_unique (F : Formula q r) {e f g : Edge q r}
    (hf : Paired F e f) (hg : Paired F e g) : f = g := by
  obtain ⟨t, s, he, ef⟩ := hf
  obtain ⟨u, v, he', eg⟩ := hg
  obtain ⟨rfl, rfl⟩ := assigned_injective F (he.symm.trans he')
  exact ef.trans eg.symm

/-! ## Avoidance for arbitrary sets of branches -/

/-- For each listed ban, the branch set S omits at least one of the two named branches. -/
def Allowed (F : Formula q r) (S : Branch q r → Prop) : Prop :=
  ∀ b ∈ bans q r, ¬ (S (paths F b).1 ∧ S (paths F b).2)

/-- For every pair of matched edges, S omits at least one of their branches. -/
def Avoids (F : Formula q r) (S : Branch q r → Prop) : Prop :=
  ∀ e f, Paired F e f → ¬ (S e.branch ∧ S f.branch)

theorem allowed_iff_avoids (F : Formula q r) (S : Branch q r → Prop) :
    Allowed F S ↔ Avoids F S := by
  constructor
  · intro ha e f hp h
    obtain ⟨t, s, rfl, rfl⟩ := hp
    apply ha _ (record_mem t)
    cases s
    · exact h
    · exact ⟨h.2, h.1⟩
  · intro ha b hb
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
    let t : Row q r := ⟨n, hn⟩
    exact ha _ _ (assigned_pair F t)

theorem var_unique {F : Formula q r} {S : Branch q r → Prop}
    (ha : Avoids F S) (x : Fin q) {v w : Bool}
    (hv : S (.varPath x v)) (hw : S (.varPath x w)) : v = w := by
  have hm : Ban.varBoth x ∈ bans q r := by
    unfold bans
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))
  have h := (allowed_iff_avoids F S).mpr ha _ hm
  cases v <;> cases w
  · rfl
  · exact False.elim (h ⟨hv, hw⟩)
  · exact False.elim (h ⟨hw, hv⟩)
  · rfl

theorem clause_unique {F : Formula q r} {S : Branch q r → Prop}
    (ha : Avoids F S) (j : Fin r) {i k : Pos}
    (hi : S (.clausePath j i)) (hk : S (.clausePath j k)) : i = k := by
  have excl : ∀ a b : Pos, a < b → ¬ (S (.clausePath j a) ∧ S (.clausePath j b)) := by
    intro a b h
    have hm : Ban.clauseBoth j a b ∈ bans q r := by
      unfold bans
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩))
      unfold clauseBans
      exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨(a, b), (mem_increasing a b).mpr h, rfl⟩))
    exact (allowed_iff_avoids F S).mpr ha _ hm
  have h₁ : ¬ i < k := fun h => excl i k h ⟨hi, hk⟩
  have h₂ : ¬ k < i := fun h => excl k i h ⟨hk, hi⟩
  exact (by decide : ∀ x y : Pos, (¬ x < y) → (¬ y < x) → x = y) i k h₁ h₂

/-! ## Full selections and the first-true assignment correspondence -/

/-- Select the branches given by the assignment and clause picks and all padding paths. -/
def selected (a : Assignment q) (p : Picks r) : Branch q r → Prop
  | .varPath x v => a x = v
  | .clausePath j i => p j = i
  | .padding _ => True

/-- S includes all padding branches and at least one branch per variable and per clause. -/
def Covers (S : Branch q r → Prop) : Prop :=
  (∀ x, ∃ v, S (.varPath x v)) ∧ (∀ j, ∃ i, S (.clausePath j i)) ∧
    (∀ k, S (.padding k))

theorem selected_iff (F : Formula q r) (a : Assignment q) (p : Picks r) :
    Avoids F (selected a p) ↔ Satisfies F a ∧ p = canonical F a := by
  rw [← allowed_iff_avoids, ← compatible_iff]
  have hit : ∀ b, (selected a p (paths F b).1 ∧ selected a p (paths F b).2) ↔
      Hit F a p b := by
    intro b
    cases b <;> rfl
  constructor
  · exact fun ha b hb h => ha b hb ((hit b).mpr h)
  · exact fun ha b hb h => ha b hb ((hit b).mp h)

theorem recover {F : Formula q r} {S : Branch q r → Prop}
    (hc : Covers S) (ha : Avoids F S) :
    ∃ a, Satisfies F a ∧ S = selected a (canonical F a) := by
  let a : Assignment q := fun x => Classical.choose (hc.1 x)
  let p : Picks r := fun j => Classical.choose (hc.2.1 j)
  have av : ∀ x, S (.varPath x (a x)) := fun x => Classical.choose_spec (hc.1 x)
  have pv : ∀ j, S (.clausePath j (p j)) := fun j => Classical.choose_spec (hc.2.1 j)
  have eq : S = selected a p := by
    funext b
    apply propext
    cases b with
    | varPath x v =>
      change S (.varPath x v) ↔ a x = v
      exact ⟨fun h => var_unique ha x (av x) h, fun h => h ▸ av x⟩
    | clausePath j i =>
      change S (.clausePath j i) ↔ p j = i
      exact ⟨fun h => clause_unique ha j (pv j) h, fun h => h ▸ pv j⟩
    | padding k => exact ⟨fun _ => True.intro, fun _ => hc.2.2 k⟩
  have hp : Avoids F (selected a p) := eq ▸ ha
  obtain ⟨hs, hcan⟩ := (selected_iff F a p).mp hp
  exact ⟨a, hs, eq.trans (congrArg (selected a) hcan)⟩

/-- Coverage only asks for at least one branch in every segment. The internal
    bans force uniqueness, and the cross bans recover a unique model. -/
theorem selection_iff (F : Formula q r) (S : Branch q r → Prop) :
    Covers S ∧ Avoids F S ↔
    ∃ a, Satisfies F a ∧ S = selected a (canonical F a) ∧
      ∀ a', S = selected a' (canonical F a') → a' = a := by
  constructor
  · rintro ⟨hc, ha⟩
    obtain ⟨a, hs, eq⟩ := recover hc ha
    refine ⟨a, hs, eq, ?_⟩
    intro a' eq'
    funext x
    have av : selected a (canonical F a) (.varPath x (a x)) := rfl
    have h : S (.varPath x (a x)) := eq.symm ▸ av
    rw [eq'] at h
    exact h
  · rintro ⟨a, hs, rfl, _⟩
    exact ⟨⟨fun x => ⟨a x, rfl⟩, fun j => ⟨canonical F a j, rfl⟩,
      fun _ => True.intro⟩, (selected_iff F a _).mpr ⟨hs, rfl⟩⟩

end SunSelection
end
