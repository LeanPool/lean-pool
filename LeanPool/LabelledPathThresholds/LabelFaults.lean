/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.LabelledPathThresholds.LabelTransversal

/-!
# Vertex tests, partitions and mixed failures

The vertex table is complete and has no duplicates. The tests delete
exactly f distinct vertices. A lower bound on the number of surviving
parts is witnessed by a list of distinct occupied labels. The label type
can contain unused names. The choice of representatives is derived.
-/

@[expose] public section

namespace LabelTransversal

universe u v w z y

variable {V : Type u} {E : Type v} {A : Type w} {I : Type z} {J : Type y}

/-- The list contains every vertex exactly once. -/
def VertexTable (vs : List V) : Prop :=
  vs.Nodup ∧ ∀ x : V, x ∈ vs

/-- The vertex is absent from the list of failed vertices. -/
def Survives (X : List V) (x : V) : Prop := x ∉ X

/-- Fullness survives every deletion of exactly f distinct vertices. -/
def VertexTest (D : Network V E A) (f : Nat) : Prop :=
  ∀ X : List V, X.Nodup → X.length = f →
    Full D (Survives X) (fun _ => True)

/-- Each listed part contains at least one permitted vertex. -/
def Occupied (U : V → Prop) (part : V → I) (L : List I) : Prop :=
  ∀ i ∈ L, ∃ x : V, U x ∧ part x = i

/-- Only the lower bound is needed. L need not list all occupied labels. -/
def AtLeastParts (U : V → Prop) (part : V → I) (k : Nat) : Prop :=
  ∃ L : List I, L.Nodup ∧ k ≤ L.length ∧ Occupied U part L

variable {D : Network V E A} {vs : List V} {f : Nat}
variable {U : V → Prop} {part : V → I} {L : List I} {r : I → V}

/-- Add faults avoiding both query vertices. A short table cannot
cover the entire duplicate-free list vs. -/
theorem extend_deletions (nd : vs.Nodup) (budget : f + 2 ≤ vs.length)
    (s t : V) (X : List V) (nx : X.Nodup) (small : X.length ≤ f)
    (hs : s ∉ X) (ht : t ∉ X) :
    ∃ Y : List V, Y.Nodup ∧ Y.length = f ∧ s ∉ Y ∧ t ∉ Y ∧ X ⊆ Y := by
  have aux : ∀ k : Nat, ∀ Z : List V, Z.Nodup → Z.length + k = f →
      s ∉ Z → t ∉ Z →
      ∃ Y : List V, Y.Nodup ∧ Y.length = f ∧ s ∉ Y ∧ t ∉ Y ∧ Z ⊆ Y := by
    intro k
    induction k with
    | zero =>
      intro Z nz size sz tz
      refine ⟨Z, nz, by omega, sz, tz, ?_⟩
      intro x hx
      exact hx
    | succ k ih =>
      intro Z nz size sz tz
      have fresh : ∃ x : V, x ∉ s :: t :: Z := by
        apply Classical.byContradiction
        intro no
        have sub : vs ⊆ s :: t :: Z := by
          intro x _
          exact Classical.byContradiction (fun h => no ⟨x, h⟩)
        have le := nd.length_le_of_subset sub
        simp only [List.length_cons] at le
        omega
      obtain ⟨x, hx⟩ := fresh
      have xs : x ≠ s := fun h => hx (List.mem_cons.mpr (Or.inl h))
      have xt : x ≠ t := fun h =>
        hx (List.mem_cons_of_mem s (List.mem_cons.mpr (Or.inl h)))
      have xz : x ∉ Z := fun h =>
        hx (List.mem_cons_of_mem s (List.mem_cons_of_mem t h))
      have sz' : s ∉ x :: Z := by
        intro h
        exact sz ((List.mem_cons.mp h).resolve_left (fun e => xs e.symm))
      have tz' : t ∉ x :: Z := by
        intro h
        exact tz ((List.mem_cons.mp h).resolve_left (fun e => xt e.symm))
      have size' : (x :: Z).length + k = f := by
        rw [List.length_cons]
        omega
      obtain ⟨Y, ny, ly, sy, ty, sub⟩ :=
        ih (x :: Z) (List.nodup_cons.mpr ⟨xz, nz⟩) size' sz' tz'
      refine ⟨Y, ny, ly, sy, ty, ?_⟩
      intro a ha
      exact sub (List.mem_cons_of_mem x ha)
  exact aux (f - X.length) X nx (by omega) hs ht

/-- The vertex test yields fullness on any set containing at least
n - f distinct vertices, with no chosen representative in the input. -/
theorem full_on_large_set (table : VertexTable vs) (budget : f + 2 ≤ vs.length)
    (tests : VertexTest D f) (T : List V) (nt : T.Nodup)
    (size : vs.length - f ≤ T.length) (inside : ∀ x ∈ T, U x) :
    Full D U (fun _ => True) := by
  classical
  let X := vs.filter (fun x => decide (¬ U x))
  have bad (x : V) : x ∈ X ↔ ¬ U x := by
    constructor
    · intro hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · intro hx
      exact List.mem_filter.mpr ⟨table.2 x, decide_eq_true hx⟩
  have nx : X.Nodup := List.filter_sublist.nodup table.1
  have both : (X ++ T).Nodup := by
    refine List.nodup_append.mpr ⟨nx, nt, ?_⟩
    intro x hx y hy hxy
    exact (bad x).mp hx (hxy.symm ▸ inside y hy)
  have sub : X ++ T ⊆ vs := by
    intro x _
    exact table.2 x
  have le := both.length_le_of_subset sub
  rw [List.length_append] at le
  have small : X.length ≤ f := by omega
  intro s t hs ht hne a
  have sx : s ∉ X := fun h => (bad s).mp h hs
  have tx : t ∉ X := fun h => (bad t).mp h ht
  obtain ⟨Y, ny, ly, sy, ty, subXY⟩ :=
    extend_deletions table.1 budget s t X nx small sx tx
  have p := tests Y ny ly s t sy ty hne a
  refine Path.transport p U ?_ ?_
  · intro x hx
    exact Classical.byContradiction (fun h => hx (subXY ((bad x).mpr h)))
  · intro _ _ _ _ _
    exact True.intro

/-- Every output is alive. A right inverse is needed only on L. -/
def LiveChoice (U : V → Prop) (part : V → I) (L : List I) (r : I → V) : Prop :=
  (∀ i : I, U (r i)) ∧ ∀ i ∈ L, part (r i) = i

theorem live_choice (occ : Occupied U part L) {s : V} (hs : U s) :
    ∃ r : I → V, LiveChoice U part L r := by
  classical
  have pick : ∀ i : I, ∃ x : V, U x ∧ (i ∈ L → part x = i) := by
    intro i
    by_cases hi : i ∈ L
    · obtain ⟨x, hx, h⟩ := occ i hi
      exact ⟨x, hx, fun _ => h⟩
    · exact ⟨s, hs, fun h => False.elim (hi h)⟩
  let r : I → V := fun i => Classical.choose (pick i)
  exact ⟨r, fun i => (Classical.choose_spec (pick i)).1,
    fun i hi => (Classical.choose_spec (pick i)).2 hi⟩

theorem LiveChoice.alive (hr : LiveChoice U part L r) {x : V}
    (hx : Selected part r x) : U x :=
  Eq.mp (congrArg U (show r (part x) = x from hx)) (hr.1 (part x))

/-- The updated function is still a right inverse on L. The new
representative may also belong to a class outside the list L. -/
theorem LiveChoice.replace (hr : LiveChoice U part L r) {t : V} (ht : U t) :
    ∃ r' : I → V, LiveChoice U part L r' ∧ Selected part r' t ∧
      ∀ i : I, i ≠ part t → r' i = r i := by
  classical
  let r' : I → V := fun i => if i = part t then t else r i
  have changed : r' (part t) = t := by
    change (if part t = part t then t else r (part t)) = t
    rw [ite_eq_left (Eq.refl (part t))]
  have rest : ∀ i : I, i ≠ part t → r' i = r i := by
    intro i hi
    change (if i = part t then t else r i) = r i
    rw [ite_eq_right hi]
  refine ⟨r', ⟨?_, ?_⟩, changed, rest⟩
  · intro i
    by_cases hi : i = part t
    · rw [hi, changed]
      exact ht
    · rw [rest i hi]
      exact hr.1 i
  · intro i hi
    by_cases eq : i = part t
    · rw [eq, changed]
    · rw [rest i eq]
      exact hr.2 i hi

theorem LiveChoice.test (hr : LiveChoice U part L r)
    (table : VertexTable vs) (budget : f + 2 ≤ vs.length) (tests : VertexTest D f)
    (nd : L.Nodup) (size : vs.length - f ≤ L.length) :
    Full D (Selected part r) (fun _ => True) := by
  have unique : (L.map r).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j hi hj hne heq
    exact hne ((hr.2 i hi).symm.trans ((congrArg part heq).trans (hr.2 j hj)))
  have big : vs.length - f ≤ (L.map r).length := by
    rw [List.length_map]
    exact size
  refine full_on_large_set table budget tests (L.map r) unique big ?_
  intro x hx
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp hx
  rw [← eq]
  exact congrArg r (hr.2 i hi)

theorem another_label (nd : L.Nodup) (many : 2 ≤ L.length) (i : I) :
    ∃ j ∈ L, j ≠ i := by
  classical
  cases L with
  | nil => simp at many
  | cons x xs =>
    cases xs with
    | nil => simp at many
    | cons y ys =>
      by_cases h : x = i
      · refine ⟨y, by simp, ?_⟩
        intro hy
        exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl (h.trans hy.symm)))
      · exact ⟨x, by simp, h⟩

/-- Any survivor predicate is allowed. There must be at least n - f
distinct nonempty classes among the surviving vertices. -/
theorem full_on_partition (table : VertexTable vs) (budget : f + 2 ≤ vs.length)
    (tests : VertexTest D f) (parts : AtLeastParts U part (vs.length - f)) :
    Full D U (Crossing D part) := by
  classical
  obtain ⟨L, nd, size, occ⟩ := parts
  have many : 2 ≤ L.length := by omega
  intro s t hs ht hne a
  obtain ⟨r₀, hr₀⟩ := live_choice occ hs
  obtain ⟨r₁, hr₁, selS, _⟩ := hr₀.replace hs
  obtain ⟨r₂, hr₂, selT, rest⟩ := hr₁.replace ht
  have keep : ∀ x : V, Selected part r₁ x → part x ≠ part t →
      Selected part r₂ x := by
    intro x hx diff
    exact (rest (part x) diff).trans hx
  have second := hr₂.test table budget tests nd size
  by_cases same : part s = part t
  · obtain ⟨j, hj, different⟩ := another_label nd many (part s)
    have rep : part (r₁ j) = j := hr₁.2 j hj
    have selJ : Selected part r₁ (r₁ j) := congrArg r₁ rep
    have ns : s ≠ r₁ j := fun h => different (rep.symm.trans (congrArg part h.symm))
    have first := hr₁.test table budget tests nd size
    have initial := first s (r₁ j) selS selJ ns a
    obtain ⟨e, es, _, hw, hws, b, _, value⟩ := Path.first_value initial ns
    have diff : part (D.dst e) ≠ part s := fun h => hws (selected_unique hw selS h)
    have cross : Crossing D part e := by
      intro h
      exact diff (h.symm.trans (congrArg part es))
    have away : part (D.dst e) ≠ part t := fun h => diff (h.trans same.symm)
    have hwt : D.dst e ≠ t := fun h => away (congrArg part h)
    have hw₂ := keep (D.dst e) hw away
    have suffixPath := second (D.dst e) t hw₂ selT hwt b
    refine Path.prepend (D := D) (P := Crossing D part) (U := U)
      (s := s) (t := t) (a := a) (b := b) e hs es cross value ?_
    refine transversal_path (W := fun x => U x ∧ x ≠ s) suffixPath ?_
    intro x hx
    refine ⟨hr₂.alive hx, ?_⟩
    intro hxs
    have hxt : part x = part t := (congrArg part hxs).trans same
    exact hne (hxs.symm.trans (selected_unique hx selT hxt))
  · have hs₂ := keep s selS same
    have p := second s t hs₂ selT hne a
    exact transversal_path (W := U) p (fun _ hx => hr₂.alive hx)

/-- Here X is arbitrary. Its effect on the budget is already reflected
in the lower bound on the number of occupied surviving labels. -/
theorem full_after_vertex_and_partition_failures
    (table : VertexTable vs) (budget : f + 2 ≤ vs.length) (tests : VertexTest D f)
    (X : List V) (part : V → I)
    (parts : AtLeastParts (Survives X) part (vs.length - f)) :
    Full D (Survives X) (Crossing D part) :=
  full_on_partition table budget tests parts

/-! ## Charging failed unordered pairs -/

/-- Removing one label from a list of distinct labels costs at most one. -/
theorem drop_label (x : I) (nd : L.Nodup) :
    ∃ K : List I, K.Nodup ∧ L.length ≤ K.length + 1 ∧
      ∀ i ∈ K, i ∈ L ∧ i ≠ x := by
  classical
  induction L with
  | nil => exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | cons i L ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases h : i = x
    · subst i
      refine ⟨L, tail, by simp, ?_⟩
      intro j hj
      refine ⟨List.mem_cons_of_mem x hj, ?_⟩
      intro eq
      exact fresh (eq ▸ hj)
    · obtain ⟨K, nk, size, keep⟩ := ih tail
      have ik : i ∉ K := fun hi => fresh (keep i hi).1
      refine ⟨i :: K, List.nodup_cons.mpr ⟨ik, nk⟩, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro j hj
        rcases List.mem_cons.mp hj with eq | hj'
        · subst j
          exact ⟨by simp, h⟩
        · exact ⟨List.mem_cons_of_mem i (keep j hj').1, (keep j hj').2⟩

theorem surviving_labels (nd : vs.Nodup) (X : List V) :
    ∃ L : List V, L.Nodup ∧ vs.length ≤ L.length + X.length ∧
      ∀ x ∈ L, Survives X x := by
  induction X with
  | nil => exact ⟨vs, nd, by simp, by simp [Survives]⟩
  | cons x X ih =>
    obtain ⟨L, nl, len, live⟩ := ih
    obtain ⟨K, nk, size, keep⟩ := drop_label x nl
    refine ⟨K, nk, ?_, ?_⟩
    · rw [List.length_cons]
      omega
    · intro y hy h
      exact live y (keep y hy).1 ((List.mem_cons.mp h).resolve_left (keep y hy).2)

/-- Start with singleton labels and merge the two endpoint labels of
each failed pair. Even a pair incident to a deleted vertex can be charged
one unit. The required count is a lower bound, so over-merging is safe. -/
theorem labels_for_pairs (nd : vs.Nodup) (X : List V) (F : List (V × V)) :
    ∃ p : V → V, ∃ L : List V,
      L.Nodup ∧ vs.length ≤ L.length + X.length + F.length ∧
      Occupied (Survives X) p L ∧ ∀ d ∈ F, p d.1 = p d.2 := by
  classical
  induction F with
  | nil =>
    obtain ⟨L, nl, len, live⟩ := surviving_labels nd X
    refine ⟨fun x => x, L, nl, by simpa using len, ?_, by simp⟩
    intro i hi
    exact ⟨i, live i hi, rfl⟩
  | cons d F ih =>
    obtain ⟨p, L, nl, len, occ, equal⟩ := ih
    let join : V → V := fun i => if i = p d.1 then p d.2 else i
    have ends : join (p d.1) = join (p d.2) := by
      simp [join]
    obtain ⟨K, nk, size, keep⟩ := drop_label (p d.1) nl
    refine ⟨fun x => join (p x), K, nk, ?_, ?_, ?_⟩
    · rw [List.length_cons]
      omega
    · intro i hi
      obtain ⟨mem, diff⟩ := keep i hi
      obtain ⟨x, hx, eq⟩ := occ i mem
      refine ⟨x, hx, ?_⟩
      change join (p x) = i
      rw [eq]
      simp [join, diff]
    · intro e he
      rcases List.mem_cons.mp he with hd | hf
      · subst e
        exact ends
      · exact congrArg join (equal e hf)

/-- Each listed pair deletes every traversal of that pair in either order. -/
def PairAllowed (D : Network V E A) (F : List (V × V)) (e : E) : Prop :=
  (D.src e, D.dst e) ∉ F ∧ (D.dst e, D.src e) ∉ F

/-- Fullness survives any mix of vertex and unordered pair failures costing at most f in total. -/
def MixedPairTest (D : Network V E A) (f : Nat) : Prop :=
  ∀ (X : List V) (F : List (V × V)), X.length + F.length ≤ f →
    Full D (Survives X) (PairAllowed D F)

theorem mixed_pairs (table : VertexTable vs) (budget : f + 2 ≤ vs.length)
    (tests : VertexTest D f) : MixedPairTest D f := by
  intro X F cost
  obtain ⟨p, L, nl, size, occ, equal⟩ := labels_for_pairs table.1 X F
  have parts : AtLeastParts (Survives X) p (vs.length - f) :=
    ⟨L, nl, by omega, occ⟩
  have full := full_after_vertex_and_partition_failures table budget tests X p parts
  intro s t hs ht hne a
  refine Path.transport (full s t hs ht hne a) (Survives X) (fun _ h => h) ?_
  intro e _ _ _ cross
  constructor
  · intro h
    exact cross (equal (D.src e, D.dst e) h)
  · intro h
    exact cross (equal (D.dst e, D.src e) h).symm

theorem vertex_iff_mixed_pairs (table : VertexTable vs) (budget : f + 2 ≤ vs.length) :
    VertexTest D f ↔ MixedPairTest D f := by
  constructor
  · exact mixed_pairs table budget
  · intro mixed X _ size s t hs ht hne a
    have cost : X.length + ([] : List (V × V)).length ≤ f := by simp [size]
    have p := mixed X [] cost s t hs ht hne a
    exact Path.transport p (Survives X) (fun _ h => h) (fun _ _ _ _ _ => True.intro)

/-! ## Identities shared by several directed traversals -/

/-- Traversals of one identity share an unordered pair of endpoints. -/
def CommonEnds (D : Network V E A) (key : E → J) : Prop :=
  ∀ e g : E, key e = key g →
    (D.src e = D.src g ∧ D.dst e = D.dst g) ∨
    (D.src e = D.dst g ∧ D.dst e = D.src g)

/-- Fullness survives all lists of failed vertices and names with combined length at most f. -/
def MixedIdentityTest (D : Network V E A) (key : E → J) (f : Nat) : Prop :=
  ∀ (X : List V) (B : List J), X.length + B.length ≤ f →
    Full D (Survives X) (fun e => key e ∉ B)

/-- Associate one pair with each failed identity. Unused identity names
are harmless and can be assigned any pair in the nonempty vertex table. -/
theorem mixed_identities (table : VertexTable vs) (budget : f + 2 ≤ vs.length)
    (tests : VertexTest D f) (key : E → J) (compatible : CommonEnds D key) :
    MixedIdentityTest D key f := by
  classical
  have point : ∃ x : V, True := by
    cases vs with
    | nil => simp at budget
    | cons x _ => exact ⟨x, True.intro⟩
  obtain ⟨x, _⟩ := point
  have choosePair (i : J) : ∃ d : V × V, ∀ e : E, key e = i →
      d = (D.src e, D.dst e) ∨ d = (D.dst e, D.src e) := by
    by_cases used : ∃ g : E, key g = i
    · obtain ⟨g, hg⟩ := used
      refine ⟨(D.src g, D.dst g), ?_⟩
      intro e he
      rcases compatible g e (hg.trans he.symm) with h | h
      · exact Or.inl (Prod.ext h.1 h.2)
      · exact Or.inr (Prod.ext h.1 h.2)
    · refine ⟨(x, x), ?_⟩
      intro e he
      exact False.elim (used ⟨e, he⟩)
  let pair : J → V × V := fun i => Classical.choose (choosePair i)
  intro X B cost s t hs ht hne a
  have cost' : X.length + (B.map pair).length ≤ f := by
    rw [List.length_map]
    exact cost
  have path := mixed_pairs table budget tests X (B.map pair) cost' s t hs ht hne a
  refine Path.transport path (Survives X) (fun _ h => h) ?_
  intro e _ _ _ good lost
  have mem : pair (key e) ∈ B.map pair := List.mem_map.mpr ⟨key e, lost, rfl⟩
  have pairEq : pair (key e) = (D.src e, D.dst e) ∨
      pair (key e) = (D.dst e, D.src e) :=
    Classical.choose_spec (choosePair (key e)) e rfl
  rcases pairEq with h | h
  · exact good.1 (h ▸ mem)
  · exact good.2 (h ▸ mem)

theorem vertex_iff_mixed_identities
    (table : VertexTable vs) (budget : f + 2 ≤ vs.length)
    (key : E → J) (compatible : CommonEnds D key) :
    VertexTest D f ↔ MixedIdentityTest D key f := by
  constructor
  · intro tests
    exact mixed_identities table budget tests key compatible
  · intro mixed X _ size s t hs ht hne a
    have cost : X.length + ([] : List J).length ≤ f := by simp [size]
    have p := mixed X [] cost s t hs ht hne a
    exact Path.transport p (Survives X) (fun _ h => h) (fun _ _ _ _ _ => True.intro)

end LabelTransversal
