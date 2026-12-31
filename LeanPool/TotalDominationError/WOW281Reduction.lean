/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Branches

/-!
# Removing the short components around a prescribed subgraph

The vertices of components of order at least three have a local
description. They are either centers of three-vertex paths or neighbors
of such centers. Deleting a prescribed vertex set and retaining only
these large components leaves a fringe of isolated vertices and edges.
One may attach each such component to the prescribed set by a single edge.

This gives a proof of the nonnegative deficit bound by recursion on the
remaining large components. It avoids contraction, bridges and a tree
orientation. The same reduction around a seven-vertex embedding uses
the actual decoration and extension lemmas from WOW281Branches.
-/

@[expose] public section
namespace TotalDominationError.WOW281.Reduction
open Branches

variable {V R : Type} {K : List V} {A : V → V → Prop}
variable {X W U B Y L M T : V → Prop} {x y z : V}

/-- The vertex x lies in X and has two distinct neighbors in X. -/
def Fork (A : V → V → Prop) (X : V → Prop) (x : V) : Prop :=
  X x ∧ ∃ y z, X y ∧ X z ∧ A x y ∧ A x z ∧ y ≠ z

/-- The vertex x lies in X and is a fork center in X or a neighbor of one. -/
def alive (A : V → V → Prop) (X : V → Prop) (x : V) : Prop :=
  Fork A X x ∨ (X x ∧ ∃ y, A x y ∧ Fork A X y)

/-- Every vertex of X is a fork center in X or a neighbor of one. -/
def large (A : V → V → Prop) (X : V → Prop) : Prop :=
  ∀ x, X x → alive A X x

theorem aliveSub (h : alive A X x) : X x := Or.elim h (fun hu => hu.1) (fun hu => hu.1)

theorem aliveClosed (hs : ∀ a b, A a b → A b a)
    (h : alive A X x) (hy : X y) (he : A x y) : alive A X y := by
  suffices Fork A X y ∨ Fork A X x from
    this.elim Or.inl (fun hx => .inr ⟨hy, x, hs _ _ he, hx⟩)
  rcases h with h | ⟨hx, z, hz, hf⟩
  · exact .inr h
  · by_cases hzy : z = y
    · subst z
      exact .inl hf
    · exact .inr ⟨hx, z, y, hf.1, hy, hz, he, hzy⟩

theorem aliveLarge (hs : ∀ a b, A a b → A b a) (X : V → Prop) :
    large A (alive A X) := by
  have lift : ∀ u, Fork A X u → Fork A (alive A X) u := by
    intro u hu
    have hu' : alive A X u := .inl hu
    obtain ⟨_, a, b, ha, hb, h₁, h₂, hn⟩ := hu
    exact ⟨hu', a, b, aliveClosed hs hu' ha h₁, aliveClosed hs hu' hb h₂, h₁, h₂, hn⟩
  intro x hx
  rcases hx with h | ⟨h, y, he, hf⟩
  · exact .inl (lift x h)
  · exact .inr ⟨.inr ⟨h, y, he, hf⟩, y, he, lift y hf⟩

theorem largeHasNeighbor (h : large A X) (hx : X x) : ∃ y, X y ∧ A x y := by
  rcases h x hx with ⟨_, y, _, hy, _, he, _⟩ | ⟨_, y, he, hf⟩
  · exact ⟨y, hy, he⟩
  · exact ⟨y, hf.1, he⟩

theorem connectedLarge (hs : ∀ a b, A a b → A b a) (hc : connected A)
    (h : Fork A (fun _ => True) x) : large A (fun _ => True) := by
  intro v _
  have path := hc x v
  induction path with
  | refl => exact .inl h
  | step _ he ih => exact aliveClosed hs ih True.intro he

/-- The terminal pairs are oriented. M contains the end chosen to
touch the root set, T contains the other end. The definition permits
additional edges to the root set, including edges from the T side. -/
structure Fringe (A : V → V → Prop) (W B L M T : V → Prop) : Prop where
  /-- The set B is the union of the roots, leaves, middle vertices and tips. -/
  cover : ∀ v, B v ↔ W v ∨ L v ∨ M v ∨ T v
  /-- Each fringe leaf lies outside the root set. -/
  leafOut : ∀ v, L v → ¬ W v
  /-- Each middle vertex lies outside the root set. -/
  midOut : ∀ v, M v → ¬ W v
  /-- Each tip lies outside the root set. -/
  tipOut : ∀ v, T v → ¬ W v
  /-- The sets of leaves and middle vertices are disjoint. -/
  lm : ∀ v, L v → ¬ M v
  /-- The sets of leaves and tips are disjoint. -/
  lt : ∀ v, L v → ¬ T v
  /-- The sets of middle vertices and tips are disjoint. -/
  mt : ∀ v, M v → ¬ T v
  /-- Each leaf has a neighbor in the root set. -/
  leafRoot : ∀ v, L v → ∃ r, W r ∧ A v r
  /-- Each middle vertex has a neighbor in the root set. -/
  midRoot : ∀ v, M v → ∃ r, W r ∧ A v r
  /-- Each middle vertex has a tip as a neighbor. -/
  midTip : ∀ v, M v → ∃ t, T t ∧ A v t
  /-- Each tip has a middle vertex as a neighbor. -/
  tipMid : ∀ t, T t → ∃ v, M v ∧ A t v
  /-- Each middle vertex has at most one neighbor among the tips. -/
  uniqueTip : ∀ v, M v → ∀ a b, T a → T b → A v a → A v b → a = b
  /-- Each tip has at most one neighbor among the middle vertices. -/
  uniqueMid : ∀ t, T t → ∀ a b, M a → M b → A t a → A t b → a = b

/-- The vertices of X that lie outside W. -/
def outside (X W : V → Prop) (v : V) := X v ∧ ¬ W v

/-- The fork centers and their neighbors within the set obtained by removing W from X. -/
def remainder (A : V → V → Prop) (X W : V → Prop) := alive A (outside X W)

/-- The vertex x lies in U and is neither a fork center nor a neighbor of one in U. -/
def loose (A : V → V → Prop) (U : V → Prop) (x : V) := U x ∧ ¬ alive A U x

/-- The vertex x is loose in U and has no neighbor in U. -/
def isolated (A : V → V → Prop) (U : V → Prop) (x : V) :=
  loose A U x ∧ ¬ ∃ y, U y ∧ A x y

/-- The vertex x is loose in U and has a neighbor in U. -/
def paired (A : V → V → Prop) (U : V → Prop) (x : V) :=
  loose A U x ∧ ∃ y, U y ∧ A x y

/-- The vertex v equals x or y and has a neighbor in W. -/
def candidates (A : V → V → Prop) (W : V → Prop) (x y v : V) :=
  (v = x ∨ v = y) ∧ ∃ r, W r ∧ A v r

/-- The vertex x is the classical choice of a witness for the predicate P. -/
def picked (P : V → Prop) (x : V) := ∃ h : ∃ v, P v, Classical.choose h = x

/-- A loose vertex in U chosen from the ends of a pair that have a neighbor in W. -/
def middle (A : V → V → Prop) (U W : V → Prop) (x : V) :=
  loose A U x ∧ ∃ y, U y ∧ A x y ∧ picked (candidates A W x y) x

/-- A paired vertex of U that was not chosen as a middle vertex relative to W. -/
def terminal (A : V → V → Prop) (U W : V → Prop) (x : V) :=
  paired A U x ∧ ¬ middle A U W x

theorem looseNeighbor (hs : ∀ a b, A a b → A b a)
    (hx : loose A U x) (hy : U y) (he : A x y) : loose A U y :=
  ⟨hy, fun h => hx.2 (aliveClosed hs h hx.1 (hs _ _ he))⟩

theorem looseUnique (hx : loose A U x) (hy : U y) (hz : U z)
    (hxy : A x y) (hxz : A x z) : y = z :=
  Classical.byContradiction (fun h => hx.2 (.inl ⟨hx.1, y, z, hy, hz, hxy, hxz, h⟩))

theorem isolatedRoot (h : large A X) (hx : isolated A (outside X W) x) :
    ∃ r, W r ∧ A x r := by
  obtain ⟨r, hr, he⟩ := largeHasNeighbor h hx.1.1.1
  exact ⟨r, Classical.byContradiction (fun hn => hx.2 ⟨r, ⟨hr, hn⟩, he⟩), he⟩

theorem pairRoot (hs : ∀ a b, A a b → A b a) (h : large A X)
    (hx : loose A (outside X W) x) (hy : outside X W y) (he : A x y) :
    ∃ v, candidates A W x y v := by
  apply Classical.byContradiction
  intro hn
  have hy' := looseNeighbor hs hx hy he
  have stay : ∀ u v, (u = x ∨ u = y) → X v → A u v → outside X W v :=
    fun u v hu hv huv => ⟨hv, fun hw => hn ⟨u, hu, v, hw, huv⟩⟩
  have no : ∀ u, (u = x ∨ u = y) → loose A (outside X W) u → ¬ Fork A X u := by
    rintro u hu hl ⟨_, a, b, ha, hb, h₁, h₂, hab⟩
    exact hab (looseUnique hl (stay u a hu ha h₁) (stay u b hu hb h₂) h₁ h₂)
  rcases h x hx.1.1 with hf | ⟨_, z, hz, hf⟩
  · exact no x (.inl rfl) hx hf
  · have eq := looseUnique hx (stay x z (.inl rfl) hf.1 hz) hy hz he
    subst z
    exact no y (.inr rfl) hy' hf

theorem candidatesSwap (A : V → V → Prop) (W : V → Prop) (x y : V) :
    candidates A W x y = candidates A W y x := by
  funext v
  apply propext
  unfold candidates
  rw [or_comm]

theorem pickedSpec {P : V → Prop} (h : picked P x) : P x := by
  obtain ⟨hex, heq⟩ := h
  rw [← heq]
  exact Classical.choose_spec hex

theorem midPair (h : middle A U W x) : paired A U x := by
  obtain ⟨hx, y, hy, he, _⟩ := h
  exact ⟨hx, y, hy, he⟩

theorem midTerminal (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hx : middle A U W x) : ∃ y, terminal A U W y ∧ A x y := by
  obtain ⟨hl, y, hy, he, hp⟩ := hx
  have hl' := looseNeighbor hs hl hy he
  refine ⟨y, ⟨⟨hl', x, hl.1, hs _ _ he⟩, ?_⟩, he⟩
  rintro ⟨_, z, hz, hyz, hq⟩
  have eq := looseUnique hl' hz hl.1 hyz (hs _ _ he)
  subst z
  rw [candidatesSwap A W y x] at hq
  obtain ⟨h₁, e₁⟩ := hp
  obtain ⟨h₂, e₂⟩ := hq
  have hxy : x = y := e₁.symm.trans e₂
  exact hi y (hxy ▸ he)

theorem terminalMid (hs : ∀ a b, A a b → A b a) (h : large A X)
    (hx : terminal A (outside X W) W x) : ∃ y, middle A (outside X W) W y ∧ A x y := by
  obtain ⟨⟨hl, y, hy, he⟩, hn⟩ := hx
  have hc := pairRoot hs h hl hy he
  have hp : picked (candidates A W x y) (Classical.choose hc) := ⟨hc, rfl⟩
  rcases (Classical.choose_spec hc).1 with h1 | h2
  · rw [h1] at hp
    exact False.elim (hn ⟨hl, y, hy, he, hp⟩)
  · rw [h2, candidatesSwap A W x y] at hp
    exact ⟨y, ⟨looseNeighbor hs hl hy he, x, hl.1, hs _ _ he, hp⟩, he⟩

theorem splitFringe (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (h : large A X) (hw : ∀ v, W v → X v) :
    ∃ L M T, Fringe A W (outside X (remainder A X W)) L M T := by
  let U := outside X W
  refine ⟨isolated A U, middle A U W, terminal A U W, ?_⟩
  constructor
  · intro v
    constructor
    · rintro ⟨hv, hn⟩
      by_cases hroot : W v
      · exact .inl hroot
      have hl : loose A U v := ⟨⟨hv, hroot⟩, hn⟩
      by_cases hpair : ∃ y, U y ∧ A v y
      · by_cases hm : middle A U W v
        · exact .inr (.inr (.inl hm))
        · exact .inr (.inr (.inr ⟨⟨hl, hpair⟩, hm⟩))
      · exact .inr (.inl ⟨hl, hpair⟩)
    · rintro (hv | hv | hv | hv)
      · exact ⟨hw v hv, fun ha => (aliveSub ha).2 hv⟩
      · exact ⟨hv.1.1.1, hv.1.2⟩
      · exact ⟨hv.1.1.1, hv.1.2⟩
      · exact ⟨hv.1.1.1.1, hv.1.1.2⟩
  · exact fun _ hv => hv.1.1.2
  · exact fun _ hv => hv.1.1.2
  · exact fun _ hv => hv.1.1.1.2
  · exact fun _ hl hm => hl.2 (midPair hm).2
  · exact fun _ hl ht => hl.2 ht.1.2
  · exact fun _ hm ht => ht.2 hm
  · exact fun _ hv => isolatedRoot h hv
  · rintro _ ⟨_, _, _, _, hp⟩
    exact (pickedSpec hp).2
  · exact fun _ hm => midTerminal hs hi hm
  · exact fun _ ht => terminalMid hs h ht
  · exact fun _ hm _ _ ha hb => looseUnique hm.1 ha.1.1.1 hb.1.1.1
  · exact fun _ ht _ _ ha hb => looseUnique ht.1.1 ha.1.1 hb.1.1


/-! ## Deficit certificates on subsets -/

/-- The set S lies in X and every vertex of X has a neighbor in S. -/
def localTotal (A : V → V → Prop) (X S : V → Prop) :=
  (∀ v, S v → X v) ∧ (∀ v, X v → ∃ w, S w ∧ A v w)

/-- The list E is a matching whose endpoints all belong to X. -/
def localMatch (A : V → V → Prop) (X : V → Prop) (E : List (V × V)) :=
  matching A E ∧ ∀ v, v ∈ endpoints E → X v

/-- A lower bound for D on X, certified by actual witnesses. It is
not necessary to minimize or maximize within each recursive piece. -/
def pays (K : List V) (A : V → V → Prop) (X : V → Prop) (c : Nat) : Prop :=
  ∃ S E, localTotal A X S ∧ localMatch A X E ∧
    c + 3 * sz K S ≤ sz K X + 3 * E.length

theorem payJoin {c d : Nat} (hy : ∀ v, Y v → X v)
    (h₁ : pays K A (outside X Y) c) (h₂ : pays K A Y d) : pays K A X (c + d) := by
  obtain ⟨S, E, ⟨hs, hd⟩, ⟨he, hei⟩, h₁⟩ := h₁
  obtain ⟨Q, F, ⟨hq, ht⟩, ⟨hf, hfi⟩, h₂⟩ := h₂
  have part : ∀ v, (outside X Y v ∨ Y v) ↔ X v := by
    intro v
    constructor
    · exact fun h => h.elim And.left (hy v)
    · intro hv
      by_cases hv' : Y v
      · exact .inr hv'
      · exact .inl ⟨hv, hv'⟩
  have hsize := sz_congr K (P := fun v => outside X Y v ∨ Y v) (Q := X) part
  rw [sz_or K (outside X Y) Y (fun _ h => h.2)] at hsize
  refine ⟨fun v => S v ∨ Q v, E ++ F, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    exact hv.elim (fun h => (hs v h).1) (fun h => hy v (hq v h))
  · intro v hv
    rcases (part v).mpr hv with h | h
    · obtain ⟨u, hu, ha⟩ := hd v h
      exact ⟨u, .inl hu, ha⟩
    · obtain ⟨u, hu, ha⟩ := ht v h
      exact ⟨u, .inr hu, ha⟩
  · exact joinMatching he hf (fun v h h' => (hei v h).2 (hfi v h'))
  · intro v hv
    rw [endsAppend, List.mem_append] at hv
    exact hv.elim (fun h => (hei v h).1) (fun h => hy v (hfi v h))
  · have hle := sz_or_le K S Q
    rw [List.length_append]
    omega

theorem payGlobal {c gamma mu : Nat} (h : pays K A (fun _ => True) c)
    (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    (c : Int) ≤ Arithmetic.deficit K.length gamma mu := by
  obtain ⟨S, E, ht, he, hsize⟩ := h
  have h₁ := hg.2 S (fun v => ht.2 v True.intro)
  have h₂ := hm.2 E he.1
  rw [sz_univ] at hsize
  unfold Arithmetic.deficit
  omega

theorem endsSize (E : List (V × V)) : (endpoints E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change (e.1 :: e.2 :: endpoints E).length = 2 * (e :: E).length
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

namespace Fringe

theorem rootSub (H : Fringe A W B L M T) (v : V) (hv : W v) : B v :=
  (H.cover v).mpr (.inl hv)

theorem pairedMatching (H : Fringe A W B L M T) (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) : ∃ E, Small.Saturates K A T M E := by
  apply Small.privateMatching K hn (fun v ht hm => H.mt v hm ht)
  intro m hm
  obtain ⟨t, ht, he⟩ := H.midTip m hm
  exact ⟨t, ht, hs _ _ he, fun v hv ha => H.uniqueMid t ht v m hv hm ha (hs _ _ he)⟩

theorem sizeLower (H : Fringe A W B L M T) (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) : sz K W + 2 * sz K M ≤ sz K B := by
  obtain ⟨E, he⟩ := H.pairedMatching hs hn
  have hd : ∀ v, W v → ¬ v ∈ endpoints E := by
    intro v hv hm
    exact (saturatedEnd he hm).elim (fun h => H.tipOut v h hv) (fun h => H.midOut v h hv)
  have h := sz_mono K (P := fun v => W v ∨ v ∈ endpoints E) (Q := B) (by
    intro v hv
    apply (H.cover v).mpr
    rcases hv with hv | hv
    · exact .inl hv
    · exact .inr (.inr (or_comm.mp (saturatedEnd he hv))))
  rw [sz_or K W (fun v => v ∈ endpoints E) hd, sizeOfList K hn hc _ he.valid.2,
    endsSize, he.size] at h
  exact h

/-- Select all middle vertices and the proposed roots. The terminal
matching has the same size as the number of middle vertices. -/
theorem offer (H : Fringe A W B L M T) (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) {c : Nat} (S : V → Prop) (C : List (V × V))
    (hsub : ∀ v, S v → W v)
    (hdom : ∀ v, W v ∨ L v ∨ M v → ∃ w, S w ∧ A v w)
    (hC : localMatch A (fun v => W v ∨ L v) C)
    (hcost : c + 3 * sz K S ≤ sz K B + 3 * C.length) : pays K A B c := by
  obtain ⟨E, he⟩ := H.pairedMatching hs hn
  refine ⟨fun v => S v ∨ M v, C ++ E, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    apply (H.cover v).mpr
    exact hv.elim (fun h => .inl (hsub v h)) (fun h => .inr (.inr (.inl h)))
  · intro v hv
    by_cases ht : T v
    · obtain ⟨w, hw, ha⟩ := H.tipMid v ht
      exact ⟨w, .inr hw, ha⟩
    have hr : W v ∨ L v ∨ M v := by
      rcases (H.cover v).mp hv with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact False.elim (ht h)
    obtain ⟨w, hw, ha⟩ := hdom v hr
    exact ⟨w, .inl hw, ha⟩
  · apply joinMatching hC.1 he.valid
    intro v h₁ h₂
    rcases hC.2 v h₁ with hw | hl <;> rcases saturatedEnd he h₂ with ht | hm
    · exact H.tipOut v ht hw
    · exact H.midOut v hm hw
    · exact H.lt v hl ht
    · exact H.lm v hl hm
  · intro v hv
    apply (H.cover v).mpr
    rw [endsAppend, List.mem_append] at hv
    rcases hv with h | h
    · exact (hC.2 v h).elim Or.inl (fun hl => .inr (.inl hl))
    · exact .inr (.inr (or_comm.mp (saturatedEnd he h)))
  · have hle := sz_or_le K S M
    have hlen := he.size
    rw [List.length_append]
    omega

theorem allRoots (H : Fringe A W B L M T) (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) {c : Nat} (C : List (V × V))
    (hdom : ∀ v, W v → ∃ w, W w ∧ A v w)
    (hC : localMatch A (fun v => W v ∨ L v) C)
    (hcost : c + 3 * sz K W ≤ sz K B + 3 * C.length) : pays K A B c := by
  refine H.offer hs hn W C (fun _ h => h) ?_ hC hcost
  intro v hv
  exact hv.elim (hdom v) (fun h => h.elim (H.leafRoot v) (H.midRoot v))

end Fringe


/-! ## A path on three vertices as the prescribed set -/

/-- The predicate that v equals at least one of a, b and e. -/
def trio (a b e v : V) := v = a ∨ v = b ∨ v = e

theorem singleEdge {a b : V} (ha : W a) (hb : W b) (hab : A a b) (hne : a ≠ b) :
    localMatch A W [(a,b)] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu
    have eq := List.mem_singleton.mp hu
    subst u
    exact hab
  · change [a,b].Nodup
    simp [hne]
  · intro v hv
    change v ∈ [a,b] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb

theorem twoEdges {a b e l : V} (ha : W a) (hb : W b) (he : W e)
    (hl : L l) (hlo : ¬ W l) (hla : A l a) (hbe : A b e)
    (hab : a ≠ b) (hae : a ≠ e) (hbe' : b ≠ e) :
    localMatch A (fun v => W v ∨ L v) [(l,a),(b,e)] := by
  have h₁ := singleEdge (W := fun v => W v ∨ L v) (.inr hl) (.inl ha) hla
    (fun eq => hlo (eq.symm ▸ ha))
  have h₂ := singleEdge (W := fun v => W v ∨ L v) (.inl hb) (.inl he) hbe hbe'
  show localMatch A (fun v => W v ∨ L v) ([(l,a)] ++ [(b,e)])
  constructor
  · apply joinMatching h₁.1 h₂.1
    intro v hv hw
    change v ∈ [l,a] at hv
    change v ∈ [b,e] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
    rcases hv with h | h <;> rcases hw with k | k
    · exact hlo ((h.symm.trans k).symm ▸ hb)
    · exact hlo ((h.symm.trans k).symm ▸ he)
    · exact hab (h.symm.trans k)
    · exact hae (h.symm.trans k)
  · intro v hv
    rw [endsAppend, List.mem_append] at hv
    exact hv.elim (h₁.2 v) (h₂.2 v)

theorem sizeTrio (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    {a b e : V} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    sz K (trio a b e) = 3 := by
  unfold trio
  have hd : ∀ v, v = a → ¬ (v = b ∨ v = e) :=
    fun _ h k => k.elim (fun h' => hab (h.symm.trans h')) (fun h' => hae (h.symm.trans h'))
  rw [sz_or K (fun v => v = a) (fun v => v = b ∨ v = e) hd,
    sz_singleton K hn hc a, sz_pairPoints K hn hc hbe]

/-- A P3 with any number of short branches pays at least zero, and
pays at least one whenever it contains more than three vertices. -/
theorem pathPiece (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) {a b e : V}
    (hba : A b a) (hbe : A b e) (hae : a ≠ e)
    (H : Fringe A (trio a b e) B L M T)
    {c : Nat} (hc1 : c ≤ 1) (hcB : 3 + c ≤ sz K B) : pays K A B c := by
  have hab : a ≠ b := by intro eq; subst a; exact hi b hba
  have hne : b ≠ e := by intro eq; subst e; exact hi b hbe
  have hw := sizeTrio hn hc hab hae hne
  have wa : trio a b e a := .inl rfl
  have wb : trio a b e b := .inr (.inl rfl)
  have we : trio a b e e := .inr (.inr rfl)
  have near : ∀ v, trio a b e v → ∃ w, trio a b e w ∧ A v w := by
    rintro v (rfl | rfl | rfl)
    · exact ⟨b, wb, hs _ _ hba⟩
    · exact ⟨a, wa, hba⟩
    · exact ⟨b, wb, hs _ _ hbe⟩
  have edge : localMatch A (fun v => trio a b e v ∨ L v) [(b,e)] :=
    singleEdge (.inl wb) (.inl we) hbe hne
  by_cases hex : ∃ l, L l ∧ (A l a ∨ A l e)
  · obtain ⟨l, hl, h | h⟩ := hex
    · exact H.allRoots hs hn [(l,a),(b,e)] near
        (twoEdges wa wb we hl (H.leafOut l hl) h hbe hab hae hne)
        (by simp only [List.length_cons, List.length_nil]; omega)
    · exact H.allRoots hs hn [(l,e),(b,a)] near
        (twoEdges we wb wa hl (H.leafOut l hl) h hba hne.symm hae.symm hab.symm)
        (by simp only [List.length_cons, List.length_nil]; omega)
  by_cases hmany : 2 ≤ sz K M
  · have hsize := H.sizeLower hs hn hc
    exact H.allRoots hs hn [(b,e)] near edge
      (by simp only [List.length_cons, List.length_nil]; omega)
  have lone : ∀ u v, M u → M v → u = v := by
    intro u v hu hv
    apply Classical.byContradiction
    intro hne'
    have h := sz_mono K (P := fun x => x = u ∨ x = v) (Q := M)
      (fun _ hx => hx.elim (fun he => he.symm ▸ hu) (fun he => he.symm ▸ hv))
    rw [sz_pairPoints K hn hc hne'] at h
    exact hmany h
  have pick : ∃ p, (p = a ∨ p = e) ∧ ∀ v, M v → A v p ∨ A v b := by
    by_cases yes : ∃ u, M u ∧ A u a
    · obtain ⟨u, hu, ha⟩ := yes
      exact ⟨a, .inl rfl, fun v hv => .inl (lone u v hu hv ▸ ha)⟩
    · refine ⟨e, .inr rfl, ?_⟩
      intro v hv
      obtain ⟨r, hr, he⟩ := H.midRoot v hv
      rcases hr with rfl | rfl | rfl
      · exact False.elim (yes ⟨v, hv, he⟩)
      · exact .inr he
      · exact .inl he
  obtain ⟨p, hp, hm⟩ := pick
  have wp : trio a b e p := hp.elim (fun h => h.symm ▸ wa) (fun h => h.symm ▸ we)
  have hbp : A b p := hp.elim (fun h => h.symm ▸ hba) (fun h => h.symm ▸ hbe)
  have hpb : p ≠ b := by intro he; subst p; exact hi b hbp
  refine H.offer hs hn (fun v => v = p ∨ v = b) [(b,e)] ?_ ?_ edge ?_
  · intro v hv
    exact hv.elim (fun h => h.symm ▸ wp) (fun h => h.symm ▸ wb)
  · intro v hv
    rcases hv with h | h | h
    · rcases h with rfl | rfl | rfl
      · exact ⟨b, .inr rfl, hs _ _ hba⟩
      · exact ⟨p, .inl rfl, hbp⟩
      · exact ⟨b, .inr rfl, hs _ _ hbe⟩
    · obtain ⟨r, hr, he⟩ := H.leafRoot v h
      rcases hr with hr | hr | hr <;> subst r
      · exact False.elim (hex ⟨v, h, .inl he⟩)
      · exact ⟨b, .inr rfl, he⟩
      · exact False.elim (hex ⟨v, h, .inr he⟩)
    · exact (hm v h).elim (fun h => ⟨p, .inl rfl, h⟩) (fun h => ⟨b, .inr rfl, h⟩)
  · rw [sz_pairPoints K hn hc hpb]
    simp only [List.length_cons, List.length_nil]
    omega

theorem residualSub (A : V → V → Prop) (X W : V → Prop) :
    ∀ v, remainder A X W v → X v := fun _ h => (aliveSub h).1

theorem nonnegative (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (h : large A X) : pays K A X 0 := by
  have aux : ∀ n : Nat, ∀ U : V → Prop, sz K U = n → large A U → pays K A U 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro U hnU hu
      by_cases hex : ∃ v, U v
      · obtain ⟨v, hv⟩ := hex
        have hex' : ∃ b, Fork A U b := by
          rcases hu v hv with hf | ⟨_, b, _, hf⟩
          · exact ⟨v, hf⟩
          · exact ⟨b, hf⟩
        obtain ⟨b, hb, a, e, ha, he, hba, hbe, hae⟩ := hex'
        let W := trio a b e
        let Y := remainder A U W
        have hw : ∀ x, W x → U x := by
          rintro x (rfl | rfl | rfl)
          · exact ha
          · exact hb
          · exact he
        have hy : ∀ x, Y x → U x := residualSub A U W
        obtain ⟨L, M, T, H⟩ := splitFringe hs hi hu hw
        have hab : a ≠ b := by intro eq; subst a; exact hi b hba
        have hne : b ≠ e := by intro eq; subst e; exact hi b hbe
        have htri : sz K W = 3 := sizeTrio hn hc hab hae hne
        have hbnd : sz K W ≤ sz K (outside U Y) := sz_mono K H.rootSub
        have hpart := sz_split K U Y
        have heq : ∀ x, (U x ∧ Y x) ↔ Y x := fun x =>
          ⟨And.right, fun hx => ⟨hy x hx, hx⟩⟩
        rw [sz_congr K (P := fun x => U x ∧ Y x) (Q := Y) heq] at hpart
        change sz K Y + sz K (outside U Y) = sz K U at hpart
        have hlt : sz K Y < n := by omega
        have hy' : large A Y := aliveLarge hs (outside U W)
        have pay : pays K A (outside U Y) 0 :=
          pathPiece (B := outside U Y) hs hi hn hc hba hbe hae H (by decide) (by omega)
        exact payJoin hy pay (ih (sz K Y) hlt Y rfl hy')
      · refine ⟨fun _ => False, [], ⟨fun _ hv => False.elim hv,
          fun x hx => False.elim (hex ⟨x, hx⟩)⟩, ⟨⟨?_, List.nodup_nil⟩, ?_⟩, ?_⟩
        · intro e he
          cases he
        · intro x hx
          cases hx
        · rw [sz_empty] <;> omega
  exact aux _ X rfl h


/-! ## Embedding the seven roots in the original graph -/

open Core

/-- The set of vertices attained by the map f. -/
def rangeOf (f : R → V) (v : V) := ∃ r, f r = v

/-- An injective map of the seven roots that preserves all core edges. -/
structure RootCopy (A : V → V → Prop) (f : Root → V) : Prop where
  /-- Distinct roots have distinct images under f. -/
  inj : ∀ x y, f x = f y → x = y
  /-- The map f sends each edge of the core to an edge of A. -/
  edges : ∀ x y, Core.adj x y → A (f x) (f y)

theorem slots (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (h : Small.LargeClique K A X) (hx : X x) :
    ∃ p : Slot → V, p .tip = x ∧ (∀ i, X (p i)) ∧
      (∀ i j, p i = p j → i = j) ∧ (∀ i j, i ≠ j → A (p i) (p j)) := by
  have h3 := h.2
  have hy : ∃ y, X y ∧ x ≠ y := by
    apply Classical.byContradiction
    intro hno
    have hle := sz_mono K (P := X) (Q := fun v => v = x)
      (fun v hv => Classical.byContradiction (fun hne => hno ⟨v, hv, Ne.symm hne⟩))
    rw [sz_singleton K hn hc] at hle
    omega
  obtain ⟨y, hy, hxy⟩ := hy
  have hz : ∃ z, X z ∧ x ≠ z ∧ y ≠ z := by
    apply Classical.byContradiction
    intro hno
    have hle := sz_mono K (P := X) (Q := fun v => v = x ∨ v = y) (by
      intro v hv
      by_cases h₁ : v = x
      · exact .inl h₁
      · exact .inr (Classical.byContradiction (fun h₂ => hno ⟨v, hv, Ne.symm h₁, Ne.symm h₂⟩)))
    rw [sz_pairPoints K hn hc hxy] at hle
    omega
  obtain ⟨z, hz, hxz, hyz⟩ := hz
  let p : Slot → V
    | .tip => x
    | .x => y
    | .y => z
  have hp : ∀ i, X (p i) := by
    intro i
    cases i
    · exact hx
    · exact hy
    · exact hz
  have hi : ∀ i j, p i = p j → i = j := by
    intro i j
    cases i <;> cases j <;> simp [p, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  refine ⟨p, rfl, hp, hi, ?_⟩
  intro i j hij
  exact Classical.byContradiction (fun he =>
    h.1 _ _ (hp i) (hp j) ⟨fun h' => hij (hi i j h'), he⟩)

theorem fromJoined (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (H : Small.JoinedPair K A z X Y) :
    ∃ f : Root → V, f .z = z ∧ RootCopy A f := by
  obtain ⟨a, ha, hza⟩ := H.touchesLeft
  obtain ⟨b, hb, hzb⟩ := H.touchesRight
  obtain ⟨p, hpa, hp, hpi, hpe⟩ := slots hn hc H.pair.left ha
  obtain ⟨q, hqb, hq, hqi, hqe⟩ := slots hn hc H.pair.right hb
  let side : Bool → Slot → V
    | false => p
    | true => q
  have out : ∀ s i, side s i ≠ z := by
    intro s i he
    cases s
    · exact H.outLeft (he ▸ (show X (side false i) from hp i))
    · exact H.outRight (he ▸ (show Y (side true i) from hq i))
  have sep : ∀ i j, p i ≠ q j := by
    intro i j eq
    exact H.pair.disjoint (p i) (hp i) (eq.symm ▸ hq j)
  have inj : ∀ s t i j, side s i = side t j → Root.side s i = Root.side t j := by
    intro s t i j he
    cases s <;> cases t
    · exact congrArg (Root.side false) (hpi i j he)
    · exact False.elim (sep i j he)
    · exact False.elim (sep j i he.symm)
    · exact congrArg (Root.side true) (hqi i j he)
  have center : ∀ s, A z (side s .tip) := by
    intro s
    cases s
    · exact (show A z (p .tip) by rw [hpa]; exact hza)
    · exact (show A z (q .tip) by rw [hqb]; exact hzb)
  let f : Root → V
    | .z => z
    | .side s i => side s i
  refine ⟨f, rfl, ⟨?_, ?_⟩⟩
  · intro u v he
    cases u with
    | z =>
      cases v with
      | z => rfl
      | side t j => exact False.elim (out t j he.symm)
    | side s i =>
      cases v with
      | z => exact False.elim (out s i he)
      | side t j => exact inj s t i j he
  · intro u v he
    cases u with
    | z =>
      cases v with
      | z => cases he
      | side t j =>
        change decide (j = Slot.tip) = true at he
        have hj := of_decide_eq_true he
        subst j
        exact center t
    | side s i =>
      cases v with
      | z =>
        change decide (i = Slot.tip) = true at he
        have hi := of_decide_eq_true he
        subst i
        exact hs _ _ (center s)
      | side t j =>
        change decide (s = t ∧ i ≠ j) = true at he
        obtain ⟨ht, hij⟩ := of_decide_eq_true he
        subst t
        cases s
        · exact hpe i j hij
        · exact hqe i j hij

theorem RootCopy.fork {f : Root → V} (h : RootCopy A f) :
    Fork A (fun _ => True) (f .z) := by
  refine ⟨True.intro, f (.side false .tip), f (.side true .tip), True.intro, True.intro,
    h.edges .z (.side false .tip) rfl, h.edges .z (.side true .tip) rfl, ?_⟩
  intro he
  have hn := h.inj (.side false .tip) (.side true .tip) he
  cases hn

/-! ## Turning the fringe into a genuine indexed decoration -/

theorem subtypeList (K : List V) (hn : K.Nodup) (P : V → Prop) :
    ∃ D : List {v // P v}, D.Nodup ∧ ∀ d, d ∈ D ↔ d.val ∈ K := by
  induction K with
  | nil => exact ⟨[], List.nodup_nil, by simp⟩
  | cons v K ih =>
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨D, hd, hm⟩ := ih hn'
    by_cases hv : P v
    · let d : {v // P v} := ⟨v, hv⟩
      refine ⟨d :: D, List.nodup_cons.mpr ⟨fun h => hnot ((hm d).mp h), hd⟩, ?_⟩
      intro e
      rw [List.mem_cons, List.mem_cons, hm]
      constructor
      · exact fun h => h.elim (fun he => .inl (congrArg Subtype.val he)) Or.inr
      · exact fun h => h.elim (fun he => .inl (Subtype.ext he)) Or.inr
    · refine ⟨D, hd, ?_⟩
      intro e
      rw [hm, List.mem_cons]
      have he : e.val ≠ v := fun h => hv (h ▸ e.property)
      exact ⟨Or.inr, fun h => h.elim (fun h' => False.elim (he h')) id⟩

/-- An injective map preserving every decoration edge and having image exactly B. -/
structure Placed {I J : Type} (d : Decoration I J) (A : V → V → Prop)
    (B : V → Prop) (g : Vertex I J → V) : Prop where
  /-- Distinct vertices of the decorated graph have distinct images under g. -/
  inj : ∀ x y, g x = g y → x = y
  /-- The map g sends each edge of the decorated graph to an edge of A. -/
  edges : ∀ x y, d.adj x y → A (g x) (g y)
  /-- The image of g is exactly the set B. -/
  cover : ∀ v, B v ↔ rangeOf g v

theorem chooseRoot {f : Root → V} (P : V → Prop)
    (h : ∀ v, P v → ∃ r, rangeOf f r ∧ A v r) :
    ∃ g : {v // P v} → Root, ∀ v, A v.val (f (g v)) := by
  have aux : ∀ v : {v // P v}, ∃ r, A v.val (f r) := by
    intro v
    obtain ⟨u, ⟨r, hr⟩, ha⟩ := h v.val v.property
    exact ⟨r, by rw [hr]; exact ha⟩
  exact ⟨fun v => Classical.choose (aux v), fun v => Classical.choose_spec (aux v)⟩

theorem decorate (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) {f : Root → V} (h : RootCopy A f)
    (H : Fringe A (rangeOf f) B L M T) :
    ∃ (d : Decoration {v // L v} {v // M v})
      (g : Vertex {v // L v} {v // M v} → V),
      Placed d A B g ∧ ∀ r, g (.base r) = f r := by
  obtain ⟨D, hd, hD⟩ := subtypeList K hn L
  obtain ⟨J, hj, hJ⟩ := subtypeList K hn M
  obtain ⟨lr, hlr⟩ := chooseRoot L H.leafRoot
  obtain ⟨mr, hmr⟩ := chooseRoot M H.midRoot
  let d : Decoration {v // L v} {v // M v} :=
    ⟨D, J, hd, hj, fun i => (hD i).mpr (hc i.val), fun j => (hJ j).mpr (hc j.val), lr, mr⟩
  let t : {v // M v} → V := fun j => Classical.choose (H.midTip j.val j.property)
  have ht : ∀ j, T (t j) ∧ A j.val (t j) :=
    fun j => Classical.choose_spec (H.midTip j.val j.property)
  have ti : ∀ i j, t i = t j → i = j := by
    intro i j eq
    apply Subtype.ext
    refine H.uniqueMid (t i) (ht i).1 i.val j.val i.property j.property (hs _ _ (ht i).2) ?_
    rw [eq]
    exact hs _ _ (ht j).2
  let g : Vertex {v // L v} {v // M v} → V
    | .base r => f r
    | .leaf i => i.val
    | .middle j => j.val
    | .terminal j => t j
  have wr : ∀ r, rangeOf f (f r) := fun r => ⟨r, rfl⟩
  have dl : ∀ r (i : {v // L v}), f r ≠ i.val :=
    fun r i eq => H.leafOut i.val i.property ⟨r, eq⟩
  have dm : ∀ r (j : {v // M v}), f r ≠ j.val :=
    fun r j eq => H.midOut j.val j.property ⟨r, eq⟩
  have dt : ∀ r j, f r ≠ t j := fun r j eq => H.tipOut (t j) (ht j).1 ⟨r, eq⟩
  have lm : ∀ (i : {v // L v}) (j : {v // M v}), i.val ≠ j.val :=
    fun i j eq => H.lm i.val i.property (eq.symm ▸ j.property)
  have lt : ∀ (i : {v // L v}) j, i.val ≠ t j :=
    fun i j eq => H.lt i.val i.property (eq.symm ▸ (ht j).1)
  have mt : ∀ (i : {v // M v}) j, i.val ≠ t j :=
    fun i j eq => H.mt i.val i.property (eq.symm ▸ (ht j).1)
  refine ⟨d, g, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro u v he
    cases u with
    | base r =>
      cases v with
      | base s => exact congrArg Vertex.base (h.inj r s he)
      | leaf i => exact False.elim (dl r i he)
      | middle j => exact False.elim (dm r j he)
      | terminal j => exact False.elim (dt r j he)
    | leaf i =>
      cases v with
      | base r => exact False.elim (dl r i he.symm)
      | leaf j => exact congrArg Vertex.leaf (Subtype.ext he)
      | middle j => exact False.elim (lm i j he)
      | terminal j => exact False.elim (lt i j he)
    | middle i =>
      cases v with
      | base r => exact False.elim (dm r i he.symm)
      | leaf j => exact False.elim (lm j i he.symm)
      | middle j => exact congrArg Vertex.middle (Subtype.ext he)
      | terminal j => exact False.elim (mt i j he)
    | terminal i =>
      cases v with
      | base r => exact False.elim (dt r i he.symm)
      | leaf j => exact False.elim (lt j i he.symm)
      | middle j => exact False.elim (mt j i he.symm)
      | terminal j => exact congrArg Vertex.terminal (ti i j he)
  · intro u v he
    cases u with
    | base r =>
      cases v with
      | base s => exact h.edges r s he
      | leaf i =>
        change lr i = r at he
        subst r
        exact hs _ _ (hlr i)
      | middle j =>
        change mr j = r at he
        subst r
        exact hs _ _ (hmr j)
      | terminal _ => cases he
    | leaf i =>
      cases v with
      | base r =>
        change lr i = r at he
        subst r
        exact hlr i
      | leaf _ => cases he
      | middle _ => cases he
      | terminal _ => cases he
    | middle j =>
      cases v with
      | base r =>
        change mr j = r at he
        subst r
        exact hmr j
      | leaf _ => cases he
      | middle _ => cases he
      | terminal k =>
        change j = k at he
        subst k
        exact (ht j).2
    | terminal k =>
      cases v with
      | middle j =>
        change j = k at he
        subst k
        exact hs _ _ (ht j).2
      | base _ => cases he
      | leaf _ => cases he
      | terminal _ => cases he
  · intro v
    rw [H.cover]
    constructor
    · rintro (⟨r, hr⟩ | hl | hm | ht')
      · exact ⟨.base r, hr⟩
      · exact ⟨.leaf ⟨v, hl⟩, rfl⟩
      · exact ⟨.middle ⟨v, hm⟩, rfl⟩
      · obtain ⟨m, hm, he⟩ := H.tipMid v ht'
        let j : {v // M v} := ⟨m, hm⟩
        exact ⟨.terminal j, H.uniqueTip m hm (t j) v (ht j).1 ht' (ht j).2 (hs _ _ he)⟩
    · rintro ⟨u, rfl⟩
      cases u with
      | base r => exact .inl (wr r)
      | leaf i => exact .inr (.inl i.property)
      | middle j => exact .inr (.inr (.inl j.property))
      | terminal j => exact .inr (.inr (.inr (ht j).1))


theorem imageCard {U : Type} (D : List U) (hd : D.Nodup) (hD : ∀ v, v ∈ D)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (g : U → V) (hi : ∀ x y, g x = g y → x = y)
    (S : U → Prop) : sz K (image g S) = sz D S := by
  classical
  let Z := D.filter (fun x => decide (S x))
  have hz : Z.Nodup := List.Nodup.sublist List.filter_sublist hd
  have hm : ∀ x, x ∈ Z ↔ S x := by
    intro x
    simp [Z, hD x]
  have left : sz K (image g S) = sz K (fun y => y ∈ Z.map g) := by
    apply sz_congr
    intro y
    constructor
    · rintro ⟨x, hx, he⟩
      exact List.mem_map.mpr ⟨x, (hm x).mpr hx, he⟩
    · intro h
      obtain ⟨x, hx, he⟩ := List.mem_map.mp h
      exact ⟨x, (hm x).mp hx, he⟩
  have right : sz D S = sz D (fun x => x ∈ Z) := sz_congr D (fun x => (hm x).symm)
  rw [left, right, sizeOfList K hn hc _ (mapNodup Z hz g hi),
    sizeOfList D hd hD Z hz, List.length_map]

theorem Placed.pay {I J : Type} {d : Decoration I J} {g : Vertex I J → V}
    (P : Placed d A B g) (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    {gamma mu c : Nat} (hg : hasTotalDomination d.vertices d.adj gamma)
    (hm : hasMatchingNumber d.adj mu)
    (hcost : (c : Int) ≤ Arithmetic.deficit d.vertices.length gamma mu) : pays K A B c := by
  obtain ⟨S, ht, hs⟩ := hg.1
  obtain ⟨E, he, hlen⟩ := hm.1
  have hsize : sz K B = d.vertices.length := by
    have h : ∀ v, B v ↔ image g (fun _ => True) v := by
      intro v
      rw [P.cover]
      exact ⟨fun ⟨u, hu⟩ => ⟨u, True.intro, hu⟩, fun ⟨u, _, hu⟩ => ⟨u, hu⟩⟩
    rw [sz_congr K (P := B) (Q := image g (fun _ => True)) h,
      imageCard d.vertices d.enumNodup d.enumCover hn hc g P.inj, sz_univ]
  refine ⟨image g S, E.map (mapEdge g), ⟨?_, ?_⟩,
    ⟨mapMatching g P.inj P.edges he, ?_⟩, ?_⟩
  · rintro v ⟨u, _, hu⟩
    exact (P.cover v).mpr ⟨u, hu⟩
  · intro v hv
    obtain ⟨u, rfl⟩ := (P.cover v).mp hv
    obtain ⟨w, hw, ha⟩ := ht u
    exact ⟨g w, ⟨w, hw, rfl⟩, P.edges u w ha⟩
  · intro v hv
    rw [mapEnds] at hv
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hv
    exact (P.cover v).mpr ⟨u, hu⟩
  · rw [imageCard d.vertices d.enumNodup d.enumCover hn hc g P.inj, hs,
      hsize, List.length_map, hlen]
    unfold Arithmetic.deficit at hcost
    omega

/-- The component meeting the roots is represented by a sparse decoration.
All other vertices are precisely the vertices lying on three-vertex
paths after removal of the roots. Extra edges have not been ruled out. -/
theorem reduction (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A)
    {f : Root → V} (h : RootCopy A f) :
    let Y := remainder A (fun _ => True) (rangeOf f)
    large A Y ∧ pays K A Y 0 ∧
      ∃ (I J : Type) (d : Decoration I J) (g : Vertex I J → V),
        Placed d A (outside (fun _ => True) Y) g ∧ ∀ r, g (.base r) = f r := by
  have hu := connectedLarge hs conn h.fork
  have hy := aliveLarge hs (outside (fun _ => True) (rangeOf f))
  obtain ⟨L, M, T, H⟩ := splitFringe hs hi hu (W := rangeOf f) (fun _ _ => True.intro)
  obtain ⟨d, g, P, hr⟩ := decorate hs hn hc h H
  exact ⟨hy, nonnegative hs hi hn hc hy, {v // L v}, {v // M v}, d, g, P, hr⟩

/-- Any decoration placed on the complement of a large remainder gives
a valid lower bound for the original graph. A strict gain on either
side is incompatible with equality. -/
theorem placedBound (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu)
    {I J : Type} {d : Decoration I J} {g : Vertex I J → V}
    (P : Placed d A (outside (fun _ => True) Y) g) {c : Nat} (hy : pays K A Y c) :
    7 + (c : Int) ≤ Arithmetic.deficit K.length gamma mu ∧
    (Arithmetic.deficit K.length gamma mu = 7 →
      ∃ a b, hasTotalDomination d.vertices d.adj a ∧ hasMatchingNumber d.adj b ∧
        Arithmetic.deficit d.vertices.length a b = 7 ∧ d.equalityData a b) := by
  obtain ⟨_, _, _, _, _, _, a, b, ha, hb, hd, heq⟩ := lemmaFive d
  have transfer : ∀ n : Nat, (n : Int) ≤ Arithmetic.deficit d.vertices.length a b →
      ((n + c : Nat) : Int) ≤ Arithmetic.deficit K.length gamma mu := by
    intro n h
    exact payGlobal (payJoin (fun _ _ => True.intro) (P.pay hn hc ha hb h) hy) hg hm
  have h₇ := transfer 7 hd
  refine ⟨by omega, ?_⟩
  intro eq
  have same : Arithmetic.deficit d.vertices.length a b = 7 := by
    by_cases h' : (8 : Int) ≤ Arithmetic.deficit d.vertices.length a b
    · have h₈ := transfer 8 h'
      omega
    · omega
  exact ⟨a, b, ha, hb, same, heq same⟩

theorem copyBound (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A)
    {f : Root → V} (h : RootCopy A f)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    7 ≤ Arithmetic.deficit K.length gamma mu := by
  obtain ⟨_, hy, _, _, d, g, P, _⟩ := reduction hs hi hn hc conn h
  have hb := (placedBound hn hc hg hm P hy).1
  omega

theorem joinedBound (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A)
    (H : Small.JoinedPair K A z X Y)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    7 ≤ Arithmetic.deficit K.length gamma mu := by
  obtain ⟨f, _, h⟩ := fromJoined hs hn hc H
  exact copyBound hs hi hn hc conn h hg hm

/-- The f = 1, ell ≥ 2 branch of Theorem 1, with no remaining
graph-theoretic estimates as inputs. -/
theorem uniqueBound (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A)
    {gamma mu ell : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu)
    (hf : hasMinFrequency K A ell 1) (he : 2 ≤ ell) :
    7 ≤ Arithmetic.deficit K.length gamma mu := by
  obtain ⟨z, S, T, _, H⟩ := Small.uniqueCore hn hc hs hi hg hf he
  exact joinedBound hs hi hn hc conn H hg hm


/-! ## Strict improvement across an edge joining two bare triples -/

/-- The set W consists of a center and two distinct neighbors of that center. -/
def Triple (A : V → V → Prop) (W : V → Prop) : Prop :=
  ∃ a b e, W = trio a b e ∧ A b a ∧ A b e ∧ a ≠ e

theorem Triple.size (H : Triple A W) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) : sz K W = 3 := by
  obtain ⟨a, b, e, rfl, hba, hbe, hae⟩ := H
  have hab : a ≠ b := by intro h; subst a; exact hi b hba
  have hne : b ≠ e := by intro h; subst e; exact hi b hbe
  exact sizeTrio hn hc hab hae hne

theorem throughVertex (hs : ∀ a b, A a b → A b a) (h : alive A X x) :
    ∃ W, Triple A W ∧ W x ∧ ∀ v, W v → X v := by
  have through : ∃ a b e, X a ∧ X b ∧ X e ∧ A b a ∧ A b e ∧ a ≠ e ∧ trio a b e x := by
    rcases h with ⟨hx, a, e, ha, he, h₁, h₂, hne⟩ |
      ⟨hx, b, hxb, hb, a, e, ha, he, h₁, h₂, hne⟩
    · exact ⟨a, x, e, ha, hx, he, h₁, h₂, hne, .inr (.inl rfl)⟩
    · by_cases heq : x = a
      · exact ⟨a, b, e, ha, hb, he, h₁, h₂, hne, .inl heq⟩
      · exact ⟨x, b, a, hx, hb, ha, hs _ _ hxb, h₁, heq, .inl rfl⟩
  obtain ⟨a, b, e, ha, hb, he, hba, hbe, hae, hx⟩ := through
  refine ⟨trio a b e, ⟨a, b, e, rfl, hba, hbe, hae⟩, hx, ?_⟩
  rintro v (h | h | h) <;> subst v
  · exact ha
  · exact hb
  · exact he

/-- Every vertex of W other than x is adjacent to x. -/
def seesOthers (A : V → V → Prop) (W : V → Prop) (x : V) :=
  ∀ v, W v → v ≠ x → A v x

/-- A total dominating pair with x in W and an edge in W avoiding x unless all others see x. -/
def choices (K : List V) (A : V → V → Prop) (W : V → Prop) (x : V) :=
  ∃ S E, localTotal A W S ∧ S x ∧ sz K S = 2 ∧ localMatch A W E ∧
    E.length = 1 ∧ (seesOthers A W x ∨ x ∉ endpoints E)

theorem orientedChoices (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) {a b e : V} (hba : A b a)
    (hbe : A b e) (hae : a ≠ e) (hx : x = a ∨ x = b) :
    choices K A (trio a b e) x := by
  have hab : a ≠ b := by intro h; subst a; exact hi b hba
  have hne : b ≠ e := by intro h; subst e; exact hi b hbe
  refine ⟨fun v => v = a ∨ v = b, [(b,e)], ⟨?_, ?_⟩, hx, sz_pairPoints K hn hc hab,
    singleEdge (.inr (.inl rfl)) (.inr (.inr rfl)) hbe hne, rfl, ?_⟩
  · intro v hv
    exact hv.elim Or.inl (fun h => .inr (.inl h))
  · rintro v (h | h | h) <;> subst v
    · exact ⟨b, .inr rfl, hs _ _ hba⟩
    · exact ⟨a, .inl rfl, hba⟩
    · exact ⟨b, .inr rfl, hs _ _ hbe⟩
  · rcases hx with h | h
    · right
      rw [h]
      change a ∉ [b,e]
      simp [hab, hae]
    · left
      rw [h]
      rintro v (h' | h' | h') hv <;> subst v
      · exact hs _ _ hba
      · exact False.elim (hv rfl)
      · exact hs _ _ hbe

theorem Triple.choicesAt (H : Triple A W) (hs : ∀ a b, A a b → A b a)
    (hi : ∀ a, ¬ A a a) (hn : K.Nodup) (hc : ∀ v, v ∈ K) (hx : W x) :
    choices K A W x := by
  obtain ⟨a, b, e, rfl, hba, hbe, hae⟩ := H
  rcases hx with h | h | h
  · exact orientedChoices hs hi hn hc hba hbe hae (.inl h)
  · exact orientedChoices hs hi hn hc hba hbe hae (.inr h)
  · have eq : trio a b e = trio e b a := by
      funext v
      apply propext
      constructor <;> rintro (h | h | h)
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl h
    rw [eq]
    exact orientedChoices hs hi hn hc hbe hba hae.symm (.inl h)

theorem savedSelection (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (hx : W x) (ha : seesOthers A W x) {Q : V → Prop}
    (hq : localTotal A Y Q) (hy : Q y) (hsz : sz K Q = 2) (he : A x y) :
    ∃ S, localTotal A (fun v => W v ∨ Y v) S ∧ sz K S ≤ 3 := by
  refine ⟨fun v => v = x ∨ Q v, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    exact hv.elim (fun h => .inl (h.symm ▸ hx)) (fun h => .inr (hq.1 v h))
  · intro v hv
    rcases hv with h | h
    · by_cases eq : v = x
      · subst v
        exact ⟨y, .inr hy, he⟩
      · exact ⟨x, .inl rfl, ha v h eq⟩
    · obtain ⟨u, hu, e⟩ := hq.2 v h
      exact ⟨u, .inr hu, e⟩
  · have h := sz_or_le K (fun v => v = x) Q
    rw [sz_singleton K hn hc, hsz] at h
    exact h


theorem joinTriples (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (hw : Triple A W) (hy : Triple A Y)
    (hd : ∀ v, W v → ¬ Y v) (hx : W x) (hz : Y z) (he : A x z) :
    pays K A (fun v => W v ∨ Y v) 1 := by
  obtain ⟨S, E, ht, hxS, hS, hem, hl, hf⟩ := hw.choicesAt hs hi hn hc hx
  obtain ⟨Q, F, hu, hzQ, hQ, hfm, hk, hg⟩ := hy.choicesAt hs hi hn hc hz
  let U := fun v => W v ∨ Y v
  have sizeU : sz K U = 6 := by
    unfold U
    rw [sz_or K W Y hd, hw.size hi hn hc, hy.size hi hn hc]
  have hEF : localMatch A U (E ++ F) := by
    refine ⟨joinMatching hem.1 hfm.1 (fun v h h' => hd v (hem.2 v h) (hfm.2 v h')), ?_⟩
    intro v hv
    rw [endsAppend, List.mem_append] at hv
    exact hv.elim (fun h => .inl (hem.2 v h)) (fun h => .inr (hfm.2 v h))
  have save : (∃ D, localTotal A U D ∧ sz K D ≤ 3) → pays K A U 1 := by
    rintro ⟨D, hD, hnD⟩
    refine ⟨D, E ++ F, hD, hEF, ?_⟩
    rw [sizeU, List.length_append, hl, hk]
    omega
  change pays K A U 1
  rcases hf with ha | hfree
  · exact save (savedSelection hn hc hx ha hu hzQ hQ he)
  rcases hg with ha | hfree'
  · have eq : U = fun v => Y v ∨ W v := funext (fun _ => propext or_comm)
    apply save
    rw [eq]
    exact savedSelection hn hc hz ha ht hxS hS (hs _ _ he)
  have hne : x ≠ z := by intro h; subst x; exact hi z he
  have hxU : U x := .inl hx
  have hzU : U z := .inr hz
  have hbridge := singleEdge hxU hzU he hne
  have fresh : ∀ v, v ∈ endpoints [(x,z)] → v ∈ endpoints (E ++ F) → False := by
    intro v hv hm
    change v ∈ [x,z] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [endsAppend, List.mem_append] at hm
    rcases hv with h | h
    · subst v
      exact hm.elim hfree (fun h => hd x hx (hfm.2 x h))
    · subst v
      exact hm.elim (fun h => hd z (hem.2 z h) hz) hfree'
  refine ⟨fun v => S v ∨ Q v, [(x,z)] ++ (E ++ F), ⟨?_, ?_⟩,
    ⟨joinMatching hbridge.1 hEF.1 fresh, ?_⟩, ?_⟩
  · intro v hv
    exact hv.elim (fun h => .inl (ht.1 v h)) (fun h => .inr (hu.1 v h))
  · intro v hv
    rcases hv with h | h
    · obtain ⟨w, hw, he⟩ := ht.2 v h
      exact ⟨w, .inl hw, he⟩
    · obtain ⟨w, hw, he⟩ := hu.2 v h
      exact ⟨w, .inr hw, he⟩
  · intro v hv
    rw [endsAppend, List.mem_append] at hv
    exact hv.elim (hbridge.2 v) (hEF.2 v)
  · have h := sz_or_le K S Q
    rw [sizeU, List.length_append, List.length_append, hl, hk]
    change 1 + 3 * sz K (fun v => S v ∨ Q v) ≤ 6 + 3 * (1 + (1 + 1))
    omega

/-- If no positive gain can be certified then removing *any* triple
leaves a large remainder. Its fringe must have been empty. -/
theorem tightPeel (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (h : large A X) (hno : ¬ pays K A X 1)
    (hw : Triple A W) (hsub : ∀ v, W v → X v) :
    large A (outside X W) ∧ ¬ pays K A (outside X W) 1 := by
  have hw3 := hw.size hi hn hc
  obtain ⟨a, b, e, eq, hba, hbe, hae⟩ := hw
  subst W
  let W := trio a b e
  let Y := remainder A X W
  let B := outside X Y
  have hy : large A Y := aliveLarge hs (outside X W)
  have hys : ∀ v, Y v → X v := residualSub A X W
  obtain ⟨L, M, T, H⟩ := splitFringe hs hi h hsub
  have root : ∀ v, W v → B v := H.rootSub
  have h3 : sz K W = 3 := hw3
  have hle : sz K W ≤ sz K B := sz_mono K root
  have pay0 : pays K A B 0 :=
    pathPiece (B := B) hs hi hn hc hba hbe hae H (by decide) (by omega)
  have small : sz K B ≤ 3 := by
    by_cases hb : 4 ≤ sz K B
    · have pay1 : pays K A B 1 :=
        pathPiece (B := B) hs hi hn hc hba hbe hae H (by decide) hb
      exact False.elim (hno (payJoin hys pay1 (nonnegative hs hi hn hc hy)))
    · omega
  have eqY : outside X W = Y := by
    funext v
    apply propext
    constructor
    · intro hv
      apply Classical.byContradiction
      intro hnY
      have hp := sz_pos K hn hc (P := fun x => B x ∧ ¬ W x) (a := v) ⟨⟨hv.1, hnY⟩, hv.2⟩
      have hsum := sz_split K B W
      have hroot := sz_mono K (P := W) (Q := fun v => B v ∧ W v)
        (fun v hx => ⟨root v hx, hx⟩)
      omega
    · exact fun hv => aliveSub hv
  rw [eqY]
  exact ⟨hy, fun h1 => hno (payJoin hys pay0 h1)⟩

theorem tightClosed (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (h : large A X) (hno : ¬ pays K A X 1)
    (hw : Triple A W) (hsub : ∀ v, W v → X v) :
    ∀ a b, W a → X b → A a b → W b := by
  intro a b ha hb he
  apply Classical.byContradiction
  intro hnb
  obtain ⟨hu, hno'⟩ := tightPeel hs hi hn hc h hno hw hsub
  obtain ⟨Y, hy, hbY, hys⟩ := throughVertex hs (hu b ⟨hb, hnb⟩)
  have hz := (tightPeel hs hi hn hc hu hno' hy hys).1
  let Z := outside (outside X W) Y
  have hzsub : ∀ v, Z v → X v := fun _ hv => hv.1.1
  have hxy := joinTriples hs hi hn hc hw hy (fun v hv hv' => (hys v hv').2 hv) ha hbY he
  have eq : outside X Z = fun v => W v ∨ Y v := by
    funext v
    apply propext
    constructor
    · intro hv
      by_cases hv' : W v
      · exact .inl hv'
      · exact .inr (Classical.byContradiction (fun hnY => hv.2 ⟨⟨hv.1, hv'⟩, hnY⟩))
    · intro hv
      rcases hv with hv | hv
      · exact ⟨hsub v hv, fun hh => hh.1.2 hv⟩
      · exact ⟨(hys v hv).1, fun hh => hh.2 hv⟩
  have hleft : pays K A (outside X Z) 1 := by rw [eq]; exact hxy
  exact hno (payJoin hzsub hleft (nonnegative hs hi hn hc hz))

/-- Every vertex of X lies in a triple contained in X and closed under adjacency within X. -/
def threeComponents (A : V → V → Prop) (X : V → Prop) : Prop :=
  ∀ x, X x → ∃ W, Triple A W ∧ W x ∧ (∀ v, W v → X v) ∧
    ∀ a b, W a → X b → A a b → W b

theorem tightComponents (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (h : large A X) (hno : ¬ pays K A X 1) :
    threeComponents A X := by
  intro x hx
  obtain ⟨W, hw, hv, hsub⟩ := throughVertex hs (h x hx)
  exact ⟨W, hw, hv, hsub, tightClosed hs hi hn hc h hno hw hsub⟩

/-- In a graph at equality every remaining large component is a path
on three vertices or a triangle. This does not exclude triangles. -/
theorem remainderAtEquality (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A)
    {f : Root → V} (h : RootCopy A f)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu)
    (eq : Arithmetic.deficit K.length gamma mu = 7) :
    threeComponents A (remainder A (fun _ => True) (rangeOf f)) := by
  obtain ⟨hy, _, _, _, d, g, P, _⟩ := reduction hs hi hn hc conn h
  apply tightComponents hs hi hn hc hy
  intro hp
  have hbad := (placedBound hn hc hg hm P hp).1
  omega


/-! ## The connected case of the first assertion of Lemma 4 -/

theorem orderWitness (h : 3 ≤ K.length) : ∃ _ : V, True := by
  cases K with
  | nil => cases h
  | cons v _ => exact ⟨v, True.intro⟩

theorem connectedFork (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A) (n3 : 3 ≤ K.length)
    {gamma : Nat} (hg : hasTotalDomination K A gamma) :
    ∃ u, Fork A (fun _ => True) u := by
  obtain ⟨x, _⟩ := orderWitness n3
  obtain ⟨y, he⟩ := Small.noIsolates hg x
  have hxy : x ≠ y := by intro h; subst y; exact hi x he
  apply Classical.byContradiction
  intro hnF
  have unique : ∀ u v w, A u v → A u w → v = w := by
    intro u v w h₁ h₂
    exact Classical.byContradiction
      (fun hne => hnF ⟨u, True.intro, v, w, True.intro, True.intro, h₁, h₂, hne⟩)
  have all : ∀ v, v = x ∨ v = y := by
    intro v
    have path := conn x v
    induction path with
    | refl => exact .inl rfl
    | step _ ha ih =>
      rcases ih with h | h
      · rw [h] at ha
        exact .inr (unique x _ y ha he)
      · rw [h] at ha
        exact .inl (unique y _ x ha (hs _ _ he))
  have hle := sz_mono K (P := fun _ => True) (Q := fun v => v = x ∨ v = y)
    (fun v _ => all v)
  rw [sz_univ, sz_pairPoints K hn hc hxy] at hle
  omega

theorem connectedDeficit (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A) (n3 : 3 ≤ K.length)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    0 ≤ Arithmetic.deficit K.length gamma mu ∧
      (Arithmetic.deficit K.length gamma mu = 0 ↔ K.length = 3) := by
  obtain ⟨x, hx⟩ := connectedFork hs hi hn hc conn n3 hg
  have hall := connectedLarge hs conn hx
  have hl : 0 ≤ Arithmetic.deficit K.length gamma mu :=
    payGlobal (nonnegative hs hi hn hc hall) hg hm
  refine ⟨hl, ?_⟩
  constructor
  · intro eq
    have hn1 : ¬ pays K A (fun _ => True) 1 := by
      intro h
      have hp := payGlobal h hg hm
      omega
    obtain ⟨W, hw, hxW, _, hclosed⟩ := tightComponents hs hi hn hc hall hn1 x True.intro
    have all : ∀ v, W v := by
      intro v
      have path := conn x v
      induction path with
      | refl => exact hxW
      | step _ he ih => exact hclosed _ _ ih True.intro he
    have hsize := hw.size hi hn hc
    rw [sz_congr K (P := W) (Q := fun _ => True)
      (fun v => ⟨fun _ => True.intro, fun _ => all v⟩), sz_univ] at hsize
    exact hsize
  · intro eq
    obtain ⟨S, ht, hsize⟩ := hg.1
    obtain ⟨a, ha, _⟩ := ht x
    obtain ⟨b, hb, he⟩ := ht a
    have hab : a ≠ b := by intro h; subst b; exact hi a he
    have htwo := sz_mono K (P := fun v => v = a ∨ v = b) (Q := S)
      (fun _ h => h.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))
    rw [sz_pairPoints K hn hc hab, hsize] at htwo
    obtain ⟨E, hE, hlen⟩ := hm.1
    have cap := matchingOrderBound K hn hc E hE
    unfold Arithmetic.deficit at hl ⊢
    omega

theorem strictConnected (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A) (n4 : 4 ≤ K.length)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    1 ≤ Arithmetic.deficit K.length gamma mu := by
  obtain ⟨hl, he⟩ := connectedDeficit hs hi hn hc conn (by omega) hg hm
  have hne : Arithmetic.deficit K.length gamma mu ≠ 0 := fun h =>
    (show K.length ≠ 3 by omega) (he.mp h)
  omega


/-! ## Reduction of the upper bound to a bridge between two cliques

The two cliques used below are larger than the minimum local value.
If the first contains a minimizer, a second disjoint clique must meet
its neighborhood. Otherwise the first clique supplies a nonminimizing
neighbor of a minimizer, so one more clique gives a seven-root copy.
-/

/-- An edge joins two disjoint cliques of size at least three as counted in K. -/
def bridged (K : List V) (A : V → V → Prop) : Prop :=
  ∃ S T, Small.CliquePair K A S T ∧ ∃ x y, S x ∧ T y ∧ A x y

theorem frequencyTwo (hs : ∀ a b, A a b → A b a) {ell : Nat}
    (hf : hasMinFrequency K A ell 2) (he : 2 ≤ ell) (hfn : 2 < K.length) :
    bridged K A ∨ ∃ z S T, Small.JoinedPair K A z S T := by
  obtain ⟨val, ha, ⟨z, hz⟩, hmin, hsize⟩ := hf
  have step : ∀ v, ell < val v → ∃ S, localIndependent A v S ∧ ell < sz K S := by
    intro v hgt
    obtain ⟨S, hS, hcard⟩ := (ha v).1
    exact ⟨S, hS, by omega⟩
  obtain ⟨u, _, hu⟩ := Small.aboveOn hmin hsize (fun _ => True) (by rw [sz_univ]; exact hfn)
  obtain ⟨S, hS, hbig⟩ := step u hu
  have hleft : Small.LargeClique K A S := ⟨hS.2, by omega⟩
  have pair : ∀ a, S a → ell < val a → ∃ T,
      Small.CliquePair K A S T ∧ localIndependent A a T ∧ ell < sz K T := by
    intro a hsa hgt
    obtain ⟨T, hT, hcard⟩ := step a hgt
    have hd : ∀ v, S v → ¬ T v := fun v hv ht => hS.2 a v hsa hv (hT.1 v ht)
    exact ⟨T, ⟨hleft, ⟨hT.2, by omega⟩, hd⟩, hT, hcard⟩
  by_cases hasMin : ∃ w, S w ∧ val w = ell
  · obtain ⟨w, hw, heq⟩ := hasMin
    obtain ⟨a, hsa, hgt⟩ := Small.aboveOn hmin hsize S (by omega)
    obtain ⟨T, hpair, hT, hcard⟩ := pair a hsa hgt
    have hw' := ha w
    rw [heq] at hw'
    obtain ⟨y, hy, he'⟩ := Small.touches hw' hT.2 hcard (hpair.disjoint w hw)
    exact .inl ⟨S, T, hpair, w, y, hw, hy, he'⟩
  have hz' := ha z
  rw [hz] at hz'
  have hout : ¬ S z := fun h => hasMin ⟨z, h, hz⟩
  obtain ⟨a, hsa, hza⟩ := Small.touches hz' hS.2 hbig hout
  have hgt : ell < val a := by
    have hle := hmin a
    have hne : val a ≠ ell := fun eq => hasMin ⟨a, hsa, eq⟩
    omega
  obtain ⟨T, hpair, hT, hcard⟩ := pair a hsa hgt
  have hout' : ¬ T z := fun h => (hT.1 z h).2 (hs _ _ hza)
  exact .inr ⟨z, S, T, ⟨hpair, hout, hout', ⟨a, hsa, hza⟩,
    Small.touches hz' hT.2 hcard hout'⟩⟩


/-- The only remaining hypothesis is the direct-bridge estimate.
Frequency one and frequencies at least three are unconditional. -/
theorem upperWithBridge {gamma mu ell f : Nat}
    (G : Small.GraphData K A gamma mu ell f) (conn : connected A)
    (hb : bridged K A → 4 ≤ Arithmetic.deficit K.length gamma mu) :
    gamma ≤ mu + f + Arithmetic.cap K.length := by
  by_cases pos : mu + f < gamma
  · have hcap := Small.totalLeOrder G.total
    have hfn : f < K.length := by omega
    have hp := Small.frequencyPositive G.nodup G.cover G.localFreq
    have he : 2 ≤ ell := by
      by_cases he' : ell ≤ 1
      · have hsmall := Small.smallBound G.nodup G.cover G.symm G.irreflexive G.total
          G.matchNum G.localFreq he'
        omega
      · omega
    have n4 := (Small.firstClique G.nodup G.cover G.localFreq he hfn).1
    have cost : 10 ≤ Arithmetic.deficit K.length gamma mu + 3 * (f : Int) := by
      by_cases h1 : f = 1
      · have hf := G.localFreq
        rw [h1] at hf
        have h := uniqueBound G.symm G.irreflexive G.nodup G.cover conn G.total G.matchNum hf he
        omega
      by_cases h2 : f = 2
      · have hf := G.localFreq
        rw [h2] at hf
        rcases frequencyTwo G.symm hf he (by omega) with h | ⟨z, S, T, h⟩
        · have hv := hb h
          omega
        · have hv := joinedBound G.symm G.irreflexive G.nodup G.cover conn h G.total G.matchNum
          omega
      have hv := strictConnected G.symm G.irreflexive G.nodup G.cover conn n4
        G.total G.matchNum
      omega
    unfold Arithmetic.deficit at cost
    unfold Arithmetic.cap
    omega
  · omega

end TotalDominationError.WOW281.Reduction
