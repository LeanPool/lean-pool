/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Core

/-!
# Attaching leaves and paths of length two to the seven-vertex core

Each direct leaf and each two-edge path has its own index. These
indices may belong to empty types. Their maps to the roots need not
be injective and may have intersecting images. Leaf marks take priority
at a root carrying both kinds of branch.

The first construction uses a disjoint union of four vertex types.
The final transfer permits an arbitrary bijective relabeling and any
additional edges on the same vertex set. All size claims use explicit
duplicate-free and exhaustive vertex lists.
-/

@[expose] public section
namespace TotalDominationError.WOW281.Branches
open Core

variable {I J U V : Type}

/-! ## Finite-list tools for injections and disjoint matchings -/

theorem mapNodup (T : List U) (hn : T.Nodup) (f : U → V)
    (hi : ∀ x y, f x = f y → x = y) : (T.map f).Nodup := by
  unfold List.Nodup
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ hn
  intro x y _ _ hne he
  exact hne (hi x y he)

theorem prependNodup (T : List U) (hn : T.Nodup) (f : U → V)
    (hi : ∀ x y, f x = f y → x = y) (K : List V) (hk : K.Nodup)
    (hd : ∀ x, f x ∉ K) : (T.map f ++ K).Nodup := by
  refine List.nodup_append.mpr ⟨mapNodup T hn f hi, hk, ?_⟩
  intro x hx y hy he
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hx
  exact hd u ((hu.trans he).symm ▸ hy)

theorem sizeCons (x : V) (T : List V) (P : V → Prop) :
    sz (x :: T) P = gate (P x) 1 + sz T P := by
  unfold sz
  rw [tot_cons]

theorem sizeAppend (T K : List V) (P : V → Prop) :
    sz (T ++ K) P = sz T P + sz K P := by
  induction T with
  | nil => simp [sz]
  | cons x T ih => simp only [List.cons_append, sizeCons, ih, Nat.add_assoc]

theorem sizeMap (T : List U) (f : U → V) (P : V → Prop) :
    sz (T.map f) P = sz T (fun x => P (f x)) := by
  induction T with
  | nil => simp [sz]
  | cons x T ih => simp only [List.map_cons, sizeCons, ih]

/-- The ordered pair obtained by applying f to both endpoints of the edge. -/
def mapEdge (f : U → V) (e : U × U) : V × V := (f e.1, f e.2)

theorem mapEnds (f : U → V) (E : List (U × U)) :
    endpoints (E.map (mapEdge f)) = (endpoints E).map f := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change f e.1 :: f e.2 :: endpoints (E.map (mapEdge f)) =
      f e.1 :: f e.2 :: (endpoints E).map f
    rw [ih]

theorem mapMatching {A : U → U → Prop} {B : V → V → Prop}
    (f : U → V) (hi : ∀ x y, f x = f y → x = y)
    (he : ∀ x y, A x y → B (f x) (f y)) {E : List (U × U)}
    (h : matching A E) : matching B (E.map (mapEdge f)) := by
  constructor
  · intro e hm
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
    subst e
    exact he u.1 u.2 (h.1 u hu)
  · rw [mapEnds]
    exact mapNodup _ h.2 _ hi

theorem endsAppend (E T : List (V × V)) :
    endpoints (E ++ T) = endpoints E ++ endpoints T := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change e.1 :: e.2 :: endpoints (E ++ T) = e.1 :: e.2 :: (endpoints E ++ endpoints T)
    rw [ih]

theorem joinMatching {A : V → V → Prop} {E T : List (V × V)}
    (he : matching A E) (ht : matching A T)
    (hd : ∀ x, x ∈ endpoints E → x ∈ endpoints T → False) :
    matching A (E ++ T) := by
  constructor
  · intro e h
    exact (List.mem_append.mp h).elim (he.1 e) (ht.1 e)
  · rw [endsAppend]
    refine List.nodup_append.mpr ⟨he.2, ht.2, ?_⟩
    intro x hx y hy eq
    subst y
    exact hd x hx hy

theorem saturatedEnd {K : List V} {A : V → V → Prop} {S T : V → Prop}
    {E : List (V × V)} (he : Small.Saturates K A S T E)
    {v : V} (hv : v ∈ endpoints E) : S v ∨ T v := by
  obtain ⟨e, hem, hv'⟩ := Small.endpointCases hv
  obtain ⟨hs, ht, _⟩ := he.sides e hem
  rcases hv' with h | h
  · exact .inl (h.symm ▸ hs)
  · exact .inr (h.symm ▸ ht)

/-- The size of a subset of the image is bounded by the domain list.
Equality forces distinct images and membership of every listed image.
This will also exclude paths at leaf roots in the equality case. -/
theorem imageBound (T : List U) (f : U → Root) (P : Root → Prop)
    (h : ∀ r, P r → ∃ i ∈ T, f i = r) :
    sz roots P ≤ T.length ∧
    (sz roots P = T.length → (T.map f).Nodup ∧ ∀ i ∈ T, P (f i)) := by
  induction T generalizing P with
  | nil =>
    have hle := sz_mono roots (P := P) (Q := fun _ => False) (by
      intro r hr
      obtain ⟨i, hi, _⟩ := h r hr
      cases hi)
    rw [sz_empty] at hle
    exact ⟨hle, fun _ => ⟨List.nodup_nil, by intro i hi; cases hi⟩⟩
  | cons i T ih =>
    let Q := fun r => P r ∧ r ≠ f i
    have hQ : ∀ r, Q r → ∃ j ∈ T, f j = r := by
      intro r hr
      obtain ⟨j, hj, he⟩ := h r hr.1
      rcases List.mem_cons.mp hj with hj | hj
      · subst j
        exact False.elim (hr.2 he.symm)
      · exact ⟨j, hj, he⟩
    obtain ⟨hq, heq⟩ := ih Q hQ
    have hsplit := sz_split roots P (fun r => r = f i)
    change sz roots (fun r => P r ∧ r = f i) + sz roots Q = sz roots P at hsplit
    have hone := sz_mono roots (P := fun r => P r ∧ r = f i) (Q := fun r => r = f i)
      (fun _ hr => hr.2)
    rw [sz_singleton roots enum_nodup enum_cover] at hone
    rw [List.length_cons]
    refine ⟨by omega, ?_⟩
    intro he
    obtain ⟨hn, hm⟩ := heq (by omega)
    have hp : P (f i) := by
      apply Classical.byContradiction
      intro hno
      have hzero := sz_mono roots (P := fun r => P r ∧ r = f i)
        (Q := fun _ => False) (fun _ hr => hno (hr.2 ▸ hr.1))
      rw [sz_empty] at hzero
      omega
    constructor
    · rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, hn⟩
      intro hm'
      obtain ⟨j, hj, hj'⟩ := List.mem_map.mp hm'
      exact (hm j hj).2 hj'
    · intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · subst j
        exact hp
      · exact (hm j hj).1

/-! ## The decorated graph -/

/-- The vertices of a core decorated with indexed leaves and paths of length two. -/
inductive Vertex (I J : Type) where
  /-- The vertex representing the core root r. -/
  | base (r : Root)
  /-- The direct leaf indexed by i. -/
  | leaf (i : I)
  /-- The middle vertex of the two-edge path indexed by j. -/
  | middle (j : J)
  /-- The terminal vertex of the two-edge path indexed by j. -/
  | terminal (j : J)

/-- Finite lists of all leaf and path indices with their attachment maps to the roots. -/
structure Decoration (I J : Type) where
  /-- The list of indices of the direct leaves. -/
  singles : List I
  /-- The list of indices of the attached paths of length two. -/
  doubles : List J
  /-- The list of leaf indices has no repetitions. -/
  singlesNodup : singles.Nodup
  /-- The list of path indices has no repetitions. -/
  doublesNodup : doubles.Nodup
  /-- Every leaf index occurs in the list of singles. -/
  singlesCover : ∀ i, i ∈ singles
  /-- Every path index occurs in the list of doubles. -/
  doublesCover : ∀ j, j ∈ doubles
  /-- The core root to which each direct leaf is attached. -/
  leafAt : I → Root
  /-- The core root from which each two-edge path starts. -/
  pathAt : J → Root

/-- The marking obtained by tabulating a function on the seven core roots. -/
def packMarks (f : Root → Mark) : Marking :=
  ⟨f .z,
    ⟨f (.side false .tip), f (.side false .x), f (.side false .y)⟩,
    ⟨f (.side true .tip), f (.side true .x), f (.side true .y)⟩⟩

theorem tagPack (f : Root → Mark) (r : Root) : tag (packMarks f) r = f r := by
  cases r with
  | z => rfl
  | side s i => cases s <;> cases i <;> rfl

namespace Decoration

variable (d : Decoration I J)

/-- All decorated vertices listed as roots, leaves, middle vertices and terminals. -/
def vertices : List (Vertex I J) :=
  roots.map Vertex.base ++ (d.singles.map Vertex.leaf ++
    (d.doubles.map Vertex.middle ++ d.doubles.map Vertex.terminal))

/-- Adjacency given by the core edges, the direct leaves and the attached two-edge paths. -/
def adj : Vertex I J → Vertex I J → Prop
  | .base r, .base s => Core.adj r s
  | .base r, .leaf i => d.leafAt i = r
  | .leaf i, .base r => d.leafAt i = r
  | .base r, .middle j => d.pathAt j = r
  | .middle j, .base r => d.pathAt j = r
  | .middle j, .terminal k => j = k
  | .terminal k, .middle j => j = k
  | _, _ => False

theorem enumNodup : d.vertices.Nodup := by
  unfold vertices
  refine prependNodup roots enum_nodup (Vertex.base : Root → Vertex I J)
    (by intro x y h; cases h; rfl) _ ?_ ?_
  · refine prependNodup d.singles d.singlesNodup (Vertex.leaf : I → Vertex I J)
      (by intro x y h; cases h; rfl) _ ?_ ?_
    · refine prependNodup d.doubles d.doublesNodup (Vertex.middle : J → Vertex I J)
        (by intro x y h; cases h; rfl) _ ?_ ?_
      · exact mapNodup d.doubles d.doublesNodup (Vertex.terminal : J → Vertex I J)
          (by intro x y h; cases h; rfl)
      · intro i
        simp [List.mem_map]
    · intro i
      simp [List.mem_map]
  · intro i
    simp [List.mem_map]

theorem enumCover (v : Vertex I J) : v ∈ d.vertices := by
  unfold vertices
  cases v with
  | base r => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, enum_cover r, rfl⟩))
  | leaf i =>
    exact List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨i, d.singlesCover i, rfl⟩))))
  | middle j =>
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨j, d.doublesCover j, rfl⟩))))))
  | terminal j =>
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨j, d.doublesCover j, rfl⟩))))))

theorem order : d.vertices.length = 7 + d.singles.length + 2*d.doubles.length := by
  have hr : roots.length = 7 := by decide
  simp only [vertices, List.length_append, List.length_map, hr]
  omega

theorem rootSymm (r s : Root) : Core.adj r s → Core.adj s r := by
  cases r with
  | z => cases s <;> exact fun h => h
  | side a i =>
    cases s with
    | z => exact fun h => h
    | side b j =>
      simp only [Core.adj, link, decide_eq_true_eq]
      exact fun h => ⟨h.1.symm, Ne.symm h.2⟩

theorem adjSymm (x y : Vertex I J) : d.adj x y → d.adj y x := by
  cases x <;> cases y
  · exact rootSymm _ _
  all_goals exact fun h => h

theorem adjIrrefl (x : Vertex I J) : ¬ d.adj x x := by
  cases x with
  | base r => cases r <;> simp [adj, Core.adj, link]
  | leaf i => exact fun h => h
  | middle j => exact fun h => h
  | terminal j => exact fun h => h

theorem spread {x : Vertex I J} (hx : Reach d.adj x (.base .z)) (v : Vertex I J) :
    Reach d.adj x v := by
  have allRoots : ∀ r, Reach d.adj x (.base r) := by
    intro r
    cases r with
    | z => exact hx
    | side s i =>
      have ht : Reach d.adj x (.base (.side s .tip)) := .step hx rfl
      cases i with
      | tip => exact ht
      | x => exact .step ht (by simp [adj, Core.adj, link])
      | y => exact .step ht (by simp [adj, Core.adj, link])
  cases v with
  | base r => exact allRoots r
  | leaf i => exact .step (allRoots (d.leafAt i)) rfl
  | middle j => exact .step (allRoots (d.pathAt j)) rfl
  | terminal j =>
    have h : Reach d.adj x (.middle j) := .step (allRoots (d.pathAt j)) rfl
    exact .step h rfl

theorem back {v w : Vertex I J} (h : Reach d.adj v w) :
    ∀ x, Reach d.adj x w → Reach d.adj x v := by
  induction h with
  | refl => exact fun _ p => p
  | step _ e ih =>
    intro x p
    exact ih x (.step p (d.adjSymm _ _ e))

theorem isConnected : connected d.adj := by
  intro v w
  exact d.spread (d.back (d.spread (x := .base .z) .refl v) v .refl) w

/-- The mark at r gives priority to a leaf, then a path, and is blank if neither occurs. -/
noncomputable def markAt (r : Root) : Mark := by
  classical
  exact if ∃ i, d.leafAt i = r then .leaf
    else if ∃ j, d.pathAt j = r then .path else .blank

/-- The marking of all seven roots determined by the attached branches. -/
noncomputable def marking : Marking := packMarks d.markAt

theorem leafIff (r : Root) :
    tag d.marking r = .leaf ↔ ∃ i, d.leafAt i = r := by
  classical
  rw [marking, tagPack]
  by_cases hl : ∃ i, d.leafAt i = r
  · simp [markAt, hl]
  · by_cases hp : ∃ j, d.pathAt j = r <;> simp [markAt, hl, hp]

theorem pathIff (r : Root) :
    tag d.marking r = .path ↔ (¬ ∃ i, d.leafAt i = r) ∧ ∃ j, d.pathAt j = r := by
  classical
  rw [marking, tagPack]
  by_cases hl : ∃ i, d.leafAt i = r
  · simp [markAt, hl]
  · by_cases hp : ∃ j, d.pathAt j = r <;> simp [markAt, hl, hp]

/-- Choose one actual branch occurrence above each marked root.
Both sections are defined on the appropriate subtypes, including
the empty-domain cases. -/
noncomputable def leafIndex (r : {r : Root // tag d.marking r = .leaf}) : I :=
  Classical.choose ((d.leafIff r.val).mp r.property)

/-- A chosen index of a two-edge path attached to the given root marked for a path. -/
noncomputable def pathIndex (r : {r : Root // tag d.marking r = .path}) : J :=
  Classical.choose (((d.pathIff r.val).mp r.property).2)

theorem leafSection (r : {r : Root // tag d.marking r = .leaf}) :
    d.leafAt (d.leafIndex r) = r.val :=
  Classical.choose_spec ((d.leafIff r.val).mp r.property)

theorem pathSection (r : {r : Root // tag d.marking r = .path}) :
    d.pathAt (d.pathIndex r) = r.val :=
  Classical.choose_spec (((d.pathIff r.val).mp r.property).2)

theorem leafInjection (r s : {r : Root // tag d.marking r = .leaf})
    (h : d.leafIndex r = d.leafIndex s) : r = s := by
  apply Subtype.ext
  exact (d.leafSection r).symm.trans ((congrArg d.leafAt h).trans (d.leafSection s))

theorem pathInjection (r s : {r : Root // tag d.marking r = .path})
    (h : d.pathIndex r = d.pathIndex s) : r = s := by
  apply Subtype.ext
  exact (d.pathSection r).symm.trans ((congrArg d.pathAt h).trans (d.pathSection s))

theorem singleMarked (i : I) : tag d.marking (d.leafAt i) = .leaf :=
  (d.leafIff _).mpr ⟨i, rfl⟩

theorem doubleMarked (j : J) : tag d.marking (d.pathAt j) ≠ .blank := by
  by_cases h : ∃ i, d.leafAt i = d.pathAt j
  · rw [(d.leafIff _).mpr h]
    decide
  · rw [(d.pathIff _).mpr ⟨h, j, rfl⟩]
    decide

theorem leafBound :
    leafCount d.marking ≤ d.singles.length ∧
    (leafCount d.marking = d.singles.length → (d.singles.map d.leafAt).Nodup) := by
  have h := imageBound d.singles d.leafAt (fun r => tag d.marking r = .leaf) (by
    intro r hr
    obtain ⟨i, hi⟩ := (d.leafIff r).mp hr
    exact ⟨i, d.singlesCover i, hi⟩)
  rw [leafSize] at h
  exact ⟨h.1, fun he => (h.2 he).1⟩

theorem pathBound :
    pathCount d.marking ≤ d.doubles.length ∧
    (pathCount d.marking = d.doubles.length →
      (d.doubles.map d.pathAt).Nodup ∧ ∀ i j, d.leafAt i ≠ d.pathAt j) := by
  have h := imageBound d.doubles d.pathAt (fun r => tag d.marking r = .path) (by
    intro r hr
    obtain ⟨_, j, hj⟩ := (d.pathIff r).mp hr
    exact ⟨j, d.doublesCover j, hj⟩)
  rw [pathSize] at h
  refine ⟨h.1, ?_⟩
  intro he
  obtain ⟨hn, hm⟩ := h.2 he
  refine ⟨hn, ?_⟩
  intro i j hij
  exact ((d.pathIff _).mp (hm j (d.doublesCover j))).1 ⟨i, hij⟩

/-! ## Extending an arbitrary core plan -/

/-- The set of vertices representing direct leaves. -/
def leafVertex : Vertex I J → Prop
  | .leaf _ => True
  | _ => False

/-- The set of middle vertices of the attached two-edge paths. -/
def middleVertex : Vertex I J → Prop
  | .middle _ => True
  | _ => False

/-- The set of terminal vertices of the attached two-edge paths. -/
def terminalVertex : Vertex I J → Prop
  | .terminal _ => True
  | _ => False

/-- The core vertices whose roots have at least one direct leaf. -/
def leafBase : Vertex I J → Prop
  | .base r => tag d.marking r = .leaf
  | _ => False

/-- The core vertices whose roots have no direct leaf, even if they carry paths. -/
def freeBase : Vertex I J → Prop
  | .base r => tag d.marking r ≠ .leaf
  | _ => False

/-- The core vertices selected by S together with every middle vertex. -/
def expanded (S : Root → Prop) : Vertex I J → Prop
  | .base r => S r
  | .middle _ => True
  | _ => False

theorem leafBaseSize : sz d.vertices d.leafBase = leafCount d.marking := by
  simp only [vertices, sizeAppend, sizeMap, leafBase, sz_empty, Nat.add_zero]
  exact leafSize d.marking

theorem middleSize : sz d.vertices middleVertex = d.doubles.length := by
  simp only [vertices, sizeAppend, sizeMap, middleVertex, sz_empty, sz_univ,
    Nat.add_zero, Nat.zero_add]

theorem expandedSize (S : Root → Prop) :
    sz d.vertices (expanded S) = d.doubles.length + sz roots S := by
  simp only [vertices, sizeAppend, sizeMap, expanded, sz_empty, sz_univ,
    Nat.add_zero, Nat.zero_add]
  exact Nat.add_comm _ _

theorem totalExtension {E : List (Root × Root)} {S : Root → Prop}
    (P : Plan d.marking E S) : totalDominating d.adj (expanded S) := by
  intro x
  cases x with
  | base r =>
    by_cases hp : tag d.marking r = .path
    · exact ⟨.middle (d.pathIndex ⟨r, hp⟩), True.intro, d.pathSection ⟨r, hp⟩⟩
    · obtain ⟨s, hs, he⟩ := P.dominates r hp
      exact ⟨.base s, hs, he⟩
  | leaf i =>
    have h : tag d.marking (d.leafAt i) ≠ .blank := by
      rw [d.singleMarked i]
      decide
    exact ⟨.base (d.leafAt i), P.includes _ h, rfl⟩
  | middle j =>
    exact ⟨.base (d.pathAt j), P.includes _ (d.doubleMarked j), rfl⟩
  | terminal j => exact ⟨.middle j, True.intro, rfl⟩

/-- Each marked root has its own leaf. A leaf has no other neighbor
among the roots. This works with any positive number of leaves there. -/
theorem leafPrivate : Small.PrivateNeighbors d.adj leafVertex d.leafBase := by
  intro x hx
  cases x with
  | base r =>
    let i := d.leafIndex ⟨r, hx⟩
    have hi : d.leafAt i = r := d.leafSection ⟨r, hx⟩
    refine ⟨.leaf i, True.intro, hi, ?_⟩
    intro v hv he
    cases v with
    | base u =>
      change d.leafAt i = u at he
      exact congrArg Vertex.base (he.symm.trans hi)
    | leaf _ => cases hv
    | middle _ => cases hv
    | terminal _ => cases hv
  | leaf _ => cases hx
  | middle _ => cases hx
  | terminal _ => cases hx

theorem pathPrivate : Small.PrivateNeighbors d.adj terminalVertex middleVertex := by
  intro x hx
  cases x with
  | base _ => cases hx
  | leaf _ => cases hx
  | middle j =>
    refine ⟨.terminal j, True.intro, rfl, ?_⟩
    intro v hv he
    cases v with
    | base _ => cases hv
    | leaf _ => cases hv
    | middle k =>
      change k = j at he
      exact congrArg Vertex.middle he
    | terminal _ => cases hv
  | terminal _ => cases hx

theorem leafMatching :
    ∃ E, Small.Saturates d.vertices d.adj leafVertex d.leafBase E := by
  refine Small.privateMatching d.vertices d.enumNodup ?_ d.leafPrivate
  intro x hx hy
  cases x <;> simp [leafVertex, leafBase] at hx hy

theorem pathMatching :
    ∃ E, Small.Saturates d.vertices d.adj terminalVertex middleVertex E := by
  refine Small.privateMatching d.vertices d.enumNodup ?_ d.pathPrivate
  intro x hx hy
  cases x <;> simp [terminalVertex, middleVertex] at hx hy

theorem coreMatching {E : List (Root × Root)} {S : Root → Prop}
    (P : Plan d.marking E S) :
    ∃ F : List (Vertex I J × Vertex I J),
      matching d.adj F ∧ F.length = E.length ∧
      ∀ v, v ∈ endpoints F → d.freeBase v := by
  let f : Root → Vertex I J := Vertex.base
  have hi : ∀ x y, f x = f y → x = y := by
    intro x y he
    change (Vertex.base x : Vertex I J) = Vertex.base y at he
    cases he
    rfl
  have he : ∀ x y, Core.adj x y → d.adj (f x) (f y) := fun _ _ h => h
  refine ⟨E.map (mapEdge f), mapMatching f hi he P.valid, by rw [List.length_map], ?_⟩
  intro v hv
  rw [mapEnds] at hv
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hv
  subst v
  exact P.avoids r hr

theorem separateCore (x : Vertex I J)
    (hl : leafVertex x ∨ d.leafBase x) (hc : d.freeBase x) : False := by
  cases x with
  | base r =>
    rcases hl with h | h
    · cases h
    · exact hc h
  | leaf _ => cases hc
  | middle _ => cases hc
  | terminal _ => cases hc

theorem separatePaths (x : Vertex I J) (hp : terminalVertex x ∨ middleVertex x)
    (ho : (leafVertex x ∨ d.leafBase x) ∨ d.freeBase x) : False := by
  cases x <;> simp [terminalVertex, middleVertex, leafVertex, leafBase, freeBase] at hp ho

/-- The full matching consists of terminal path edges, one leaf edge
for each leaf root, and all the edges of the core plan. -/
theorem matchingExtension {E : List (Root × Root)} {S : Root → Prop}
    (P : Plan d.marking E S) :
    ∃ M, matching d.adj M ∧ M.length = d.doubles.length + leafCount d.marking + E.length := by
  obtain ⟨C, hC, hlen, hfree⟩ := d.coreMatching P
  obtain ⟨B, hB⟩ := d.leafMatching
  obtain ⟨T, hT⟩ := d.pathMatching
  have hBC : matching d.adj (B ++ C) := by
    refine joinMatching hB.valid hC ?_
    intro x hx hy
    exact d.separateCore x (saturatedEnd hB hx) (hfree x hy)
  have htotal : matching d.adj (T ++ (B ++ C)) := by
    refine joinMatching hT.valid hBC ?_
    intro x hx hy
    apply d.separatePaths x (saturatedEnd hT hx)
    rw [endsAppend] at hy
    rcases List.mem_append.mp hy with he | he
    · exact .inl (saturatedEnd hB he)
    · exact .inr (hfree x he)
  refine ⟨T ++ (B ++ C), htotal, ?_⟩
  rw [List.length_append, List.length_append, hlen, hB.size, hT.size,
    d.leafBaseSize, d.middleSize, Nat.add_assoc]

/-- The exact numerical interface required by Core.extendPlan. -/
theorem planBounds {gamma mu : Nat}
    (hg : hasTotalDomination d.vertices d.adj gamma) (hm : hasMatchingNumber d.adj mu)
    (E : List (Root × Root)) (S : Root → Prop) (P : Plan d.marking E S) :
    d.doubles.length + leafCount d.marking + E.length ≤ mu ∧
    gamma ≤ d.doubles.length + sz roots S := by
  obtain ⟨M, hM, hlen⟩ := d.matchingExtension P
  have hmatch := hm.2 M hM
  have htotal := hg.2 _ (d.totalExtension P)
  rw [hlen] at hmatch
  rw [d.expandedSize] at htotal
  exact ⟨hmatch, htotal⟩

/-- No root repeats, and no two kinds of branch meet the same root. -/
def separated : Prop :=
  (d.singles.map d.leafAt).Nodup ∧ (d.doubles.map d.pathAt).Nodup ∧
  ∀ i j, d.leafAt i ≠ d.pathAt j

/-- Separated branches with the required marking form and equality row for gamma and mu. -/
def equalityData (gamma mu : Nat) : Prop :=
  d.separated ∧ Forms d.marking.z d.marking.a d.marking.b ∧
    EqualityRows d.singles.length d.doubles.length gamma mu

theorem fromPlanBounds {gamma mu : Nat}
    (hb : ∀ E S, Plan d.marking E S →
      d.doubles.length + leafCount d.marking + E.length ≤ mu ∧
      gamma ≤ d.doubles.length + sz roots S) :
    7 ≤ Arithmetic.deficit d.vertices.length gamma mu ∧
    (Arithmetic.deficit d.vertices.length gamma mu = 7 → d.equalityData gamma mu) := by
  obtain ⟨h, he⟩ := Core.extendPlan d.marking d.singles.length d.doubles.length
    gamma mu d.leafBound.1 d.pathBound.1 hb
  rw [d.order]
  refine ⟨h, ?_⟩
  intro hD
  obtain ⟨hl, hp, hform, hrows⟩ := he hD
  exact ⟨⟨d.leafBound.2 hl.symm, d.pathBound.2 hp.symm⟩, hform, hrows⟩

/-- Lemma 5, lower bound and necessity of the three equality patterns,
for arbitrary multiplicities and arbitrary enumerated branch types. -/
theorem attachedDeficit {gamma mu : Nat}
    (hg : hasTotalDomination d.vertices d.adj gamma) (hm : hasMatchingNumber d.adj mu) :
    7 ≤ Arithmetic.deficit d.vertices.length gamma mu ∧
    (Arithmetic.deficit d.vertices.length gamma mu = 7 → d.equalityData gamma mu) :=
  d.fromPlanBounds (d.planBounds hg hm)

end Decoration

/-! ## Transport to an arbitrary ambient vertex type -/

/-- The image of the vertex set S under f. -/
def image (f : U → V) (S : U → Prop) (v : V) : Prop :=
  ∃ x, S x ∧ f x = v

theorem sizeImage (T : List U) (ht : T.Nodup) (ct : ∀ x, x ∈ T)
    (K : List V) (hk : K.Nodup) (ck : ∀ y, y ∈ K)
    (f : U → V) (hi : ∀ x y, f x = f y → x = y) (S : U → Prop) :
    sz K (image f S) = sz T S := by
  classical
  let Z := T.filter (fun x => decide (S x))
  have hz : Z.Nodup := List.Nodup.sublist List.filter_sublist ht
  have hm : ∀ x, x ∈ Z ↔ S x := by
    intro x
    simp [Z, ct x]
  have left : sz K (image f S) = sz K (fun y => y ∈ Z.map f) := by
    apply sz_congr
    intro y
    constructor
    · rintro ⟨x, hx, he⟩
      exact List.mem_map.mpr ⟨x, (hm x).mpr hx, he⟩
    · intro h
      obtain ⟨x, hx, he⟩ := List.mem_map.mp h
      exact ⟨x, (hm x).mp hx, he⟩
  have right : sz T S = sz T (fun x => x ∈ Z) :=
    sz_congr T (fun x => (hm x).symm)
  rw [left, right, sizeOfList K hk ck _ (mapNodup Z hz f hi),
    sizeOfList T ht ct Z hz, List.length_map]

theorem imageTotal {A : U → U → Prop} {B : V → V → Prop}
    (f : U → V) (onto : ∀ y, ∃ x, f x = y)
    (edges : ∀ x y, A x y → B (f x) (f y))
    {S : U → Prop} (ht : totalDominating A S) :
    totalDominating B (image f S) := by
  intro y
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨u, hu, he⟩ := ht x
  exact ⟨f u, ⟨u, hu, rfl⟩, edges x u he⟩

/-- A spanning copy of the decorated graph. Edges in the target can
be more numerous than the edges used by this certificate. -/
structure Realization (d : Decoration I J) (A : V → V → Prop)
    (f : Vertex I J → V) : Prop where
  /-- Distinct vertices of the decorated graph have distinct images under f. -/
  injective : ∀ x y, f x = f y → x = y
  /-- Every ambient vertex is the image of a decorated vertex. -/
  onto : ∀ y, ∃ x, f x = y
  /-- The map f preserves every edge of the decorated graph. -/
  edges : ∀ x y, d.adj x y → A (f x) (f y)

namespace Realization

variable {d : Decoration I J} {A : V → V → Prop} {f : Vertex I J → V}
    {K : List V}

theorem order (H : Realization d A f) (hn : K.Nodup) (hc : ∀ v, v ∈ K) :
    K.length = d.vertices.length := by
  have he : ∀ v, image f (fun _ => True) v ↔ True := by
    intro v
    obtain ⟨x, hx⟩ := H.onto v
    exact ⟨fun _ => True.intro, fun _ => ⟨x, True.intro, hx⟩⟩
  have h := sizeImage d.vertices d.enumNodup d.enumCover K hn hc f H.injective
    (fun _ => True)
  rw [sz_congr K (P := image f (fun _ => True)) (Q := fun _ => True) he,
    sz_univ, sz_univ] at h
  exact h

theorem planBounds (H : Realization d A f) (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu)
    (E : List (Root × Root)) (S : Root → Prop) (P : Plan d.marking E S) :
    d.doubles.length + leafCount d.marking + E.length ≤ mu ∧
    gamma ≤ d.doubles.length + sz roots S := by
  obtain ⟨M, hM, hlen⟩ := d.matchingExtension P
  have hmatch := hm.2 _ (mapMatching f H.injective H.edges hM)
  have htotal := hg.2 _ (imageTotal f H.onto H.edges (d.totalExtension P))
  rw [List.length_map, hlen] at hmatch
  rw [sizeImage d.vertices d.enumNodup d.enumCover K hn hc f H.injective,
    d.expandedSize] at htotal
  exact ⟨hmatch, htotal⟩

theorem deficitBound (H : Realization d A f) (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    {gamma mu : Nat} (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    7 ≤ Arithmetic.deficit K.length gamma mu ∧
    (Arithmetic.deficit K.length gamma mu = 7 → d.equalityData gamma mu) := by
  rw [H.order hn hc]
  exact d.fromPlanBounds (H.planBounds hn hc hg hm)

end Realization

/-! ## Attainment of both graph parameters -/

theorem existsMatchingNumber (K : List V) (hn : K.Nodup) (hc : ∀ x, x ∈ K)
    (A : V → V → Prop) : ∃ mu, hasMatchingNumber A mu := by
  have aux : ∀ b : Nat, (∃ E, matching A E ∧ K.length = E.length + b) →
      ∃ mu, hasMatchingNumber A mu := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      rintro ⟨E, he, hb⟩
      by_cases hl : ∃ T, matching A T ∧ E.length < T.length
      · obtain ⟨T, ht, hlt⟩ := hl
        have hcap := matchingOrderBound K hn hc T ht
        exact ih (K.length - T.length) (by omega) ⟨T, ht, by omega⟩
      · refine ⟨E.length, ⟨E, he, rfl⟩, ?_⟩
        intro T ht
        have h : ¬ E.length < T.length := fun hlt => hl ⟨T, ht, hlt⟩
        omega
  refine aux K.length ⟨[], ⟨?_, List.nodup_nil⟩, ?_⟩
  · intro e he
    cases he
  · simp

theorem existsTotalNumber (K : List V) (A : V → V → Prop)
    {S : V → Prop} (h : totalDominating A S) : ∃ gamma, hasTotalDomination K A gamma := by
  obtain ⟨T, ht, hmin⟩ := Small.minimizeSize K (totalDominating A) h
  exact ⟨sz K T, ⟨T, ht, rfl⟩, hmin⟩

/-- The unconditional lower bound for every decoration, with attained
total domination and matching numbers. -/
theorem lemmaFive (d : Decoration I J) :
    d.vertices.Nodup ∧ (∀ x, x ∈ d.vertices) ∧
    d.vertices.length = 7 + d.singles.length + 2*d.doubles.length ∧
    (∀ x y, d.adj x y → d.adj y x) ∧ (∀ x, ¬ d.adj x x) ∧ connected d.adj ∧
    ∃ gamma mu, hasTotalDomination d.vertices d.adj gamma ∧
      hasMatchingNumber d.adj mu ∧ 7 ≤ Arithmetic.deficit d.vertices.length gamma mu ∧
      (Arithmetic.deficit d.vertices.length gamma mu = 7 → d.equalityData gamma mu) := by
  obtain ⟨gamma, hg⟩ := existsTotalNumber d.vertices d.adj
    (d.totalExtension (Core.explicitPlan d.marking))
  obtain ⟨mu, hm⟩ := existsMatchingNumber d.vertices d.enumNodup d.enumCover d.adj
  exact ⟨d.enumNodup, d.enumCover, d.order, d.adjSymm, d.adjIrrefl, d.isConnected,
    gamma, mu, hg, hm, d.attachedDeficit hg hm⟩

end TotalDominationError.WOW281.Branches
