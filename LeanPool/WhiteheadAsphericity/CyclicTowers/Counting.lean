/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.CombinatoricsImports

/-!
Adapted from CyclicTowers.Counting. The length / distinct letter comparison
is now established in WhiteheadDirect.Complexity.

The labels on the two ends of each source edge are recorded *separately*, so loops
are counted twice. The hypotheses referring to topology are exposed rather than
claimed as theorems. In particular `NoImprovingSplit` expresses minimality for
the split operation.
-/

@[expose] public section

open Finset

namespace CyclicTowers.Counting

variable {D A V E J P : Type*}

/-- On one edge, a chosen end is either the given end or its reverse. -/
theorem end_cases (b c : Bool) : b = c ∨ (!b) = c := by
  cases b <;> cases c <;> decide

/-- A common order is used at every level and on every component. -/
def IsBipolar (M : ℕ) (rank : D → ℕ) (comps : ℕ → Finset (Finset D))
    (Adj : ℕ → D → D → Prop) : Prop :=
  ∀ d ∈ Icc 1 M, ∀ C ∈ comps d, ∀ i ∈ C,
    ((∃ j ∈ C, rank j < rank i) ∧ (∃ k ∈ C, rank i < rank k)) →
    ((∃ j, Adj d i j ∧ rank j < rank i) ∧ (∃ k, Adj d i k ∧ rank i < rank k))

/-- The non-extreme elements of a finite set. -/
def middle (rank : D → ℕ) (s : Finset D) : Finset D :=
  s.filter fun i => (∃ j ∈ s, rank j < rank i) ∧ (∃ k ∈ s, rank i < rank k)

@[simp] theorem mem_middle {rank : D → ℕ} {s : Finset D} {i : D} :
    i ∈ middle rank s ↔ i ∈ s ∧ (∃ j ∈ s, rank j < rank i) ∧ (∃ k ∈ s, rank i < rank k) :=
  mem_filter

/-- Two different ranks give at least two extreme elements. For an injective
rank these are the only ones. This counts both directions and source darts. -/
private theorem middle_estimate (rank : D → ℕ) {s : Finset D}
    (varies : ∃ a ∈ s, ∃ b ∈ s, rank a ≠ rank b) :
    (middle rank s).card + 2 ≤ s.card ∧
      (Function.Injective rank → (middle rank s).card + 2 = s.card) := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := varies
  have hn : s.Nonempty := ⟨a,ha⟩
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image rank hn
  obtain ⟨y, hy, hmax⟩ := s.exists_max_image rank hn
  have hxy : y ≠ x := by
    intro h
    subst y
    exact hab (le_antisymm ((hmax _ ha).trans (hmin _ hb)) ((hmax _ hb).trans (hmin _ ha)))
  have count : ((s.erase x).erase y).card + 2 = s.card := by
    have := card_erase_add_one hx
    have := card_erase_add_one (mem_erase.mpr ⟨hxy, hy⟩)
    omega
  have sub : middle rank s ⊆ (s.erase x).erase y := by
    intro i hi
    obtain ⟨hi, ⟨j,hj,hl⟩, ⟨k,hk,hr⟩⟩ := mem_middle.mp hi
    simp only [mem_erase]
    exact ⟨fun h => (h ▸ hr : rank y < rank k).not_ge (hmax _ hk),
      fun h => (h ▸ hl : rank j < rank x).not_ge (hmin _ hj), hi⟩
  refine ⟨(Nat.add_le_add_right (card_le_card sub) 2).trans_eq count, fun inj => ?_⟩
  have rev : (s.erase x).erase y ⊆ middle rank s := by
    intro i hi
    simp only [mem_erase] at hi
    obtain ⟨hiy,hix,hi⟩ := hi
    exact mem_middle.mpr ⟨hi, ⟨x,hx,lt_of_le_of_ne (hmin i hi) (fun h => hix (inj h.symm))⟩,
      ⟨y,hy,lt_of_le_of_ne (hmax i hi) (fun h => hiy (inj h))⟩⟩
  rwa [Subset.antisymm sub rev]

theorem middle_card (rank : D → ℕ) (inj : Function.Injective rank)
    (s : Finset D) (hs : 2 ≤ s.card) : (middle rank s).card + 2 = s.card := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
  exact (middle_estimate rank ⟨a,ha,b,hb,fun h => hab (inj h)⟩).2 inj

/-- Count a finite incidence relation along either coordinate. -/
theorem incidence_sum {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (s : Finset X) (f : X → Finset Y) :
    ∑ x ∈ s, (f x).card = ∑ y : Y, (s.filter fun x => y ∈ f x).card := by
  simp_rw [card_filter]
  rw [sum_comm (s := (univ : Finset Y))]
  simp [sum_ite_mem]

/-- Select the words whose multiplicity exceeds the level. -/
def active [Fintype J] (k : J → ℕ) (d : ℕ) : Finset J :=
  univ.filter fun j => d ≤ k j

theorem multiplicity_sum [Fintype J] (M : ℕ) (k : J → ℕ) (hM : ∀ j, k j ≤ M) :
    ∑ d ∈ Icc 1 M, (active k d).card = ∑ j, k j := by
  classical
  rw [incidence_sum]
  apply sum_congr rfl
  intro j _
  have h : ((Icc 1 M).filter fun d => j ∈ active k d) = Icc 1 (k j) := by
    ext d
    simp only [mem_filter, mem_Icc, active, mem_univ, true_and]
    have := hM j
    omega
  rw [h, Nat.card_Icc]
  omega

/-- `P` indexes individual occurrences in the base words (including repetitions).
`flags i p` records the source ends traversed by realizations at occurrence `p`
at the end lying over `i`. The two signs of a letter use the same end `i`. -/
structure Diagram (D A V E J P : Type*) where
  /-- Identify every oriented direction with a generator and a choice of orientation. -/
  direction : D ≃ A × Bool
  /-- The vertex incident to an oriented edge flag. -/
  vertex : E × Bool → V
  /-- The direction carried by an oriented edge flag. -/
  label : E × Bool → D
  /-- The number of levels for which each word is active. -/
  k : J → ℕ
  /-- The occurrences of each generator among the words. -/
  occ : A → Finset P
  /-- The word that contains a given occurrence. -/
  owner : P → J
  /-- The far direction associated with an occurrence of a given direction. -/
  other : D → P → D
  /-- The edge flags recorded for an occurrence and a direction. -/
  flags : D → P → Finset (E × Bool)

namespace Diagram
variable (X : Diagram D A V E J P)

/-- Forget the orientation of a direction. -/
def letter (i : D) : A := (X.direction i).1

/-- Reverse the orientation of a direction while preserving its generator. -/
def opp (i : D) : D := X.direction.symm (X.letter i, !(X.direction i).2)

/-- The occurrences of a generator in words active at a given level. -/
def positions (a : A) (d : ℕ) : Finset P :=
  (X.occ a).filter fun p => d ≤ X.k (X.owner p)

/-- A turn from `i` to `j` at multiplicity at least `d`. -/
def Adj (d : ℕ) (i j : D) : Prop :=
  ∃ p ∈ X.positions (X.letter i) d, X.other i p = j

theorem adj_nested {d d' : ℕ} (h : d' ≤ d) {i j : D} (hij : X.Adj d i j) :
    X.Adj d' i j := by
  obtain ⟨p,hp,he⟩ := hij
  obtain ⟨ho,hk⟩ := mem_filter.mp hp
  exact ⟨p, mem_filter.mpr ⟨ho,h.trans hk⟩, he⟩

/-- The subcomplex swept out by the source faces has exactly these edges.
Both ends of every used edge occur at corners, even for a loop. -/
def Uses (e : E) : Prop :=
  ∃ i, ∃ p ∈ X.occ (X.letter i), ∃ b, (e,b) ∈ X.flags i p

open scoped Classical in
/-- The edges with at least one flag used by the diagram. -/
noncomputable def usedEdges [Fintype E] : Finset E :=
  univ.filter X.Uses

@[simp] theorem mem_usedEdges [Fintype E] {e : E} : e ∈ X.usedEdges ↔ X.Uses e := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

/-- The vertices incident to edges used by the diagram. -/
noncomputable def usedVertices [Fintype E] [DecidableEq V] : Finset V :=
  (X.usedEdges ×ˢ (univ : Finset Bool)).image X.vertex

/-- A corner pairs two source darts at the same vertex. Its labels are the two
ends of a turn in the target. No local injectivity of the labelling is needed. -/
structure Turns : Prop where
  reduced : ∀ i, ∀ p ∈ X.occ (X.letter i), X.other i p ≠ i
  used : ∀ e : E × Bool, X.Uses e.1 → ∃ i, ∃ p ∈ X.occ (X.letter i), e ∈ X.flags i p
  realized : ∀ i, ∀ p ∈ X.occ (X.letter i), ∀ e ∈ X.flags i p,
    X.label e = i ∧ ∃ f : E × Bool, X.Uses f.1 ∧ X.vertex f = X.vertex e ∧ X.label f = X.other i p

section Components

/-- Minimality rules out any nonempty family of faces supported on
as many letters as faces. -/
def NoBalanced : Prop :=
  ∀ (F : Finset J) (L : Finset A), F.Nonempty →
    (∀ j ∈ F, ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ L) → F.card ≠ L.card

/-- Data from the cyclic parametrizations. Every position belongs to one
word, and its successor crosses the turn at the opposite end of the letter. -/
structure CyclicWords where
  /-- The incoming direction at each cyclic position. -/
  start : P → D
  /-- The successor position in the same cyclic word. -/
  next : P → P
  occurs : ∀ a p, p ∈ X.occ a ↔ X.letter (start p) = a
  nonempty : ∀ j, ∃ p, X.owner p = j
  same : ∀ p, X.owner (next p) = X.owner p
  cyclic : ∀ p q, X.owner p = X.owner q → ∃ n : ℕ, next^[n] p = q
  turn : ∀ p, X.other (X.opp (start p)) p = start (next p)

/-- The two darts of a letter belong to the same turn graph component. -/
structure Components (d : ℕ) (cs : Finset (Finset D)) : Prop where
  nonempty : ∀ C ∈ cs, C.Nonempty
  separate : (↑cs : Set (Finset D)).PairwiseDisjoint id
  cover : ∀ i j, X.Adj d i j → ∃ C ∈ cs, i ∈ C
  opposite : ∀ C ∈ cs, ∀ i ∈ C, X.opp i ∈ C
  closed : ∀ C ∈ cs, ∀ i ∈ C, ∀ j, X.Adj d i j → j ∈ C

@[simp] theorem letter_opp (i : D) : X.letter (X.opp i) = X.letter i := by
  simp [letter,opp]

variable [DecidableEq A]

theorem component_card {C : Finset D} (h : ∀ i ∈ C, X.opp i ∈ C) :
    C.card = 2 * (C.image X.letter).card := by
  have he : C.image X.direction = C.image X.letter ×ˢ (univ : Finset Bool) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,mem_univ _⟩
    · obtain ⟨a,b⟩ := z
      intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_product.mp hz).1
      rcases end_cases (X.direction i).2 b with hb|hb
      · exact mem_image.mpr ⟨i,hi, Prod.ext rfl hb⟩
      · refine mem_image.mpr ⟨X.opp i, h _ hi, ?_⟩
        rw [opp, Equiv.apply_symm_apply, hb]
  have := congrArg Finset.card he
  rw [card_image_of_injective C X.direction.injective, card_product, card_univ,
    Fintype.card_bool, Nat.mul_comm] at this
  exact this

variable [Fintype J]

/-- Every occurrence of a type stays in the same component. -/
theorem word_supported (W : X.CyclicWords) {d : ℕ} {cs : Finset (Finset D)}
    (H : X.Components d cs) (j : J) (hj : j ∈ active X.k d) :
    ∃ C ∈ cs, ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ C.image X.letter := by
  obtain ⟨b,hb⟩ := W.nonempty j
  have hk := (mem_filter.mp hj).2
  have adj : X.Adj d (W.start b) (X.other (W.start b) b) :=
    ⟨b,mem_filter.mpr ⟨(W.occurs _ _).mpr rfl, hb.symm ▸ hk⟩,rfl⟩
  obtain ⟨C,hC,hbC⟩ := H.cover _ _ adj
  refine ⟨C,hC,?_⟩
  intro a p hp hjp
  obtain ⟨n,hn⟩ := W.cyclic b p (hb.trans hjp.symm)
  have hr : ∀ m : ℕ, X.owner (W.next^[m] b) = j ∧ W.start (W.next^[m] b) ∈ C := by
    intro m
    induction m with
    | zero => exact ⟨hb,hbC⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(W.same _).trans ih.1, H.closed _ hC _ (H.opposite _ hC _ ih.2) _
        ⟨W.next^[m] b,mem_filter.mpr ⟨(W.occurs _ _).mpr (X.letter_opp _).symm,
          ih.1.symm ▸ hk⟩, W.turn _⟩⟩
  exact mem_image.mpr ⟨W.start p, hn ▸ (hr n).2, (W.occurs _ _).mp hp⟩

open scoped Classical in
/-- The active words supported on a prescribed set of directions. -/
noncomputable def supported (d : ℕ) (C : Finset D) : Finset J :=
  (active X.k d).filter fun j =>
    ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ C.image X.letter

theorem component_gap (nb : X.NoBalanced) (d : ℕ) {C : Finset D} (hn : C.Nonempty) :
    (X.supported d C).card + 1 ≤ (C.image X.letter).card := by
  classical
  by_contra! h
  obtain ⟨F,hF,he⟩ := Finset.exists_subset_card_eq
    (show (C.image X.letter).card ≤ (X.supported d C).card by omega)
  have hf : F.Nonempty := card_pos.mp (he.symm ▸ card_pos.mpr (hn.image X.letter))
  exact nb F (C.image X.letter) hf (fun j hj => (mem_filter.mp (hF hj)).2) he

theorem cover_types (W : X.CyclicWords) {d : ℕ} {cs : Finset (Finset D)}
    (H : X.Components d cs) :
    (active X.k d).card ≤ ∑ C ∈ cs, (X.supported d C).card := by
  classical
  apply le_trans _ (card_biUnion_le (s := cs) (t := X.supported d))
  apply card_le_card
  intro j hj
  obtain ⟨C,hC,h⟩ := X.word_supported W H j hj
  exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hj,h⟩⟩

variable [DecidableEq D]

omit [DecidableEq A] in
theorem internal_level (W : X.CyclicWords) (nb : X.NoBalanced)
    (rank : D → ℕ) (inj : Function.Injective rank)
    {d : ℕ} {cs : Finset (Finset D)} (H : X.Components d cs) :
    2 * (active X.k d).card ≤ (cs.biUnion (middle rank)).card := by
  classical
  have pair : (↑cs : Set (Finset D)).PairwiseDisjoint (middle rank) := by
    intro C hC B hB hne
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (H.separate hC hB hne) (mem_middle.mp hi).1 (mem_middle.mp hj).1
  rw [card_biUnion pair]
  refine le_trans (Nat.mul_le_mul_left 2 (X.cover_types W H)) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro C hC
  have hc := X.component_card (H.opposite C hC)
  have gap := X.component_gap nb d (H.nonempty _ hC)
  have := middle_card rank inj C (by omega)
  omega

end Components


section Splitting

/-- The total length of the active words, counted by generator. -/
def lengths [Fintype A] (d : ℕ) : ℕ := ∑ a, (X.positions a d).card

variable [DecidableEq P]
variable [Fintype E] [DecidableEq D] [DecidableEq E]

/-- Mixed ends above one fixed direction, hence counted once per mixed edge. -/
def mixed (i : D) (S : Finset P) : Finset (E × Bool) :=
  univ.filter fun e => X.label e = i ∧ (∃ p ∈ S, e ∈ X.flags i p) ∧
    ∃ p ∈ X.occ (X.letter i) \ S, e ∈ X.flags i p

/-- The minimality assumption uses the actual finite sets of positions and
mixed ends. A split is compared only if it does not raise the maximum. -/
def NoImprovingSplit (M : ℕ) : Prop :=
  ∀ i S, S ⊆ X.occ (X.letter i) → S.Nonempty → (X.occ (X.letter i) \ S).Nonempty →
    (X.mixed i S).card ≤ M →
    ∀ d ∈ Icc 1 M, (X.mixed i S).card < d →
      (X.positions (X.letter i) d ∩ S).Nonempty →
      (X.positions (X.letter i) d \ S).Nonempty → False

/-- The occurrences counted before a prescribed direction in the rank order. -/
def early (rank : D → ℕ) (i : D) : Finset P :=
  (X.occ (X.letter i)).filter fun p => rank (X.other i p) < rank i

/-- A dart is marked if its edge has both early and late passages at this end.
The two passages may belong to different faces. -/
def marked (rank : D → ℕ) : Finset (E × Bool) :=
  univ.filter fun e => e ∈ X.mixed (X.label e) (X.early rank (X.label e))

theorem marked_with_label (rank : D → ℕ) (i : D) :
    (X.marked rank).filter (fun e => X.label e = i) = X.mixed i (X.early rank i) := by
  ext e
  rw [mem_filter, marked, mem_filter, and_iff_right (mem_univ _)]
  by_cases h : X.label e = i
  · rw [h, and_iff_left rfl]
  · simp [mixed, h]

/-- At a marked dart, one partner has an earlier label and one a later label.
Looplessness of the turn graph rules out ties. -/
theorem partners (T : X.Turns) (rank : D → ℕ) (inj : Function.Injective rank)
    {e : E × Bool} (he : e ∈ X.marked rank) :
    X.Uses e.1 ∧
    (∃ f : E × Bool, X.Uses f.1 ∧ X.vertex f = X.vertex e ∧ rank (X.label f) < rank (X.label e)) ∧
    (∃ g : E × Bool, X.Uses g.1 ∧ X.vertex g = X.vertex e ∧ rank (X.label e) < rank (X.label g))
      := by
  obtain ⟨_,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := (mem_filter.mp (mem_filter.mp he).2).2
  obtain ⟨hp,lt⟩ := mem_filter.mp hp
  obtain ⟨hq,late⟩ := mem_sdiff.mp hq
  obtain ⟨_,f,hf,vf,lf⟩ := T.realized _ _ hp e ep
  obtain ⟨_,g,hg,vg,lg⟩ := T.realized _ _ hq e eq
  have le : rank (X.label e) ≤ rank (X.other (X.label e) q) :=
    le_of_not_gt fun h => late (mem_filter.mpr ⟨hq,h⟩)
  have gt := lt_of_le_of_ne le (fun h => T.reduced _ _ hq (inj h.symm))
  exact ⟨⟨_,p,hp,e.2,ep⟩,⟨f,hf,vf,by rwa [lf]⟩,⟨g,hg,vg,by rwa [lg]⟩⟩

variable [DecidableEq V]

/-- At every vertex of the closed faces, the darts with the earliest
and latest labels are distinct and unmarked. -/
private theorem two_unmarked (T : X.Turns) (rank : D → ℕ) (inj : Function.Injective rank)
    (v : V) (hv : v ∈ X.usedVertices) :
    ((X.marked rank).filter fun e => X.vertex e = v).card + 2 ≤
      ((X.usedEdges ×ˢ (univ : Finset Bool)).filter fun e => X.vertex e = v).card := by
  let S := (X.usedEdges ×ˢ (univ : Finset Bool)).filter fun e => X.vertex e = v
  have mem (e : E × Bool) : e ∈ S ↔ X.Uses e.1 ∧ X.vertex e = v := by simp [S]
  obtain ⟨e,he,hv⟩ := mem_image.mp hv
  let r (a : E × Bool) := rank (X.label a)
  have varies : ∃ a ∈ S, ∃ b ∈ S, r a ≠ r b := by
    have hes : e ∈ S := mem_filter.mpr ⟨he,hv⟩
    obtain ⟨i,p,hp,he'⟩ := T.used e ((mem e).mp hes).1
    obtain ⟨hi,f,hf,vf,lf⟩ := T.realized i p hp e he'
    exact ⟨f,(mem f).mpr ⟨hf,vf.trans hv⟩,e,hes,
      fun h => T.reduced _ _ hp (lf.symm.trans ((inj h).trans hi))⟩
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) 2) (middle_estimate r varies).1
  intro a ha
  obtain ⟨ha,va⟩ := mem_filter.mp ha
  obtain ⟨ua,⟨f,hf,vf,lt⟩,⟨g,hg,vg,gt⟩⟩ := X.partners T rank inj ha
  exact mem_middle.mpr ⟨(mem a).mpr ⟨ua,va⟩,
    ⟨f,(mem f).mpr ⟨hf,vf.trans va⟩,lt⟩,⟨g,(mem g).mpr ⟨hg,vg.trans va⟩,gt⟩⟩

theorem count_marked (T : X.Turns) (rank : D → ℕ) (inj : Function.Injective rank) :
    (X.marked rank).card + 2 * X.usedVertices.card ≤ 2 * X.usedEdges.card := by
  have h := sum_le_sum (X.two_unmarked T rank inj)
  have maps : (↑(X.marked rank) : Set (E × Bool)).MapsTo X.vertex X.usedVertices := by
    intro e he
    exact mem_image.mpr ⟨e,mem_product.mpr
      ⟨X.mem_usedEdges.mpr (X.partners T rank inj he).1,mem_univ _⟩,rfl⟩
  have total : (X.usedEdges ×ˢ (univ : Finset Bool)).card =
      ∑ v ∈ X.usedVertices, ((X.usedEdges ×ˢ (univ : Finset Bool)).filter
        fun e => X.vertex e = v).card :=
    card_eq_sum_card_image X.vertex _
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise maps,
    sum_const_nat (f := fun _ => 2) (m := 2) (fun _ _ => rfl),
    ← total,
    card_product, card_univ, Fintype.card_bool] at h
  omega

omit [DecidableEq V] in
/-- The extra face in a split has one preimage per marked dart with this label. -/
theorem splitting_a_letter {M : ℕ} (minimal : X.NoImprovingSplit M)
    (rank : D → ℕ) (i : D) {d : ℕ} (hd : d ∈ Icc 1 M)
    (before : ∃ j, X.Adj d i j ∧ rank j < rank i)
    (after : ∃ k, X.Adj d i k ∧ rank i < rank k) :
    d ≤ (X.mixed i (X.early rank i)).card := by
  by_contra! hq
  obtain ⟨j,⟨p,hp,rfl⟩,hl⟩ := before
  obtain ⟨k,⟨r,hr,rfl⟩,ht⟩ := after
  have hpe : p ∈ X.early rank i := mem_filter.mpr ⟨(mem_filter.mp hp).1,hl⟩
  have hrn : r ∉ X.early rank i := fun h => ht.not_ge (mem_filter.mp h).2.le
  exact minimal i (X.early rank i) (filter_subset _ _) ⟨p,hpe⟩
    ⟨r,mem_sdiff.mpr ⟨(mem_filter.mp hr).1,hrn⟩⟩ (hq.le.trans (mem_Icc.mp hd).2)
    d hd hq ⟨p,mem_inter.mpr ⟨hp,hpe⟩⟩ ⟨r,mem_sdiff.mpr ⟨hr,hrn⟩⟩

end Splitting


section Total

variable [DecidableEq D]

/-- The directions eligible for the internal count at a given level. -/
def internalDirs (rank : D → ℕ) (cs : ℕ → Finset (Finset D)) (d : ℕ) : Finset D :=
  (cs d).biUnion (middle rank)

variable [Fintype D] [DecidableEq A] [Fintype J] [DecidableEq P]
  [Fintype E] [DecidableEq E]

/-- The compatibility conditions relating the diagram counts to the ranked components at each
  level. -/
structure CountingData (M : ℕ) (cs : ℕ → Finset (Finset D)) : Prop where
  turns : X.Turns
  bounded : ∀ j, X.k j ≤ M
  unbalanced : X.NoBalanced
  components : ∀ d ∈ Icc 1 M, X.Components d (cs d)
  minimal : X.NoImprovingSplit M

variable {M : ℕ} {cs : ℕ → Finset (Finset D)}

omit [DecidableEq A] [Fintype J] [Fintype D] in
/-- For each label, the number of levels where it is internal is at most
the number of marked darts with that label. Count pairs of labels and levels. -/
theorem sum_internal_le [Finite D] (H : X.CountingData M cs)
    (rank : D → ℕ) (bip : IsBipolar M rank cs X.Adj) :
    (∑ d ∈ Icc 1 M, (internalDirs rank cs d).card) ≤ (X.marked rank).card := by
  let := Fintype.ofFinite D
  rw [incidence_sum, card_eq_sum_card_fiberwise (f := X.label) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro i _
  rw [X.marked_with_label]
  have sub : ((Icc 1 M).filter fun d => i ∈ internalDirs rank cs d) ⊆
      Icc 1 (X.mixed i (X.early rank i)).card := by
    intro d hd
    obtain ⟨hdm,hi⟩ := mem_filter.mp hd
    obtain ⟨C,hC,hm⟩ := mem_biUnion.mp hi
    obtain ⟨hiC,hb⟩ := mem_middle.mp hm
    obtain ⟨hl,hr⟩ := bip d hdm C hC i hiC hb
    exact mem_Icc.mpr ⟨(mem_Icc.mp hdm).1,
      X.splitting_a_letter H.minimal rank i hdm hl hr⟩
  have := card_le_card sub
  rw [Nat.card_Icc] at this
  omega

variable [DecidableEq V]

omit [DecidableEq A] [Fintype D] in
/-- Count darts of the union of the closed faces. Edges not traversed by
any face and vertices away from the faces play no role in the estimate. -/
theorem inequality_three [Finite D] (W : X.CyclicWords) (H : X.CountingData M cs)
    (rank : D → ℕ) (inj : Function.Injective rank) (bip : IsBipolar M rank cs X.Adj) :
    2 * (∑ j, X.k j) + 2 * X.usedVertices.card ≤ 2 * X.usedEdges.card := by
  have lower : 2 * (∑ j, X.k j) ≤ (X.marked rank).card := by
    rw [← multiplicity_sum M X.k H.bounded, mul_sum]
    apply le_trans _ (X.sum_internal_le H rank bip)
    exact sum_le_sum fun d hd =>
      X.internal_level W H.unbalanced rank inj (H.components d hd)
  exact (Nat.add_le_add_right lower _).trans (X.count_marked H.turns rank inj)

omit [DecidableEq A] [Fintype D] in
theorem no_counterexample [Finite D] (W : X.CyclicWords) (H : X.CountingData M cs)
    (order : ∃ rank, Function.Injective rank ∧ IsBipolar M rank cs X.Adj)
    (euler : X.usedEdges.card < X.usedVertices.card + (∑ j, X.k j)) : False := by
  obtain ⟨rank,inj,bip⟩ := order
  have := X.inequality_three W H rank inj bip
  omega

end Total
end Diagram
end CyclicTowers.Counting
