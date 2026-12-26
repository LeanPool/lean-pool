/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.TrihedralPairs

/-!
# Double-sixes

A *double-six* is a set of twelve lines `a₁, …, a₆, b₁, …, b₆` such that the `aᵢ` are pairwise
skew, the `bⱼ` are pairwise skew, and `aᵢ` meets `bⱼ` if and only if `i ≠ j`. In a graph `G`, we
say that two finite sets `A` and `A'` are *skew-matched* (`SkewMatched G A A'`) when they are
disjoint independent sets and non-adjacency is a bijection between them; a double-six is then the
union of two skew-matched sixes.

## Main results

* `SkewMatched.decomposition_unique`: in any graph, the decomposition of `A ∪ A'` into two
  skew-matched halves is unique up to order, except when `A` has two elements;
* `exists_iso_six`: the automorphisms of the intersection graph are transitive on sixes;
* `doubleSix_containing_iff`: every six lies in exactly one double-six, together with the six
  lines meeting five of its lines;
* `card_doubleSixes`: there are `36` double-sixes.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

/-! ## Skew-matched sets in a graph -/

section SkewMatched

variable {V : Type*} (G : SimpleGraph V)

/-- `A` and `A'` are disjoint independent sets of `G`, and non-adjacency is a bijection between
them. -/
structure SkewMatched (A A' : Finset V) : Prop where
  disj : Disjoint A A'
  left : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  right : ∀ x ∈ A', ∀ y ∈ A', ¬ G.Adj x y
  lr : ∀ x ∈ A, ∃! y, y ∈ A' ∧ ¬ G.Adj x y
  rl : ∀ y ∈ A', ∃! x, x ∈ A ∧ ¬ G.Adj x y

namespace SkewMatched

variable {G} {A A' B B' : Finset V}

theorem symm (h : SkewMatched G A A') : SkewMatched G A' A where
  disj := h.disj.symm
  left := h.right
  right := h.left
  lr x hx := by simpa only [G.adj_comm x] using h.rl x hx
  rl y hy := by simpa only [G.adj_comm _ y] using h.lr y hy

theorem card_eq (h : SkewMatched G A A') : A.card = A'.card := by
  refine Finset.card_bij (fun x hx => (h.lr x hx).choose)
    (fun x hx => (h.lr x hx).choose_spec.1.1) (fun x hx y hy e => ?_) (fun y hy => ?_)
  · have h1 := (h.lr x hx).choose_spec.1
    have h2 := (h.lr y hy).choose_spec.1
    rw [← e] at h2
    exact (h.rl _ h1.1).unique ⟨hx, h1.2⟩ ⟨hy, h2.2⟩
  · obtain ⟨x, ⟨hx, hxy⟩, -⟩ := h.rl y hy
    exact ⟨x, hx, (h.lr x hx).unique (h.lr x hx).choose_spec.1 ⟨hy, hxy⟩⟩

variable [DecidableEq V]

/-- An independent subset of a skew-matched union lies in one of the two halves, or has two
elements. -/
theorem independent_subset (h : SkewMatched G A A') {D : Finset V} (hD : D ⊆ A ∪ A')
    (hd : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y) : D ⊆ A ∨ D ⊆ A' ∨ D.card = 2 := by
  by_cases h1 : ∃ b ∈ D, b ∈ A'
  · by_cases h2 : ∃ a ∈ D, a ∈ A
    · obtain ⟨b, hb, hbA⟩ := h1
      obtain ⟨a, ha, haA⟩ := h2
      refine Or.inr (Or.inr ?_)
      have hab : a ≠ b := fun e => Finset.disjoint_left.1 h.disj haA (e ▸ hbA)
      rw [show D = {a, b} from ?_, Finset.card_pair hab]
      ext x
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases Finset.mem_union.1 (hD hx) with hxA | hxA
        · exact Or.inl ((h.rl b hbA).unique ⟨hxA, hd x hx b hb⟩ ⟨haA, hd a ha b hb⟩)
        · exact Or.inr ((h.lr a haA).unique ⟨hxA, hd a ha x hx⟩ ⟨hbA, hd a ha b hb⟩)
      · rintro (rfl | rfl)
        exacts [ha, hb]
    · refine Or.inr (Or.inl fun x hx => ?_)
      exact (Finset.mem_union.1 (hD hx)).resolve_left fun hxA => h2 ⟨x, hx, hxA⟩
  · refine Or.inl fun x hx => ?_
    exact (Finset.mem_union.1 (hD hx)).resolve_right fun hxA => h1 ⟨x, hx, hxA⟩

theorem card_union (h : SkewMatched G A A') : (A ∪ A').card = 2 * A.card := by
  rw [Finset.card_union_of_disjoint h.disj, ← h.card_eq, two_mul]

theorem half_eq (h : SkewMatched G A A') (h' : SkewMatched G B B') (e : A ∪ A' = B ∪ B')
    (hB : B ⊆ A) :
    B = A ∧ B' = A' := by
  have hc : A.card = B.card := by
    have := h.card_union
    rw [e, h'.card_union] at this
    omega
  obtain rfl := Finset.eq_of_subset_of_card_le hB hc.le
  refine ⟨rfl, ?_⟩
  rw [← Finset.union_sdiff_cancel_left h'.disj, ← e, Finset.union_sdiff_cancel_left h.disj]

/-- The decomposition is unique unless `card A = 2`. -/
theorem unique (h : SkewMatched G A A') (h' : SkewMatched G B B') (e : A ∪ A' = B ∪ B')
    (h2 : A.card ≠ 2) : B = A ∧ B' = A' ∨ B = A' ∧ B' = A := by
  rcases h.independent_subset (e ▸ Finset.subset_union_left) h'.left with hB | hB | hB
  · exact Or.inl (h.half_eq h' e hB)
  · exact Or.inr (h.symm.half_eq h' ((Finset.union_comm _ _).trans e) hB)
  · refine (h2 ?_).elim
    have := h.card_union
    rw [e, h'.card_union] at this
    omega

/-- When `card A = 2` there is another decomposition. -/
theorem exists_other (h : SkewMatched G A A') (h2 : A.card = 2) :
    ∃ B B', SkewMatched G B B' ∧ B ∪ B' = A ∪ A' ∧ B ≠ A ∧ B ≠ A' := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ ({a, b} : Finset V) := by simp
  have hb : b ∈ ({a, b} : Finset V) := by simp
  obtain ⟨a', ⟨ha', haa⟩, hau⟩ := h.lr a ha
  obtain ⟨b', ⟨hb', hbb⟩, hbu⟩ := h.lr b hb
  have hab' : a' ≠ b' := fun e => hab ((h.rl a' ha').unique ⟨ha, haa⟩ ⟨hb, e ▸ hbb⟩)
  have hA' : A' = {a', b'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [← h.card_eq, h2, Finset.card_pair hab']
  subst hA'
  have dis := Finset.disjoint_left.1 h.disj
  have n1 : a ≠ a' := fun e => dis ha (e ▸ ha')
  have n2 : a ≠ b' := fun e => dis ha (e ▸ hb')
  have n3 : b ≠ a' := fun e => dis hb (e ▸ ha')
  have n4 : b ≠ b' := fun e => dis hb (e ▸ hb')
  have l1 : G.Adj a b' := by
    by_contra hn
    exact hab' (hau b' ⟨hb', hn⟩).symm
  have l2 : G.Adj b a' := by
    by_contra hn
    exact hab' (hbu a' ⟨ha', hn⟩)
  have m1 : ¬ G.Adj a b := h.left a ha b hb
  have m2 : ¬ G.Adj a' b' := h.right a' ha' b' hb'
  refine ⟨{a, a'}, {b, b'}, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with e | e
    exacts [hab e, n2 e, n3 e.symm, hab' e]
  · intro x hx y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [G.irrefl, haa, fun k => haa k.symm, G.irrefl]
  · intro x hx y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [G.irrefl, hbb, fun k => hbb k.symm, G.irrefl]
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨b, ⟨by simp, m1⟩, fun y hy => ?_⟩
      have := hy.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right fun e => hy.2 (e ▸ l1)
    · refine ⟨b', ⟨by simp, m2⟩, fun y hy => ?_⟩
      have := hy.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left fun e => hy.2 (e ▸ l2.symm)
  · intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · refine ⟨a, ⟨by simp, m1⟩, fun x hx => ?_⟩
      have := hx.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right fun e => hx.2 (e ▸ l2.symm)
    · refine ⟨a', ⟨by simp, m2⟩, fun x hx => ?_⟩
      have := hx.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left fun e => hx.2 (e ▸ l1)
  · ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro e
    have : a' ∈ ({a, b} : Finset V) := e ▸ by simp
    exact dis this ha'
  · intro e
    have : a ∈ ({a', b'} : Finset V) := e ▸ by simp
    exact dis ha this

/-- An automorphism carries skew-matched sets to skew-matched sets. -/
theorem image (h : SkewMatched G A A') (f : G ≃g G) : SkewMatched G (A.image f) (A'.image f) where
  disj := (Finset.disjoint_image f.injective).2 h.disj
  left := by
    simp only [Finset.forall_mem_image, f.map_adj_iff]
    exact h.left
  right := by
    simp only [Finset.forall_mem_image, f.map_adj_iff]
    exact h.right
  lr := by
    rw [Finset.forall_mem_image]
    intro x hx
    obtain ⟨y, hy, hu⟩ := h.lr x hx
    refine ⟨f y, ⟨Finset.mem_image_of_mem f hy.1, by rw [f.map_adj_iff]; exact hy.2⟩, ?_⟩
    rintro w ⟨hw, hw'⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    rw [f.map_adj_iff] at hw'
    rw [hu z ⟨hz, hw'⟩]
  rl := by
    rw [Finset.forall_mem_image]
    intro x hx
    obtain ⟨y, hy, hu⟩ := h.rl x hx
    refine ⟨f y, ⟨Finset.mem_image_of_mem f hy.1, by rw [f.map_adj_iff]; exact hy.2⟩, ?_⟩
    rintro w ⟨hw, hw'⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    rw [f.map_adj_iff] at hw'
    rw [hu z ⟨hz, hw'⟩]

end SkewMatched

/-- **The decomposition of a skew-matched union is unique.** The halves of `A ∪ A'` are `A` and
`A'`, up to order, unless `card A = 2`, in which case there is another decomposition. -/
theorem SkewMatched.decomposition_unique [DecidableEq V] {A A' : Finset V}
    (h : SkewMatched G A A') :
    (A.card ≠ 2 → ∀ B B', SkewMatched G B B' → B ∪ B' = A ∪ A' →
      B = A ∧ B' = A' ∨ B = A' ∧ B' = A) ∧
    (A.card = 2 → ∃ B B', SkewMatched G B B' ∧ B ∪ B' = A ∪ A' ∧ B ≠ A ∧ B ≠ A') :=
  ⟨fun h2 _ _ h' e => h.unique h' e.symm h2, h.exists_other⟩

end SkewMatched

/-- A finite form of `SkewMatched` on the lines. -/
def SkewMatchedB (A A' : Finset (Fin 27)) : Prop :=
  Disjoint A A' ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ meetGraph.Adj x y) ∧
    (∀ x ∈ A', ∀ y ∈ A', ¬ meetGraph.Adj x y) ∧
    (∀ x ∈ A, (A'.filter fun y => ¬ meetGraph.Adj x y).card = 1) ∧
      ∀ y ∈ A', (A.filter fun x => ¬ meetGraph.Adj x y).card = 1

instance : DecidableRel SkewMatchedB := fun A A' => by unfold SkewMatchedB; infer_instance

theorem skewMatched_iff (A A' : Finset (Fin 27)) :
    SkewMatched meetGraph A A' ↔ SkewMatchedB A A' := by
  have key : ∀ (T : Finset (Fin 27)) (p : Fin 27 → Prop) [DecidablePred p],
      (T.filter p).card = 1 ↔ ∃! y, y ∈ T ∧ p y := by
    intro T p _
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨a, ha⟩
      have : ∀ y, y ∈ T ∧ p y ↔ y = a := fun y => by
        rw [← Finset.mem_filter, ha, Finset.mem_singleton]
      exact ⟨a, (this a).2 rfl, fun y hy => (this y).1 hy⟩
    · rintro ⟨a, ha, hu⟩
      refine ⟨a, Finset.ext fun y => ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hu y h, fun h => h ▸ ha⟩
  unfold SkewMatchedB
  simp only [key]
  exact ⟨fun h => ⟨h.disj, h.left, h.right, h.lr, h.rl⟩, fun h => ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2⟩⟩

/-! ## The 36 double-sixes -/

/-- The six `{a₀, …, a₅}`. -/
def baseSix : Finset (Fin 27) := {0, 1, 2, 3, 4, 5}

theorem baseSix_mem : baseSix ∈ sixes := mem_sixes.2 ⟨by decide, by decide +kernel⟩

/-- An automorphism fixing `a₀, a₁, a₂` and sending `a₃, a₄, a₅` to `c₄₅, c₃₅, c₃₄` (found by a
program). -/
def sixSwap (x : Fin 27) : Fin 27 :=
  ([0, 1, 2, 26, 25, 24, 17, 13, 12, 9, 10, 11, 8, 7, 14, 15, 16, 6, 18, 19, 20, 21, 22, 23, 5, 4,
    3] : List (Fin 27)).getD x.val 0

theorem sixSwap_facts :
    Function.Injective sixSwap ∧ ∀ u v, meetB (sixSwap u) (sixSwap v) = meetB u v := by
  decide +kernel

theorem skewExtensions_baseTriple_eq : skewExtensions baseTriple = {{3, 4, 5}, {24, 25, 26}} := by
  decide +kernel

theorem sdiff_mem_skewExtensions {τ B : Finset (Fin 27)} (hτ : τ.card = 3) (hB : B ∈ sixes)
    (h : τ ⊆ B) : B \ τ ∈ skewExtensions τ := by
  obtain ⟨h6, hd⟩ := mem_sixes.1 hB
  rw [skewExtensions, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨fun x hx => ?_, ?_⟩, fun x hx y hy =>
    hd x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1⟩
  · rw [Finset.mem_sdiff] at hx
    rw [skewTo, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx.2, fun y hy => hd x hx.1 y (h hy)⟩
  · rw [Finset.card_sdiff_of_subset h, h6, hτ]

/-- **The automorphisms are transitive on the sixes.** -/
theorem exists_iso_six {B : Finset (Fin 27)} (hB : B ∈ sixes) :
    ∃ h : meetGraph ≃g meetGraph, B = baseSix.image h := by
  obtain ⟨τ, hτB, hτ⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by
    rw [(mem_sixes.1 hB).1]; decide)
  have ht : τ ∈ skewTriples := mem_skewTriples.2
    ⟨hτ, fun x hx y hy => (mem_sixes.1 hB).2 x (hτB hx) y (hτB hy)⟩
  obtain ⟨h, rfl⟩ := exists_iso_skewTriple ht
  have hB' := image_mem_sixes h.symm hB
  have hs : baseTriple ⊆ B.image h.symm := by
    rw [← image_symm h baseTriple]
    exact Finset.image_subset_image hτB
  have hm := sdiff_mem_skewExtensions rfl hB' hs
  have e : B.image h.symm = baseTriple ∪ (B.image h.symm \ baseTriple) :=
    (Finset.union_sdiff_of_subset hs).symm
  rw [skewExtensions_baseTriple_eq, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm
  · refine ⟨h, ?_⟩
    rw [← symm_image h B, e, hm]
    rfl
  · refine ⟨(isoOf sixSwap sixSwap_facts.1 sixSwap_facts.2).trans h, ?_⟩
    rw [← symm_image h B, e, hm, ← image_image']
    refine congrArg (Finset.image h) ?_
    change _ = baseSix.image sixSwap
    decide +kernel

/-- The opposite six: the lines meeting exactly five of the lines of `B`. -/
def oppositeSix (B : Finset (Fin 27)) : Finset (Fin 27) := levelSet 5 B

theorem skewMatched_oppositeSix {B : Finset (Fin 27)} (hB : B ∈ sixes) :
    SkewMatched meetGraph B (oppositeSix B) := by
  obtain ⟨h, rfl⟩ := exists_iso_six hB
  rw [oppositeSix, levelSet_image]
  refine SkewMatched.image ((skewMatched_iff _ _).2 ?_) h
  decide +kernel

theorem eq_oppositeSix {B A : Finset (Fin 27)} (hB : B ∈ sixes) (h : SkewMatched meetGraph B A) :
    A = oppositeSix B := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => mem_levelSet.2 ⟨fun hyB =>
    Finset.disjoint_left.1 h.disj hyB hy, ?_⟩) ?_
  · have h1 := ((skewMatched_iff _ _).1 h).2.2.2.2 y hy
    have h2 := Finset.card_filter_add_card_filter_not (s := B) (fun x => ¬ meetGraph.Adj x y)
    rw [h1, (mem_sixes.1 hB).1] at h2
    simp only [not_not] at h2
    simp only [meetGraph.adj_comm y]
    omega
  · rw [← h.card_eq, ← (skewMatched_oppositeSix hB).card_eq]

/-- A double-six: the union of two skew-matched sets of six lines. -/
def IsDoubleSix (X : Finset (Fin 27)) : Prop :=
  ∃ A A', SkewMatched meetGraph A A' ∧ A.card = 6 ∧ A ∪ A' = X

/-- The double-sixes. -/
noncomputable def doubleSixes : Finset (Finset (Fin 27)) := by
  classical exact Finset.univ.filter IsDoubleSix

theorem mem_doubleSixes {X : Finset (Fin 27)} : X ∈ doubleSixes ↔ IsDoubleSix X := by
  classical
  rw [doubleSixes, Finset.mem_filter, and_iff_right (Finset.mem_univ X)]

/-- **Every six `B` lies in exactly one double-six**, `B ∪ oppositeSix B`. -/
theorem doubleSix_containing_iff {B : Finset (Fin 27)} (hB : B ∈ sixes) (X : Finset (Fin 27)) :
    X ∈ doubleSixes ∧ B ⊆ X ↔ X = B ∪ oppositeSix B := by
  constructor
  · rintro ⟨hX, hBX⟩
    obtain ⟨A, A', h, h6, rfl⟩ := mem_doubleSixes.1 hX
    rcases h.independent_subset hBX (mem_sixes.1 hB).2 with hs | hs | hs
    · obtain rfl := Finset.eq_of_subset_of_card_le hs (by rw [h6, (mem_sixes.1 hB).1])
      rw [eq_oppositeSix hB h]
    · obtain rfl := Finset.eq_of_subset_of_card_le hs
        (by rw [← h.card_eq, h6, (mem_sixes.1 hB).1])
      rw [eq_oppositeSix hB h.symm, Finset.union_comm]
    · rw [(mem_sixes.1 hB).1] at hs
      omega
  · rintro rfl
    exact ⟨mem_doubleSixes.2
      ⟨B, oppositeSix B, skewMatched_oppositeSix hB, (mem_sixes.1 hB).1, rfl⟩,
      Finset.subset_union_left⟩

/-- **There are `36` double-sixes.** -/
theorem card_doubleSixes : doubleSixes.card = 36 := by
  have h := Finset.card_mul_eq_card_mul (s := sixes) (t := doubleSixes) (r := fun B X => B ⊆ X)
    (m := 1) (n := 2) (fun B hB => ?_) (fun X hX => ?_)
  · rw [card_sixes] at h
    omega
  · change (doubleSixes.filter (B ⊆ ·)).card = 1
    refine Finset.card_eq_one.2 ⟨B ∪ oppositeSix B, Finset.ext fun X => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact doubleSix_containing_iff hB X
  · change (sixes.filter (· ⊆ X)).card = 2
    obtain ⟨A, A', h, h6, rfl⟩ := mem_doubleSixes.1 hX
    have h6' : A'.card = 6 := h.card_eq ▸ h6
    have hne : A ≠ A' := fun e => by
      have hd := h.disj
      rw [← e, Finset.disjoint_self_iff_empty] at hd
      rw [hd] at h6
      exact absurd h6 (by decide)
    refine Finset.card_eq_two.2 ⟨A, A', hne, Finset.ext fun B => ?_⟩
    rw [Finset.mem_filter, mem_sixes, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hB, hd⟩, hs⟩
      rcases h.independent_subset hs hd with hs | hs | hs
      · exact Or.inl (Finset.eq_of_subset_of_card_le hs (by rw [h6, hB]))
      · exact Or.inr (Finset.eq_of_subset_of_card_le hs (by rw [h6', hB]))
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨h6, h.left⟩, Finset.subset_union_left⟩
      · exact ⟨⟨h6', h.right⟩, Finset.subset_union_right⟩


end LeanPool.TwentySevenLines
