/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Cut

/-!
# Minimal counterexamples and the three changes of target

At each level, minimize total word length, then maximize the number of
distinct letters. Compare higher levels first. There is no bound on the
size or number of competitors. At fixed length the number of distinct
letters is bounded, which is essential to well-foundedness.

The move hypotheses below concern membership in a set of attainable
profiles. They are separate from the arithmetic of strict improvement.
-/

@[expose] public section

open Finset CyclicTowers.Counting

namespace WhiteheadDirect

/-- The two natural-number complexity measures at each level. -/
abbrev Profile := ℕ → ℕ × ℕ

/-- Each distinct letter needs an occurrence. -/
def Valid (p : Profile) : Prop := ∀ d, (p d).2 ≤ (p d).1

/-- Prefer fewer occurrences, then more distinct letters at equal occurrence count. -/
def BetterLevel (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2)

/-- Compare the profiles at the largest active level where they differ. -/
def Better (M : ℕ) (p q : Profile) : Prop :=
  ∃ d ∈ Icc 1 M, (∀ t ∈ Icc 1 M, d < t → p t = q t) ∧ BetterLevel (p d) (q d)

/-- A profile for which the specified set contains no strictly better profile. -/
def Minimal (M : ℕ) (S : Set Profile) (q : Profile) : Prop :=
  ∀ p ∈ S, ¬ Better M p q

private theorem minimizeNat {α : Type*} (S : Set α) (hS : S.Nonempty) (f : α → ℕ) :
    ∃ p ∈ S, ∀ q ∈ S, f p ≤ f q := by
  classical
  have hex : ∃ n, ∃ p ∈ S, f p = n := by
    obtain ⟨p,hp⟩ := hS
    exact ⟨f p,p,hp,rfl⟩
  obtain ⟨p,hp,eq⟩ := Nat.find_spec hex
  refine ⟨p,hp,fun q hq => ?_⟩
  rw [eq]
  exact Nat.find_min' hex ⟨q,hq,rfl⟩

private theorem bestLevel (S : Set Profile) (hS : S.Nonempty)
    (valid : ∀ p ∈ S, Valid p) (d : ℕ) :
    ∃ p ∈ S, ∀ q ∈ S, ¬ BetterLevel (q d) (p d) := by
  obtain ⟨a,ha,ma⟩ := minimizeNat S hS (fun p => (p d).1)
  let T := {p ∈ S | (p d).1 = (a d).1}
  obtain ⟨b,hb,mb⟩ := minimizeNat T ⟨a,ha,rfl⟩ (fun p => (p d).1 - (p d).2)
  refine ⟨b,hb.1,?_⟩
  intro q hq lt
  rcases lt with l|⟨e,l⟩
  · exact (ma q hq).not_gt (l.trans_eq hb.2)
  · have := mb q ⟨hq,e.trans hb.2⟩
    have := valid q hq d
    omega

/-- Descending through a bounded number of levels. The profiles may be
unbounded in length even at a single level. -/
theorem exists_minimal (M : ℕ) (S : Set Profile) (hS : S.Nonempty)
    (valid : ∀ p ∈ S, Valid p) : ∃ p ∈ S, Minimal M S p := by
  induction M generalizing S with
  | zero =>
    obtain ⟨p,hp⟩ := hS
    refine ⟨p,hp,?_⟩
    rintro q _ ⟨d,hd,_⟩
    simp at hd
  | succ M ih =>
    obtain ⟨p,hp,top⟩ := bestLevel S hS valid (M+1)
    let T := {q ∈ S | q (M+1) = p (M+1)}
    obtain ⟨q,hq,mq⟩ := ih T ⟨p,hp,rfl⟩ (fun q h => valid q h.1)
    refine ⟨q,hq.1,?_⟩
    rintro r hr ⟨d,hd,equal,lt⟩
    obtain ⟨dl,du⟩ := mem_Icc.mp hd
    by_cases h : d = M+1
    · subst d
      rw [hq.2] at lt
      exact top r hr lt
    · have eq := equal (M+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩) (by omega)
      refine mq r ⟨hr,eq.trans hq.2⟩ ⟨d,mem_Icc.mpr ⟨dl,by omega⟩,?_,lt⟩
      intro e he
      exact equal e (mem_Icc.mpr ⟨(mem_Icc.mp he).1,Nat.le_succ_of_le (mem_Icc.mp he).2⟩)

/-- Minimize the largest multiplicity first, then compare the levels from
the highest down. No tie-break on the source is needed. -/
theorem exists_optimal {α : Type*} (S : Set α) (hS : S.Nonempty)
    (p : α → Profile) (height : α → ℕ) (valid : ∀ x ∈ S, Valid (p x)) :
    ∃ x ∈ S, Minimal (height x) (p '' {y ∈ S | height y ≤ height x}) (p x) := by
  obtain ⟨a,ha,ma⟩ := minimizeNat S hS height
  let T := {y ∈ S | height y ≤ height a}
  obtain ⟨_,⟨x,hx,rfl⟩,minimal⟩ := exists_minimal (height a) (p '' T)
    ⟨p a,a,⟨ha,le_rfl⟩,rfl⟩ (by rintro _ ⟨y,hy,rfl⟩; exact valid y hy.1)
  refine ⟨x,hx.1,?_⟩
  rw [le_antisymm hx.2 (ma x hx.1)]
  exact minimal

/-- At the highest changed level, a weak improvement is strict. No
condition on lower levels is needed. -/
theorem better_of_tail {M d : ℕ} {p q : Profile} (hd : d ∈ Icc 1 M)
    (tail : ∀ t, d ≤ t → p t = q t ∨ BetterLevel (p t) (q t))
    (strict : BetterLevel (p d) (q d)) : Better M p q := by
  let T := (Icc 1 M).filter fun t => p t ≠ q t
  have hdT : d ∈ T := by
    refine mem_filter.mpr ⟨hd,?_⟩
    intro he
    rw [he] at strict
    simp [BetterLevel] at strict
  let u := T.max' ⟨d,hdT⟩
  have hu : u ∈ T := T.max'_mem _
  obtain ⟨huM,ne⟩ := mem_filter.mp hu
  refine ⟨u,huM,?_,(tail u (T.le_max' d hdT)).resolve_left ne⟩
  intro t ht hut
  by_contra hn
  exact hut.not_ge (T.le_max' _ (mem_filter.mpr ⟨ht,hn⟩))

variable {D A V E J P : Type*} (X : Diagram D A V E J P)
variable [Fintype A]

/-- A letter contributes exactly once if it has positive occurrence count. -/
def present (n : ℕ) : ℕ := if 0 < n then 1 else 0

/-- The complexity pair produced by the diagram at the specified level. -/
def profile (d : ℕ) : ℕ × ℕ :=
  (X.lengths d, ∑ a, present (X.positions a d).card)

theorem distinct_letters (d : ℕ) :
    (profile X d).2 = (univ.filter fun a => 0 < (X.positions a d).card).card := by
  rw [card_filter]
  rfl

theorem valid_profile : Valid (profile X) := by
  intro d
  apply sum_le_sum
  intro a _
  unfold present
  split <;> omega

variable {M : ℕ} {S : Set Profile}

/-- Convert per-letter occurrence counts into the two coordinates. -/
def countProfile (C : A → ℕ → ℕ) (d : ℕ) : ℕ × ℕ :=
  (∑ a, C a d, ∑ a, present (C a d))

/-- A weak decrease of each count either shortens a level or preserves
both its length and its alphabet size. -/
theorem counts_down (C : A → ℕ → ℕ) (d : ℕ)
    (le : ∀ a, C a d ≤ (X.positions a d).card) :
    countProfile C d = profile X d ∨ BetterLevel (countProfile C d) (profile X d) := by
  have h (a : A) (_ : a ∈ (univ : Finset A)) := le a
  rcases (sum_le_sum h).eq_or_lt with he|hl
  · left
    apply Prod.ext he
    apply sum_congr rfl
    intro a ha
    exact congrArg present ((sum_eq_sum_iff_of_le h).mp he a ha)
  · exact .inr (.inl hl)

/-- A strict loss at any positive level suffices when higher counts
do not increase. -/
theorem counts_improve (C : A → ℕ → ℕ) {d : ℕ} (hd : d ∈ Icc 1 M)
    (le : ∀ t, d ≤ t → ∀ a, C a t ≤ (X.positions a t).card)
    (loss : ∃ a, C a d < (X.positions a d).card) :
    Better M (countProfile C) (profile X) := by
  apply better_of_tail hd (fun t ht => counts_down X C t (le t ht))
  obtain ⟨a,ha⟩ := loss
  exact .inl (sum_lt_sum (fun b _ => le d le_rfl b) ⟨a,mem_univ _,ha⟩)

variable [DecidableEq A]

section Deletion
variable [DecidableEq J]

/-- Retain exactly those positions whose face and letter both survive. -/
def remaining (F : Finset J) (L : Finset A) (a : A) (d : ℕ) :=
  ((X.positions a d).filter fun p => X.owner p ∉ F ∧ a ∉ L).card

/-- The complexity after deleting the specified relators and letters. -/
def deleteProfile (F : Finset J) (L : Finset A) : Profile :=
  countProfile (remaining X F L)

/-- Deletion cannot be paid for by a smaller alphabet. At any level
where length is unchanged, every letter has unchanged count. -/
theorem delete_improves (W : X.CyclicWords) (pos : ∀ j, 0 < X.k j)
    (bound : ∀ j, X.k j ≤ M) (F : Finset J) (L : Finset A) (ne : F.Nonempty) :
    Better M (deleteProfile X F L) (profile X) := by
  obtain ⟨j,hj⟩ := ne
  obtain ⟨p,hp⟩ := W.nonempty j
  apply counts_improve X (remaining X F L) (d := 1)
    (mem_Icc.mpr ⟨le_rfl,(pos j).trans_le (bound j)⟩)
  · exact fun _ _ _ => card_le_card (filter_subset _ _)
  · refine ⟨X.letter (W.start p),?_⟩
    apply card_lt_card
    apply filter_ssubset.mpr
    refine ⟨p,mem_filter.mpr ⟨(W.occurs _ _).mpr rfl,?_⟩,?_⟩
    · rw [hp]
      exact pos j
    · exact fun h => h.1 (hp.symm ▸ hj)

/-- The only geometric assumption here is that collapsing a balanced
support gives another competitor, with its precise deletion profile. -/
theorem no_balanced (W : X.CyclicWords) (pos : ∀ j, 0 < X.k j)
    (bound : ∀ j, X.k j ≤ M) (minim : Minimal M S (profile X))
    (collapse : ∀ (F : Finset J) (L : Finset A), F.Nonempty →
      (∀ j ∈ F, ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ L) → F.card = L.card →
      deleteProfile X F L ∈ S) : X.NoBalanced := by
  intro F L ne supp eq
  exact minim _ (collapse F L ne supp eq) (delete_improves X W pos bound F L ne)

end Deletion

/-- Count all letters except one, inserting the occurrence count of its
replacement. This includes the case where the replacement vanishes. -/
def replaceCount (a : A) (d n : ℕ) : ℕ × ℕ :=
  (n + ∑ b ∈ univ.erase a, (X.positions b d).card,
    present n + ∑ b ∈ univ.erase a, present (X.positions b d).card)

theorem profile_at (a : A) (d : ℕ) :
    profile X d = replaceCount X a d (X.positions a d).card := by
  unfold replaceCount profile Diagram.lengths
  rw [add_sum_erase univ (fun b => (X.positions b d).card) (mem_univ a),
    add_sum_erase univ (fun b => present (X.positions b d).card) (mem_univ a)]

section Pivot
variable [DecidableEq D]

/-- Split the vertex according to H, then contract the old pivot letter. -/
def moveProfile (H : Finset D) (i : D) (d : ℕ) : ℕ × ℕ :=
  replaceCount X (X.letter i) d (X.crossings H d)

theorem pivot_improves {d : ℕ} (hd : d ∈ Icc 1 M) {H : Finset D} {i : D}
    (hi : i ∈ H) (close : ∀ x ∈ H, x ≠ i → ∀ y, X.Adj d x y → y ∈ H)
    (inside : ∃ j ∈ H, X.Adj d i j) :
    Better M (moveProfile X H i) (profile X) := by
  apply better_of_tail hd
  · intro t ht
    have le : X.crossings H t ≤ (X.positions (X.letter i) t).card := by
      rw [X.crossings_at_pivot hi ht close]
      exact card_le_card (filter_subset _ _)
    rw [moveProfile,profile_at X (X.letter i)]
    rcases le.eq_or_lt with he|hl
    · exact .inl (congrArg (replaceCount X (X.letter i) t) he)
    · exact .inr (.inl (Nat.add_lt_add_right hl _))
  · rw [moveProfile,profile_at X (X.letter i),X.crossings_at_pivot hi le_rfl close]
    left
    apply Nat.add_lt_add_right
    apply card_lt_card
    obtain ⟨j,hj,p,hp,rfl⟩ := inside
    exact filter_ssubset.mpr ⟨p,hp,fun no => no hj⟩

theorem no_partition (minim : Minimal M S (profile X))
    (pivot : ∀ i H, i ∈ H → X.opp i ∉ H → moveProfile X H i ∈ S) :
    X.NoReducingPartition M := by
  intro i H hi ho d hd close inside
  exact minim _ (pivot i H hi ho) (pivot_improves X hd hi close inside)

end Pivot

section Split
variable [DecidableEq P]

/-- Rename the positions in H. At the positive levels reached by the
new bigon, it contributes one position of each name, once per level. -/
def splitProfile (a : A) (H : Finset P) (q d : ℕ) : ℕ × ℕ :=
  let b := if 0 < q ∧ d ≤ q then 1 else 0
  let s := (X.positions a d ∩ H).card
  let t := (X.positions a d \ H).card
  (X.lengths d + 2 * b, present (s + b) + present (t + b) +
    ∑ a' ∈ univ.erase a, present (X.positions a' d).card)

/-- Above the bigon's multiplicity, the gain is exactly one distinct
letter when both names are used and zero otherwise. -/
theorem split_gain (a : A) (H : Finset P) {q d : ℕ} (hq : q < d) :
    splitProfile X a H q d = ((profile X d).1, (profile X d).2 +
      if 0 < (X.positions a d ∩ H).card ∧ 0 < (X.positions a d \ H).card then 1 else 0) := by
  have hb : ¬ (0 < q ∧ d ≤ q) := fun h => hq.not_ge h.2
  simp only [splitProfile, ite_eq_right hb, Nat.mul_zero, Nat.add_zero]
  apply Prod.ext
  · rfl
  · rw [profile_at X a d]
    simp only [replaceCount, present]
    have := card_inter_add_card_sdiff (X.positions a d) H
    split_ifs <;> omega

theorem split_improves {d q : ℕ} (a : A) (H : Finset P) (hd : d ∈ Icc 1 M)
    (hq : q < d) (hs : (X.positions a d ∩ H).Nonempty)
    (ht : (X.positions a d \ H).Nonempty) :
    Better M (splitProfile X a H q) (profile X) := by
  apply better_of_tail hd
  · intro t h
    rw [split_gain X a H (hq.trans_le h)]
    split
    · exact .inr (.inr ⟨rfl,Nat.lt_succ_self _⟩)
    · exact .inl rfl
  · rw [split_gain X a H hq,ite_eq_left (And.intro (card_pos.mpr hs) (card_pos.mpr ht))]
    exact .inr ⟨rfl,Nat.lt_succ_self _⟩

variable [DecidableEq D] [Fintype E] [DecidableEq E]

theorem no_split (minim : Minimal M S (profile X))
    (split : ∀ i H, H ⊆ X.occ (X.letter i) → H.Nonempty → (X.occ (X.letter i) \ H).Nonempty →
      (X.mixed i H).card ≤ M → splitProfile X (X.letter i) H (X.mixed i H).card ∈ S) :
    X.NoImprovingSplit M := by
  intro i H sub ne rest le d hd hq hs ht
  exact minim _ (split i H sub ne rest le) (split_improves X _ _ hd hq hs ht)

end Split
end WhiteheadDirect
