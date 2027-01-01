/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Products

/-! # A packing along cycles
Use maximal disjoint m-step segments. Every retained point lies within m
steps, forwards or backwards, of its assigned centre. -/

@[expose] public section

namespace BabaiDiameter

-- PolyListBoxes
section


namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {h : Perm V} {m t : ℕ}

/--
The filtered set `univ.filter fun x => m ≤ period h x ∧ (cyc h (period h x)).card ≤ t` used
by `Short`.
-/
def retained (h : Perm V) (t m : ℕ) : Finset V :=
  univ.filter fun x => m ≤ period h x ∧ (cyc h (period h x)).card ≤ t

/-- The segment given by `(range m).image fun j => (h ^ j) x`. -/
def segment (h : Perm V) (m : ℕ) (x : V) :=
  (range m).image fun j => (h ^ j) x

/-- The filtered set `univ.filter fun x => a x = b x` used by `Short`. -/
def agree (a b : Perm V) :=
  univ.filter fun x => a x = b x

theorem segment_card {x : V} (hx : m ≤ period h x) : (segment h m x).card = m := by
  have he (a b : ℕ) (ha : a < m) (hb : b < m) (hh : (h ^ a) x = (h ^ b) x) : b ≤ a := by
    by_contra! e
    have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt e) (diff_period h e.le hh)
    omega
  refine (card_image_iff.mpr ?_).trans (card_range m)
  intro a ha b hb hh
  exact Nat.le_antisymm (he b a (mem_range.mp hb) (mem_range.mp ha) hh.symm)
    (he a b (mem_range.mp ha) (mem_range.mp hb) hh)

omit [Fintype V] [DecidableEq V] in
theorem commute_shift {a b : Perm V} (ha : a * h = h * a) (hb : b * h = h * b) (j : ℕ) (x : V) :
    a ((h ^ j) x) = b ((h ^ j) x) ↔ a x = b x := by
  have ca : Commute a h := ha
  have cb : Commute b h := hb
  rw [← Perm.mul_apply,← Perm.mul_apply, (ca.pow_right j).eq, (cb.pow_right j).eq,
    Perm.mul_apply, Perm.mul_apply, Equiv.apply_eq_iff_eq]

omit [Fintype V] in
theorem segment_inter {x y : V} (hxy : ¬Disjoint (segment h m x) (segment h m y)) :
    (∃ i < m, (h ^ i) x = y) ∨ (∃ i < m, (h ^ i) y = x) := by
  obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp hxy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  obtain ⟨j, hj, he⟩ := mem_image.mp hz'
  rcases le_total j i with hij|hij
  · left
    refine ⟨i-j, (Nat.sub_le ..).trans_lt (mem_range.mp hi), (h ^ j).injective ?_⟩
    rw [← Perm.mul_apply,← pow_add, Nat.add_sub_of_le hij, he]
  · right
    refine ⟨j-i, (Nat.sub_le ..).trans_lt (mem_range.mp hj), (h ^ i).injective ?_⟩
    rw [← Perm.mul_apply,← pow_add, Nat.add_sub_of_le hij, he]

/-- The bins data used by `Short`, carrying `centres`, `pick`, `sub`, `packed`, `assigned`. -/
structure Bins (h : Perm V) (t m : ℕ) where
  /-- The centres component of `Bins`, of type `Finset V`. -/
  centres : Finset V
  /-- The pick component of `Bins`, of type `V → V`. -/
  pick : V → V
  sub : centres ⊆ retained h t m
  packed : (centres : Set V).PairwiseDisjoint (segment h m)
  assigned : ∀ x ∈ retained h t m,
    pick x ∈ centres ∧ ¬Disjoint (segment h m x) (segment h m (pick x))

theorem make_bins (h : Perm V) (t m : ℕ) (hm : 1 ≤ m) : Nonempty (Bins h t m) := by
  classical
  let X := retained h t m
  let M := X.powerset.filter fun C : Finset V => (C : Set V).PairwiseDisjoint (segment h m)
  have hM : M.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image M Finset.card hM
  obtain ⟨hc, hdis⟩ := mem_filter.mp hC
  have hs := mem_powerset.mp hc
  have H (x : V) : ∃ y, x ∈ X → y ∈ C ∧ ¬Disjoint (segment h m x) (segment h m y) := by
    by_cases hx : x ∈ X
    swap
    · exact ⟨x, fun hx' => False.elim (hx hx')⟩
    by_contra! hno
    have hne : x ∉ C := by
      intro he
      have hd := (hno x).2 he
      have hx' := mem_image_of_mem (fun j => (h ^ j) x) (mem_range.mpr hm)
      exact disjoint_left.mp hd hx' hx'
    have hsub : insert x C ∈ M := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs),?_⟩
      intro a ha₀ b hb₀ he
      rcases mem_insert.mp ha₀ with rfl|ha <;> rcases mem_insert.mp hb₀ with rfl|hb
      · exact False.elim (he rfl)
      · exact (hno _).2 hb
      · exact ((hno _).2 ha).symm
      · exact hdis ha hb he
    have hn := hmax _ hsub
    rw [card_insert_of_notMem hne] at hn
    omega
  choose f hf using H
  exact ⟨⟨C, f, hs, hdis, hf⟩⟩

namespace Bins
variable (B : Bins h t m)

/-- The filtered set `(retained h t m).filter fun x => B.pick x = y` used by `Bins`. -/
def box (y : V) := (retained h t m).filter fun x => B.pick x = y

theorem in_box {x : V} (hx : x ∈ retained h t m) : x ∈ B.box (B.pick x) :=
  mem_filter.mpr ⟨hx, rfl⟩

theorem box_card (y : V) : (B.box y).card ≤ 2 * m := by
  have hs : B.box y ⊆ segment h m y ∪ (range m).image (fun j => (h ^ j)⁻¹ y) := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    have hxy := (B.assigned x hx).2
    rw [he] at hxy
    rcases segment_inter hxy with ⟨i, hi, he'⟩|⟨i, hi, he'⟩
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr hi,
        (h ^ i).symm_apply_eq.mpr he'.symm⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hi, he'⟩)
  refine ((card_le_card hs).trans (card_union_le _ _)).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans_eq (card_range _))
    (card_image_le.trans_eq (card_range _))

theorem centre_agree {a b : Perm V} (ha : a * h = h * a) (hb : b * h = h * b)
    {x : V} (hx : x ∈ retained h t m) :
    a (B.pick x) = b (B.pick x) ↔ a x = b x := by
  rcases segment_inter (B.assigned x hx).2 with ⟨i, _, he⟩|⟨i, _, he⟩
  · rw [← he, commute_shift ha hb]
  · exact ((commute_shift ha hb i (B.pick x)).symm.trans
      (show a ((h ^ i) (B.pick x)) = b ((h ^ i) (B.pick x)) ↔ a x = b x by rw [he]))

theorem extend {a b : Perm V} (ha : a * h = h * a) (hb : b * h = h * b)
    {x y : V} (hx : x ∈ retained h t m) (hy : y ∈ retained h t m)
    (e : B.pick x = B.pick y) (he : a x = b x) : a y = b y :=
  (B.centre_agree ha hb hy).mp (by rw [← e]; exact (B.centre_agree ha hb hx).mpr he)

theorem total_segments {D : Finset V} (hd : D ⊆ B.centres) :
    (D.biUnion (segment h m)).card = D.card * m := by
  have hs : (D : Set V).PairwiseDisjoint (segment h m) :=
    fun _ hx _ hy hne => B.packed (hd hx) (hd hy) hne
  rw [card_biUnion hs]
  refine (sum_congr rfl (fun x hx => segment_card (h := h)
    ((mem_filter.mp (B.sub (hd hx))).2.1))).trans ?_
  rw [sum_const, smul_eq_mul]

theorem centre_count : B.centres.card * m ≤ Fintype.card V := by
  rw [← B.total_segments Subset.rfl]
  exact card_le_univ _

theorem agree_count {a b : Perm V} (ha : a * h = h * a) (hb : b * h = h * b) :
    (B.centres.filter fun x => a x = b x).card * m ≤ (agree a b).card := by
  rw [← B.total_segments (filter_subset _ _)]
  refine card_le_card ?_
  intro z hz
  obtain ⟨x, hx, hz⟩ := mem_biUnion.mp hz
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _, (commute_shift ha hb _ _).mpr (mem_filter.mp hx).2⟩

end Bins
end
end PolyDiam.Short

end

-- PolyListStack
section

/-! # Finding a path in a dense graph with no small dense part
Use a maximal partial depth-first search. An extension or a return both
increase twice the number of finished vertices plus the stack length. -/
namespace PolyDiam.Short.Graph
open Finset
variable {X : Type} [DecidableEq X] {Y : Type} {s : ℕ}

/-- The walk data used by `Graph`, carrying `mem`, `inj`, `linked`. -/
structure Walk (Adj : X → X → Prop) (B : Finset X) (p : ℕ → X) (d : ℕ) : Prop where
  mem : ∀ i < d, p i ∈ B
  inj : ∀ i < d, ∀ j < d, p i = p j → i = j
  linked : ∀ i, i + 1 < d → Adj (p i) (p (i + 1))

/-- The seen given by `U ∪ (range d).image p`. -/
def seen (U : Finset X) (p : ℕ → X) (d : ℕ) := U ∪ (range d).image p

theorem mem_seen {U : Finset X} {p : ℕ → X} {d : ℕ} {x : X} :
    x ∈ seen U p d ↔ x ∈ U ∨ ∃ j < d, p j = x := by simp [seen, mem_image]

/-- The stack data used by `Graph`, carrying `sub`, `bound`, `fresh`, `closed`. -/
structure Stack (Adj : X → X → Prop) (B : Finset X) (s : ℕ)
    (U : Finset X) (p : ℕ → X) (d : ℕ) : Prop extends Walk Adj B p d where
  sub : U ⊆ B
  bound : U.card ≤ s
  fresh : ∀ i < d, p i ∉ U
  closed : ∀ x ∈ U, ∀ y ∈ B, Adj x y → y ∈ seen U p d

variable {Adj : X → X → Prop} {B U : Finset X} {p : ℕ → X} {d : ℕ}

theorem Stack.push (H : Stack Adj B s U p d) {y : X} (hy : y ∈ B) (hf : y ∉ seen U p d)
    (he : ∀ i, i + 1 = d → Adj (p i) y) :
    Stack Adj B s U (Function.update p d y) (d + 1) := by
  let q := Function.update p d y
  have h₁ (i) (hi : i < d) : q i = p i := Function.update_of_ne hi.ne _ _
  have h₂ : q d = y := Function.update_self _ _ _
  have h₃ (i) (hi : i < d) : p i ≠ y := fun h =>
    hf (mem_seen.mpr (.inr ⟨i, hi, h⟩))
  change Stack Adj B s U q (d + 1)
  refine ⟨⟨?_,?_,?_⟩, H.sub, H.bound,?_,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|rfl
    · rw [h₁ i e]
      exact H.mem i e
    · rwa [h₂]
  · intro i hi j hj e
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ei|rfl <;>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ej|rfl
    · rw [h₁ _ ei, h₁ _ ej] at e
      exact H.inj _ ei _ ej e
    · rw [h₁ _ ei, h₂] at e
      exact False.elim (h₃ _ ei e)
    · rw [h₁ _ ej, h₂] at e
      exact False.elim (h₃ _ ej e.symm)
    · rfl
  · intro i hi
    rw [h₁ i (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
    · rw [h₁ _ e]
      exact H.linked i e
    · rw [e, h₂]
      exact he i e
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
    · rw [h₁ i e]
      exact H.fresh _ e
    rw [e, h₂]
    exact fun h => hf (mem_seen.mpr (.inl h))
  intro x hx z hz e
  apply mem_seen.mpr
  rcases mem_seen.mp (H.closed x hx z hz e) with h|⟨i, hi, rfl⟩
  · exact .inl h
  exact .inr ⟨i, by omega, h₁ i hi⟩

theorem Stack.pop (H : Stack Adj B s U p (d + 1)) (hu : U.card < s)
    (he : ∀ y ∈ B, Adj (p d) y → y ∈ seen U p (d + 1)) :
    Stack Adj B s (insert (p d) U) p d := by
  have hsub : seen U p (d + 1) ⊆ seen (insert (p d) U) p d := by
    intro x hx
    apply mem_seen.mpr
    rcases mem_seen.mp hx with h|⟨i, hi, rfl⟩
    · exact .inl (mem_insert_of_mem h)
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|rfl
    · exact .inr ⟨i, e, rfl⟩
    · exact .inl (mem_insert_self ..)
  refine ⟨⟨fun i hi => H.mem i (by omega), fun i hi j hj => H.inj i (by omega) j (by omega),
    fun i hi => H.linked i (by omega)⟩, insert_subset (H.mem d (by omega)) H.sub,?_,?_,?_⟩
  · exact (card_insert_le _ _).trans hu
  · intro i hi h
    rcases mem_insert.mp h with e|e
    · exact hi.ne (H.inj i (by omega) d (by omega) e)
    · exact H.fresh i (by omega) e
  intro x hx y hy e
  apply hsub
  rcases mem_insert.mp hx with rfl|h
  · exact he y hy e
  exact H.closed x h y hy e

theorem blocked (hs : 0 < s) (hb : s < B.card)
    (hn : ¬ ∃ p, Walk Adj B p (s + 1)) :
    ∃ U p d, Stack Adj B s U p d ∧ U.card = s ∧ d ≤ s := by
  classical
  have hd {U p d} (H : Stack Adj B s U p d) : d ≤ s := by
    by_contra! h
    exact hn ⟨p, fun i hi => H.mem i (hi.trans_le h),
      fun i hi j hj => H.inj i (hi.trans_le h) j (hj.trans_le h),
      fun i hi => H.linked i (hi.trans_le h)⟩
  let A := (range (3 * s + 1)).filter fun c =>
    ∃ U p d, Stack Adj B s U p d ∧ 2 * U.card + d = c
  have hm {U p d} (H : Stack Adj B s U p d) : 2 * U.card + d ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr (by have := hd H; have := H.bound; omega), U, p, d, H, rfl⟩
  obtain ⟨y, _⟩ := card_pos.mp (hs.trans hb)
  have he : Stack Adj B s ∅ (fun _ => y) 0 :=
    ⟨⟨by simp, by simp, by simp⟩, empty_subset _, by simp, by simp, by simp⟩
  obtain ⟨c, hc, hmax⟩ := exists_max_image A id ⟨_, hm he⟩
  obtain ⟨U, p, d, H, rfl⟩ := (mem_filter.mp hc).2
  refine ⟨U, p, d, H,?_, hd H⟩
  apply le_antisymm H.bound
  by_contra! hu
  cases d with
  | zero =>
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B \ U).card by
      rw [card_sdiff_of_subset H.sub]; omega)
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    have hst := H.push hx (by simpa [seen] using hx') (by simp)
    have h := hmax _ (hm hst)
    simp at h
  | succ d =>
    by_cases he : ∃ x ∈ B, Adj (p d) x ∧ x ∉ seen U p (d + 1)
    · obtain ⟨x, hx, ha, hx'⟩ := he
      have hst := H.push hx hx' (by intro i hi; rwa [Nat.succ.inj hi])
      have h := hmax _ (hm hst)
      simp at h
    push Not at he
    have h := hmax _ (hm (H.pop hu he))
    simp only [id_eq, card_insert_of_notMem (H.fresh d (by omega))] at h
    omega

end PolyDiam.Short.Graph

end

-- PolyListPath
section

/-! # Paths in a bipartite multigraph
Edges are labelled. The only randomness to be checked later is the
absence of 4s marked edges on at most 2s vertices. -/
namespace PolyDiam.Short.Graph
open Finset
variable {X Y : Type} [DecidableEq X] {s : ℕ}
    {E : Finset Y} {B : Finset X} {u v : Y → X}

/-- The filtered set `E.filter fun y => u y ∈ B ∧ v y ∈ B` used by `Graph`. -/
def inside (E : Finset Y) (u v : Y → X) (B : Finset X) :=
  E.filter fun y => u y ∈ B ∧ v y ∈ B

/-- The joins given by `(u y = a ∧ v y = b) ∨ (u y = b ∧ v y = a)`. -/
def Joins (u v : Y → X) (y : Y) (a b : X) :=
  (u y = a ∧ v y = b) ∨ (u y = b ∧ v y = a)

/-- The existence condition `∃ y ∈ E, Joins u v y a b`. -/
def adjacent (E : Finset Y) (u v : Y → X) (a b : X) :=
  ∃ y ∈ E, Joins u v y a b

theorem dense (hcover : ∀ e ∈ E, u e ∈ B ∧ v e ∈ B)
    (hd : 4 * s + 4 * B.card ≤ E.card)
    (hs : ∀ D ⊆ B, D.card ≤ 2 * s → (inside E u v D).card < 4 * s) :
    ∃ D ⊆ B, s < D.card ∧ ∀ U ⊆ D,
      (inside E u v (D \ U)).card + 4 * U.card ≤ (inside E u v D).card := by
  let f (D : Finset X) := (inside E u v D).card + 4 * (B.card - D.card)
  obtain ⟨D, hD, hm⟩ := exists_max_image B.powerset f ⟨B, mem_powerset.mpr Subset.rfl⟩
  have hdb := mem_powerset.mp hD
  refine ⟨D, hdb,?_,?_⟩
  · have h := hm B (mem_powerset.mpr Subset.rfl)
    unfold f at h
    have he : inside E u v B = E := filter_eq_self.mpr hcover
    rw [he] at h
    by_contra! hsmall
    have ht := hs D hdb (by omega)
    omega
  intro U hu
  have hm' := hm (D \ U) (mem_powerset.mpr (sdiff_subset.trans hdb))
  unfold f at hm'
  rw [card_sdiff_of_subset hu] at hm'
  have := card_le_card hu
  have := card_le_card hdb
  omega

theorem walk_exists (hcover : ∀ e ∈ E, u e ∈ B ∧ v e ∈ B)
    (hd : 4 * s + 4 * B.card ≤ E.card) (hp : 0 < s)
    (hs : ∀ D ⊆ B, D.card ≤ 2 * s → (inside E u v D).card < 4 * s) :
    ∃ p, Walk (adjacent E u v) B p (s + 1) := by
  classical
  obtain ⟨D, hD, hb, hm⟩ := dense hcover hd hs
  suffices hex : ∃ p, Walk (adjacent E u v) D p (s + 1) by
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, fun i hi => hD (hp.mem i hi), hp.inj, hp.linked⟩
  by_contra hno
  obtain ⟨U, p, d, H, hu, hds⟩ := blocked hp hb hno
  have hseen : seen U p d ⊆ D := by
    intro x hx
    rcases mem_seen.mp hx with h|⟨i, hi, rfl⟩
    · exact H.sub h
    exact H.mem i hi
  have hn : (seen U p d).card ≤ 2 * s := by
    refine (card_union_le _ _).trans ?_
    have hh : ((range d).image p).card ≤ d := card_image_le.trans_eq (card_range _)
    omega
  have hinside : inside E u v D ⊆
      inside E u v (D \ U) ∪ inside E u v (seen U p d) := by
    intro e he
    obtain ⟨he, h₁, h₂⟩ := mem_filter.mp he
    by_cases hx : u e ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨he, mem_seen.mpr (.inl hx),
        H.closed _ hx _ h₂ ⟨e, he,.inl ⟨rfl, rfl⟩⟩⟩)
    by_cases hy : v e ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨he,
        H.closed _ hy _ h₁ ⟨e, he,.inr ⟨rfl, rfl⟩⟩, mem_seen.mpr (.inl hy)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨he, mem_sdiff.mpr ⟨h₁, hx⟩, mem_sdiff.mpr ⟨h₂, hy⟩⟩)
  have he := (hm U H.sub).trans ((card_le_card hinside).trans (card_union_le _ _))
  exact (hs _ (hseen.trans hD) hn).not_ge (by simpa only [hu] using Nat.le_of_add_le_add_left he)

omit [DecidableEq X] in
theorem walk_edges {p : ℕ → X} (h : Walk (adjacent E u v) B p (s + 1)) :
    ∃ e : Fin s → Y, Function.Injective e ∧
      ∀ i : Fin s, e i ∈ E ∧ Joins u v (e i) (p i.val) (p (i.val + 1)) := by
  have h' (i : Fin s) : ∃ z ∈ E, Joins u v z (p i.val) (p (i.val + 1)) :=
    h.linked _ (Nat.succ_lt_succ i.isLt)
  choose e he hf using h'
  refine ⟨e,?_, fun i => ⟨he i, hf i⟩⟩
  intro i j hij
  have hj := hf j
  rw [← hij] at hj
  have hi := i.isLt
  have hj' := j.isLt
  apply Fin.ext
  rcases hf i with ⟨h₁, h₂⟩|⟨h₁, h₂⟩ <;> rcases hj with ⟨h₃, h₄⟩|⟨h₃, h₄⟩ <;>
    have hx := h.inj _ (by omega) _ (by omega) (h₁.symm.trans h₃) <;>
    have hy := h.inj _ (by omega) _ (by omega) (h₂.symm.trans h₄) <;> omega

variable {Z : Type} [DecidableEq Z]

/-- The front given by `if d then x else y`. -/
def front (x y : Z) (d : Bool) := if d then x else y

/-- The back given by `if d then y else x`. -/
def back (x y : Z) (d : Bool) := if d then y else x

/-- The route data used by `Graph`, carrying `injective`, `edges`, `turn`, `matchBox`. -/
structure Route (E : Finset Y) (x y : Y → Z) (e : Fin s → Y) (d : Fin s → Bool) : Prop where
  injective : Function.Injective e
  edges : ∀ i, e i ∈ E
  turn : ∀ i j : Fin s, i.val + 1 = j.val → d j = !(d i)
  matchBox : ∀ i j : Fin s, i.val + 1 = j.val →
    back (x (e i)) (y (e i)) (d i) = front (x (e j)) (y (e j)) (d j)

theorem route {x y : Y → Z} {C : Finset (Z ⊕ Z)}
    (hcover : ∀ e ∈ E, Sum.inl (x e) ∈ C ∧ Sum.inr (y e) ∈ C)
    (hd : 4 * s + 4 * C.card ≤ E.card) (hp : 0 < s)
    (hs : ∀ D ⊆ C, D.card ≤ 2 * s →
      (inside E (fun e => Sum.inl (x e)) (fun e => Sum.inr (y e)) D).card < 4 * s) :
    ∃ (e : Fin s → Y) (d : Fin s → Bool), Route E x y e d := by
  obtain ⟨p, hp'⟩ := walk_exists (u := fun e => Sum.inl (x e)) (v := fun e => Sum.inr (y e))
    hcover hd hp hs
  obtain ⟨e, he, hj⟩ := walk_edges hp'
  have hd' (i : Fin s) : ∃ d : Bool,
      p i.val = (if d then Sum.inl (x (e i)) else Sum.inr (y (e i))) ∧
      p (i.val + 1) = (if d then Sum.inr (y (e i)) else Sum.inl (x (e i))) := by
    rcases (hj i).2 with ⟨hx, hy⟩|⟨hx, hy⟩
    · exact ⟨true, hx.symm, hy.symm⟩
    · exact ⟨false, hy.symm, hx.symm⟩
  choose d hf hb using hd'
  refine ⟨e, d, he, fun i => (hj i).1,?_,?_⟩ <;> intro i j h
  all_goals
    have hr := hb i
    rw [h, hf j] at hr
    cases hi : d i <;> cases hj : d j <;> simp_all only [back, front,
      Bool.false_eq_true,↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Bool.not_false,
      Bool.not_true]

end PolyDiam.Short.Graph

end

-- PolyListMass
section

/-! # Finite event bounds and counting certificates -/
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section

/-- The distance data used by `Short`, carrying `w`, `nn`, `total`. -/
structure Dist (Ω : Type) [Fintype Ω] where
  /-- The `w` component of `Dist`, of type `Ω → ℝ`. -/
  w : Ω → ℝ
  nn : ∀ u, 0 ≤ w u
  total : ∑ u, w u = 1

namespace Dist
variable {Ω : Type} [Fintype Ω] (p : Dist Ω)

/-- The sum over `u` of `p.w u * f u`. -/
def avg (f : Ω → ℝ) := ∑ u, p.w u * f u

/-- The mass data in the distance construction. -/
def mass (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ u, if P u then p.w u else 0

theorem mono {f g : Ω → ℝ} (h : ∀ u, f u ≤ g u) : p.avg f ≤ p.avg g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (p.nn u)

theorem const (a : ℝ) : p.avg (fun _ => a) = a := by rw [avg,← sum_mul, p.total, one_mul]

theorem add (f g : Ω → ℝ) : p.avg (fun u => f u + g u) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem scale (a : ℝ) (f : Ω → ℝ) : p.avg (fun u => a * f u) = a * p.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem exchange {I : Type} (A : Finset I) (f : Ω → I → ℝ) :
    p.avg (fun u => ∑ i ∈ A, f u i) = ∑ i ∈ A, p.avg (fun u => f u i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem ind (P : Ω → Prop) [DecidablePred P] :
    p.avg (fun u => if P u then 1 else 0) = p.mass P := by
  unfold avg mass
  refine sum_congr rfl fun u _ => ?_
  by_cases h : P u <;> simp [h]

theorem nonneg (P : Ω → Prop) : 0 ≤ p.mass P := by
  unfold mass
  exact sum_nonneg fun u _ => by split <;> first | exact p.nn _ | exact le_rfl

theorem bound {P Q : Ω → Prop} (h : ∀ u, P u → Q u) : p.mass P ≤ p.mass Q := by
  unfold mass
  refine sum_le_sum fun u _ => ?_
  by_cases h₁ : P u
  · simp [h₁, h u h₁]
  by_cases h₂ : Q u <;> simp [h₁, h₂, p.nn u]

theorem zero {P : Ω → Prop} (h : ∀ u, ¬P u) : p.mass P = 0 := by simp [mass, h]

theorem fail (P : Ω → Prop) : p.mass (fun u => ¬P u) + p.mass P = 1 := by
  unfold mass
  rw [← sum_add_distrib,← p.total]
  exact sum_congr rfl fun u _ => by by_cases h : P u <;> simp [h]

theorem union {P Q R : Ω → Prop} (h : ∀ u, P u → Q u ∨ R u) :
    p.mass P ≤ p.mass Q + p.mass R := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have hn := p.nn u
  have he := h u
  split_ifs <;> first | linarith only [hn] | tauto

theorem upper (P : Ω → Prop) : p.mass P ≤ 1 := by
  linarith only [p.fail P, p.nonneg (fun u => ¬P u)]

theorem markov {f : Ω → ℝ} {P : Ω → Prop} {a : ℝ}
    (hn : ∀ u, 0 ≤ f u) (hh : ∀ u, P u → a ≤ f u) : a * p.mass P ≤ p.avg f := by
  classical
  rw [← p.ind P,← scale]
  apply p.mono
  intro u
  split
  next h => simpa using hh _ h
  next => simpa using hn u

theorem cover {I : Type} {P : Ω → Prop} (A : Finset I) (f : I → Ω → Prop)
    (hc : ∀ u, P u → ∃ i ∈ A, f i u) :
    p.mass P ≤ ∑ i ∈ A, p.mass (f i) := by
  classical
  simp_rw [← p.ind]
  rw [← p.exchange A (fun u i => if f i u then 1 else 0)]
  apply p.mono
  intro u
  split
  next h =>
    obtain ⟨i, hi, he⟩ := hc u h
    rw [sum_boole]
    exact_mod_cast (show 1 ≤ (A.filter fun i => f i u).card from
      card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩)
  next => exact sum_nonneg fun _ _ => by split <;> norm_num

theorem cover_bound {I : Type} {P : Ω → Prop} (A : Finset I) (f : I → Ω → Prop)
    (hc : ∀ u, P u → ∃ i ∈ A, f i u) {e : ℝ} (hh : ∀ i ∈ A, p.mass (f i) ≤ e) :
    p.mass P ≤ A.card * e :=
  (p.cover A f hc).trans ((sum_le_card_nsmul _ _ e hh).trans_eq (nsmul_eq_mul ..))

theorem count {I : Type} (A : Finset I) (f : Ω → I → Prop) [∀ u, DecidablePred (f u)] :
    p.avg (fun u => ((A.filter (f u)).card : ℝ)) = ∑ i ∈ A, p.mass (fun u => f u i) := by
  simp_rw [← sum_boole,← p.ind]
  exact p.exchange A (fun u i => if f u i then 1 else 0)

/-- A certificate has a finite name. A fixed name determines a rare
event, even when certificates contain arbitrary auxiliary data. -/
theorem coded {T C : Type} [Fintype C] {P : Ω → Prop} (u : T → Ω) (name : T → C)
    (h : ∀ g, P g → ∃ t, u t = g) {ε : ℝ} (he : 0 ≤ ε)
    (hname : ∀ t, p.mass (fun g => ∃ z, u z = g ∧ name z = name t) ≤ ε) :
    p.mass P ≤ (Fintype.card C : ℝ) * ε := by
  rw [← card_univ]
  refine p.cover_bound univ (fun c g => ∃ z, u z = g ∧ name z = c) ?_ ?_
  · intro g hg
    obtain ⟨t, rfl⟩ := h g hg
    exact ⟨_, mem_univ _, t, rfl, rfl⟩
  · intro c _
    by_cases h' : ∃ t, name t = c
    · obtain ⟨t, rfl⟩ := h'
      exact hname t
    rw [p.zero (by rintro g ⟨z, _, e⟩; exact h' ⟨z, e⟩)]
    exact he

theorem large {D : Type} [Fintype D] (f : Ω → D → Prop) [∀ u, DecidablePred (f u)]
    (h : ∀ d, (1 : ℝ) / 2 ≤ p.mass (fun u => f u d)) :
    ∃ u, p.w u ≠ 0 ∧ Fintype.card D ≤ 2 * (univ.filter (f u)).card := by
  have h₁ : Fintype.card D * (1 / 2 : ℝ) ≤
      p.avg (fun u => ((univ.filter (f u)).card : ℝ)) := by
    rw [p.count]
    simpa only [sum_const, nsmul_eq_mul, card_univ] using sum_le_sum (s := univ) fun d _ => h d
  obtain ⟨z, hz⟩ : ∃ z, 0 < p.w z := by
    by_contra! h'
    have hn := sum_nonpos (s := univ) fun u _ => h' u
    rw [p.total] at hn
    norm_num at hn
  by_contra! hall
  have hl (u) (hu : p.w u ≠ 0) :
      p.w u * ((univ.filter (f u)).card : ℝ) < p.w u * ((Fintype.card D : ℝ) * (1 / 2)) := by
    apply mul_lt_mul_of_pos_left _ (lt_of_le_of_ne (p.nn _) (Ne.symm hu))
    have ht : 2 * ((univ.filter (f u)).card : ℝ) < Fintype.card D := by exact_mod_cast hall u hu
    linarith
  apply h₁.not_gt
  refine lt_of_lt_of_eq ?_ (p.const _)
  refine sum_lt_sum (fun u _ => ?_) ⟨z, mem_univ _, hl z hz.ne'⟩
  by_cases he : p.w u = 0
  · simp [he]
  exact (hl u he).le

end Dist
end
end PolyDiam.Short

end

-- PolyListArrows
section

/-! # Point prescriptions for independent connectors -/
namespace PolyDiam.Short
open Finset Real Equiv LowDegree Law
noncomputable section

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
    {p : Dist Ω} {G H : Ω → Perm V} {k : ℕ} {a : ℝ}

/-- The uniform condition on spread used in the short argument. -/
def Spread (p : Dist Ω) (G : Ω → Perm V) (k : ℕ) (a : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ k →
    ∀ x y : I → V, Function.Injective x →
    p.mass (fun g => ∀ i, G g (x i) = y i) ≤ a ^ (Fintype.card I)

/-- The pair spread data used by `Short`, carrying `fst`, `snd`, `both`. -/
structure PairSpread (p : Dist Ω) (G H : Ω → Perm V) (k : ℕ) (a : ℝ) : Prop where
  fst : Spread p G k a
  snd : Spread p H k a
  both : ∀ {I J : Type} [Fintype I] [Fintype J],
    Fintype.card I ≤ k → Fintype.card J ≤ k →
    ∀ (x y : I → V) (z w : J → V), Function.Injective x → Function.Injective z →
    p.mass (fun g => (∀ i, G g (x i) = y i) ∧ (∀ j, H g (z j) = w j)) ≤
      a ^ (Fintype.card I) * a ^ (Fintype.card J)

omit [Fintype V] [DecidableEq V] in
theorem spread_inv (hg : Spread p G k a) (ha : 0 ≤ a) (b : Perm V) :
    Spread p (fun u => (G u * b)⁻¹) k a := by
  classical
  intro I _ hi x y hx
  by_cases h : Function.Injective y
  · refine (p.bound ?_).trans (hg hi (fun i => b (y i)) x (b.injective.comp h))
    intro g h i
    exact ((G g * b).symm_apply_eq.mp (h i)).symm
  rw [p.zero ?_]
  · positivity
  intro g he
  exact h fun i j hij => hx ((G g * b)⁻¹.injective (by rw [he, he, hij]))

omit [Fintype V] [DecidableEq V] in
theorem pair_inv (hg : PairSpread p G H k a) (ha : 0 ≤ a) (b c : Perm V) :
    PairSpread p (fun u => (G u * b)⁻¹) (fun u => (H u * c)⁻¹) k a := by
  classical
  refine ⟨spread_inv hg.fst ha b, spread_inv hg.snd ha c,?_⟩
  intro I J _ _ hi hj x y z w hx hz
  by_cases h : Function.Injective y ∧ Function.Injective w
  · refine (p.bound ?_).trans (hg.both hi hj (fun i => b (y i)) x (fun j => c (w j)) z
      (b.injective.comp h.1) (c.injective.comp h.2))
    intro g he
    exact ⟨fun i => ((G g * b).symm_apply_eq.mp (he.1 i)).symm,
      fun j => ((H g * c).symm_apply_eq.mp (he.2 j)).symm⟩
  rw [p.zero ?_]
  · positivity
  intro g he
  exact h ⟨fun i j hij => hx ((G g * b)⁻¹.injective (by rw [he.1, he.1, hij])),
    fun i j hij => hz ((H g * c)⁻¹.injective (by rw [he.2, he.2, hij]))⟩

/-- The single given by `⟨q.w, q.nonneg, q.total⟩`. -/
def single (q : Prob V) : Dist (Perm V) := ⟨q.w, q.nonneg, q.total⟩

/-- The numerical pair used in the short estimate. -/
def pair (q : Prob V) : Dist (Perm V × Perm V) where
  w g := q.w g.1 * q.w g.2
  nn g := mul_nonneg (q.nonneg _) (q.nonneg _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum, q.total, mul_one]

theorem pair_mass (q : Prob V) (A B : Perm V → Prop) :
    (pair q).mass (fun g => A g.1 ∧ B g.2) = (single q).mass A * (single q).mass B := by
  classical
  unfold Dist.mass
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases ha : A x <;> by_cases hb : B y <;> simp [ha, hb, pair, single]

theorem pair_spread {q : Prob V} (ha : 0 ≤ a) (h : Spread (single q) id k a) :
    PairSpread (pair q) Prod.fst Prod.snd k a := by
  have h₁ : (single q).mass (fun _ => True) = 1 := by simp [single, Dist.mass, q.total]
  constructor
  · intro I _ hi x y hx
    have he := pair_mass q (fun g => ∀ i, g (x i) = y i) (fun _ => True)
    simp only [and_true, h₁, mul_one] at he
    exact he.le.trans (h hi x y hx)
  · intro I _ hi x y hx
    have he := pair_mass q (fun _ => True) (fun g => ∀ i, g (x i) = y i)
    simp only [true_and, h₁, one_mul] at he
    exact he.le.trans (h hi x y hx)
  · intro I J _ _ hi hj x y z w hx hz
    rw [pair_mass q (fun g => ∀ i, g (x i) = y i) (fun g => ∀ j, g (z j) = w j)]
    exact mul_le_mul (h hi x y hx) (h hj z w hz) ((single q).nonneg _) (by positivity)

theorem arrow_bound {q : Prob V} (h : Precise q k) {j : ℕ} (hj : j ≤ k)
    (hn : 0 < Fintype.card V) (hm : 2 * j ≤ Fintype.card V)
    (x y : Tuple V j) : q.imageMass x y ≤ (4 / (Fintype.card V : ℝ)) ^ j := by
  let n := Fintype.card V
  have he := (le_abs_self _).trans (h j hj x y)
  rw [WordBall.label_card] at he
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ : (n : ℝ) ^ (-100 * (k : ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n from hn)) (by
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h₂ : ((n.descFactorial j) : ℝ) * q.imageMass x y ≤ 2 := by
    change (n.descFactorial j : ℝ) * q.imageMass x y - 1 ≤ _ at he
    linarith only [he, h₁]
  by_cases hzero : j = 0
  · subst j
    rw [pow_zero]
    unfold Prob.imageMass
    refine le_trans ?_ q.total.le
    exact sum_le_sum fun g _ => by split <;> first | exact le_rfl | exact q.nonneg g
  have hp' : 0 < ((n.descFactorial j) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  apply le_of_mul_le_mul_left _ hp'
  refine h₂.trans ?_
  have hsub : (n : ℝ) / 2 ≤ (n + 1-j : ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (n + 1-j) * 2 by omega)
  have hb : ((n : ℝ) / 2) ^ j ≤ (n.descFactorial j : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hsub _).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial n j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (4 / (n : ℝ)) ^ j))
  rw [← mul_pow, show (n : ℝ) / 2 * (4 / (n : ℝ)) = 2 by field_simp; ring]
  exact le_self_pow₀ (by norm_num) hzero

theorem precise_spread {q : Prob V} (h : Precise q k) {s : ℕ}
    (hs : s ≤ k) (hn : 0 < Fintype.card V) (hm : 2 * s ≤ Fintype.card V) :
    PairSpread (pair q) Prod.fst Prod.snd s (4 / (Fintype.card V : ℝ)) := by
  classical
  apply pair_spread (by positivity)
  intro I _ hi x y hx
  by_cases hy : Function.Injective y
  · let e := (Fintype.equivFin I).symm
    let X := e.toEmbedding.trans (⟨x, hx⟩ : I ↪ V)
    let Y := e.toEmbedding.trans (⟨y, hy⟩ : I ↪ V)
    refine le_trans ?_ (arrow_bound h (hi.trans hs) hn (by omega) X Y)
    unfold Prob.imageMass Dist.mass
    refine sum_le_sum fun g _ => ?_
    split
    next he =>
      have hh : onTuple _ g X = Y := Function.Embedding.ext fun i => he (e i)
      simp only [hh,↓reduceIte, single, le_refl]
    next => split <;> first | exact q.nonneg _ | exact le_rfl
  rw [Dist.zero _ ?_]
  · positivity
  intro g he
  exact hy fun i j e => hx (g.injective (by rw [show g (x i) = _ from he i,
    show g (x j) = _ from he j, e]))

end
end PolyDiam.Short

end

-- PolyListScale
section

/-! # Choosing the segment and path lengths -/
namespace PolyDiam.Short
open Equiv Real Finset WordBall
noncomputable section

/-- The scale data used by `Short`, carrying `degree`, `bin`, `path`, `bands`, `cap`. -/
structure Scale (n t m s : ℕ) : Prop where
  degree : 1000 ≤ n
  bin : 0 < m
  path : 10 ≤ s
  bands : 0 < t
  cap : K * t ≤ n
  large : n ≤ 2 * t ^ 2
  small : 10000 * (m * t) ≤ n
  cover : n ≤ 20000 * (m * t)
  spare : 4 * s ≤ t
  room : 2 * (4 * s) ≤ n
  enough : 4 * log n ≤ s
  power : (10 : ℝ) ^ 100 * (s : ℝ) ^ 8 ≤ n

variable {V : Type} [Fintype V] [DecidableEq V] {h : Perm V} {t m s : ℕ}

theorem power_room {n s : ℕ} (hn : 0 < n) (hl : 10 ^ 1000 ≤ log n)
    (hu : (s : ℝ) ≤ 5 * log n) : (10 : ℝ) ^ 100 * (s : ℝ) ^ 8 ≤ n := by
  have hh : 10 ^ 200 ≤ log n := le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) hl
  have ht : 0 ≤ log n := le_trans (by norm_num) hh
  have hpow := pow_div_factorial_le_exp (log n) ht 9
  rw [exp_log (Nat.cast_pos.mpr hn)] at hpow
  calc
    _ ≤ (10 : ℝ) ^ 100 * (5 * log n) ^ 8 := by gcongr
    _ ≤ log n ^ 9 / (Nat.factorial 9 : ℝ) := by
      rw [mul_pow, pow_succ (log n) 8, mul_div_assoc,← mul_assoc, mul_comm _ ((log n) ^ 8)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      norm_num [Nat.factorial]
      linarith only [hh]
    _ ≤ _ := hpow

theorem choose_scale (ht : Threshold h t) (hn : 1000 ≤ Fintype.card V)
    (hl : 10 ^ 1000 ≤ log (Fintype.card V)) :
    ∃ m s : ℕ, Scale (Fintype.card V) t m s ∧ 4 * s ≤ Hexagon.Induct.mark (Fintype.card V) := by
  let n := Fintype.card V
  let m := n / (10000 * t)
  let s := ⌈4 * log n⌉₊
  have hp : 0 < n := by omega
  have ht' := ht.pos
  have hl' : 100000000 ≤ log n :=
    (by norm_num : (100000000 : ℝ) ≤ 10 ^ 100).trans ((pow_le_pow_right₀ (by norm_num)
      (by decide : 100 ≤ (1000 : ℕ))).trans hl)
  have hle : 10000 * t ≤ n :=
    (Nat.mul_le_mul_right _ (by norm_num [K] : 10000 ≤ K)).trans ht.cap
  have hpos : 0 < m := Nat.div_pos hle (by positivity)
  have hb : 10000 * (m * t) ≤ n := by
    rw [show 10000 * (m * t) = m * (10000 * t) by ring]
    exact Nat.div_mul_le_self _ _
  have hc : n ≤ 20000 * (m * t) := by
    have hu : n < (m + 1) * (10000 * t) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10000 * t)).mp (Nat.lt_succ_self _)
    rw [show 20000 * (m * t) = (2 * m) * (10000 * t) by ring]
    exact hu.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hs : 4 * log n ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : (s : ℝ) ≤ 5 * log n := (Nat.ceil_lt_add_one (by linarith only [hl'] :
    (0 : ℝ) ≤ 4 * log n)).le.trans (by linarith only [hl'])
  have h₁ : 10 ≤ s := by exact_mod_cast (by linarith only [hs, hl'] : (10 : ℝ) ≤ s)
  have h₂ := power_room hp hl hs'
  have h₃ : (10 : ℕ) ^ 100 * s ^ 8 ≤ n := by exact_mod_cast h₂
  have h₄ : 16 * s ^ 2 ≤ t ^ 2 := by
    have he : 32 * s ^ 2 ≤ 10 ^ 100 * s ^ 8 :=
      Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by decide))
    have hf : n ≤ 2 * t ^ 2 := ht.large
    omega
  have h₅ : 4 * s ≤ t := by nlinarith
  have h₆ : 2 * (4 * s) ≤ n :=
    (Nat.mul_le_mul (by norm_num [K] : 2 ≤ K) h₅).trans ht.cap
  refine ⟨m, s, ⟨hn, hpos, h₁, ht', ht.cap, ht.large, hb, hc, h₅, h₆, hs, h₂⟩,?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  have hx : 20 * log n ≤ (log n) ^ 2 := by nlinarith only [hl']
  exact (show 4 * (s : ℝ) ≤ (log n) ^ 2 by linarith only [hs', hx]).trans
    (pow_le_pow_right₀ (by linarith only [hl'] : 1 ≤ log n) (by decide))

theorem excluded_size (ht : Threshold h t) (H : Scale (Fintype.card V) t m s) :
    10000 * (retained h t m)ᶜ.card ≤ 11 * Fintype.card V := by
  let D := (Icc 1 m).filter fun r => (cyc h r).card ≤ t
  let U := univ.filter fun x => period h x ∈ D
  have hd : D.card ≤ m := by simpa using
    (card_filter_le (Icc 1 m) (fun r => (cyc h r).card ≤ t))
  have hu : U.card ≤ m * t := by
    have he : ∑ r ∈ D, (cyc h r).card = U.card := by exact_mod_cast sum_bands h D
    rw [← he]
    refine (sum_le_card_nsmul D _ t fun r hr => (mem_filter.mp hr).2).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hd
  have hsub : (retained h t m)ᶜ ⊆ heavy h t ∪ U := by
    intro x hx
    by_cases he : t < (cyc h (period h x)).card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    have hm : period h x < m := lt_of_not_ge fun hle =>
      mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _, hle, le_of_not_gt he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨period_pos _ _, hm.le⟩, le_of_not_gt he⟩⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have := ht.exceptional
  have := H.small
  omega

theorem Bins.size (B : Bins h t m) (H : Scale (Fintype.card V) t m s) :
    B.centres.card ≤ 20000 * t := by
  apply Nat.le_of_mul_le_mul_right _ H.bin
  exact B.centre_count.trans (H.cover.trans_eq (by ring))

end
end PolyDiam.Short

end

-- PolyListOccupancy
section

/-! # First and second moments of marked labels in a box -/
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    {h : Perm V} {t m s : ℕ} {p : Dist Ω} {G : Ω → Perm V} {a : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem Spread.one (hg : Spread p G (4 * s) a) (hs : 1 ≤ s) (x y : V) :
    p.mass (fun u => G u x = y) ≤ a := by
  have hx : Function.Injective (fun _ : Unit => x) := fun _ _ _ => Subsingleton.elim ..
  simpa using hg (by simp; omega : Fintype.card Unit ≤ 4 * s) _ (fun _ => y) hx

omit [Fintype V] [DecidableEq V] in
theorem Spread.two (hg : Spread p G (4 * s) a) (hs : 1 ≤ s)
    {x y : V} (h : x ≠ y) (u v : V) :
    p.mass (fun g => G g x = u ∧ G g y = v) ≤ a ^ 2 := by
  let X := fun i : Bool => if i then y else x
  let Y := fun i : Bool => if i then v else u
  have hx : Function.Injective X := by intro i j; cases i <;> cases j <;> simp [X, h, h.symm]
  simpa [X, Y, Bool.forall_bool] using hg (by simp; omega : Fintype.card Bool ≤ 4 * s) X Y hx

/-- The filtered set `F.filter fun z => g z ∉ retained h t m` used by `Short`. -/
def missed (h : Perm V) (t m : ℕ) (F : Finset V) (g : Perm V) :=
  F.filter fun z => g z ∉ retained h t m

namespace Bins
variable (B : Bins h t m)

/-- The alike given by `x ∈ retained h t m ∧ y ∈ retained h t m ∧ B.pick x = B.pick y`. -/
def alike (x y : V) : Prop :=
  x ∈ retained h t m ∧ y ∈ retained h t m ∧ B.pick x = B.pick y

instance (x y : V) : Decidable (B.alike x y) := by unfold alike; infer_instance

/-- The filtered set `(F ×ˢ F).filter fun z => B.alike (g z.1) (g z.2)` used by `Bins`. -/
def ties (F : Finset V) (g : Perm V) :=
  (F ×ˢ F).filter fun z => B.alike (g z.1) (g z.2)

/-- The stable given by `10 * (K * (missed h t m F g).card + (B.ties F g).card) ≤ K * F.card`. -/
def stable (F : Finset V) (g : Perm V) : Prop :=
  10 * (K * (missed h t m F g).card + (B.ties F g).card) ≤ K * F.card

theorem miss_avg (hg : Spread p G (4 * s) a) (hs : 1 ≤ s) (F : Finset V) :
    p.avg (fun u => ((missed h t m F (G u)).card : ℝ)) ≤
    F.card * (((retained h t m)ᶜ.card : ℝ) * a) := by
  unfold missed
  rw [p.count F (fun u z => G u z ∉ retained h t m),← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro z _
  exact p.cover_bound (retained h t m)ᶜ (fun x u => G u z = x)
    (fun u hu => ⟨_, mem_compl.mpr hu, rfl⟩) (fun x _ => hg.one hs z x)

theorem alike_mass (hg : Spread p G (4 * s) a) (hs : 1 ≤ s)
    {x y : V} (hxy : x ≠ y) :
    p.mass (fun u => B.alike (G u x) (G u y)) ≤ (Fintype.card V : ℝ) * (2 * m * a ^ 2) := by
  rw [← card_univ]
  refine p.cover_bound univ
    (fun z u => G u x = z ∧ G u y ∈ B.box (B.pick z)) ?_ ?_
  · intro u hu
    exact ⟨_, mem_univ _, rfl, mem_filter.mpr ⟨hu.2.1, hu.2.2.symm⟩⟩
  intro z _
  have hb : ((B.box (B.pick z)).card : ℝ) ≤ 2 * m := by exact_mod_cast B.box_card _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  exact p.cover_bound _ (fun w u => G u x = z ∧ G u y = w)
    (fun u hu => ⟨_, hu.2, hu.1, rfl⟩) (fun w _ => hg.two hs hxy z w)

theorem ties_avg (hg : Spread p G (4 * s) a) (hs : 1 ≤ s) (F : Finset V) :
    p.avg (fun u => ((B.ties F (G u)).card : ℝ)) ≤
    F.card * (1 + F.card * (Fintype.card V * (2 * m * a ^ 2))) := by
  unfold ties
  rw [p.count (F ×ˢ F) (fun u z => B.alike (G u z.1) (G u z.2)), sum_product,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro x hx
  let c := (Fintype.card V : ℝ) * (2 * m * a ^ 2)
  calc
    _ ≤ ∑ y ∈ F, ((if y = x then (1 : ℝ) else 0) + c) := by
      refine sum_le_sum ?_
      intro y _
      by_cases e : y = x
      · simp only [e,↓reduceIte]
        exact (p.upper _).trans (le_add_of_nonneg_right (by unfold c; positivity))
      simp only [e,↓reduceIte, zero_add]
      exact B.alike_mass hg hs (Ne.symm e)
    _ = _ := by rw [sum_add_distrib, sum_ite_eq' _ _ _]; simp [hx, c]

end Bins

theorem occupancy_num {n t m s f d : ℕ} (H : Scale n t m s)
    (hf : f = K * t) (hd : 10000 * d ≤ 11 * n) :
    (K : ℝ) * (f * ((d : ℝ) * (4 / n))) +
      f * (1 + f * (n * (2 * m * (4 / (n : ℝ)) ^ 2))) ≤ K * (f : ℝ) / 100 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) H.degree)
  have hd' : (d : ℝ) * (4 / n) ≤ 44 / 10000 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hn (by norm_num)]
    have hh : (10000 : ℝ) * d ≤ 11 * n := by exact_mod_cast hd
    linarith only [hh]
  have hm' : (f : ℝ) * (n * (2 * m * (4 / (n : ℝ)) ^ 2)) ≤ K * (32 / 10000) := by
    have hh : (10000 : ℝ) * (m * t) ≤ n := by exact_mod_cast H.small
    calc
      _ = K * (32 * (m * t) / n : ℝ) := by rw [hf, Nat.cast_mul]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hn (by norm_num)).mpr (by linarith only [hh])) (Nat.cast_nonneg _)
  have hh : (1 : ℝ) + (f : ℝ) * (n * (2 * m * (4 / (n : ℝ)) ^ 2)) ≤ K * (40 / 10000) := by
    unfold K at *
    norm_num at hm' ⊢
    linarith only [hm']
  linarith only [mul_le_mul_of_nonneg_left hd' (show 0 ≤ (K : ℝ) * f by positivity),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) f), show 0 ≤ (K : ℝ) * f by positivity]

theorem Bins.unstable (B : Bins h t m) (ht : Threshold h t) (H : Scale (Fintype.card V) t m s)
    (hg : Spread p G (4 * s) (4 / (Fintype.card V : ℝ))) {F : Finset V} (hf : F.card = K * t) :
    p.mass (fun u => ¬ B.stable F (G u)) ≤ 1 / 10 := by
  have hs : 1 ≤ s := le_trans (by decide) H.path
  let L := fun u => (K : ℝ) * (missed h t m F (G u)).card + (B.ties F (G u)).card
  have hL : p.avg L ≤ K * (F.card : ℝ) / 100 := by
    unfold L
    rw [p.add, p.scale]
    exact (add_le_add (mul_le_mul_of_nonneg_left (Bins.miss_avg hg hs F)
      (Nat.cast_nonneg _)) (B.ties_avg hg hs F)).trans
      (occupancy_num H hf (excluded_size ht H))
  have h₀ : 0 < F.card := hf.symm ▸ Nat.mul_pos K_pos H.bands
  have h₁ : 0 < K := K_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K * (F.card : ℝ) / 10)
  refine (p.markov (f := L) (fun _ => by unfold L; positivity) ?_).trans ?_
  · intro u hu
    apply (div_le_iff₀ (by norm_num)).mpr
    rw [mul_comm _ (10 : ℝ)]
    unfold L
    exact_mod_cast (lt_of_not_ge hu).le
  · linarith only [hL]

end
end PolyDiam.Short

end

-- PolyListRemove
section

/-! # Removing agreements simultaneously for all competing endpoints
Each disagreement set is controlled by a single quadratic occupancy bound. -/
namespace PolyDiam.Short
open Finset Real Equiv WordBall
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {t m s : ℕ} {F : Finset V}

/-- The usable functions of type `x ∈ retained h t m ∧ (a ≠ b → a x ≠ b x)`. -/
def usable (h : Perm V) (t m : ℕ) (a b : Perm V) (x : V) : Prop :=
  x ∈ retained h t m ∧ (a ≠ b → a x ≠ b x)

instance (a b : Perm V) (x : V) : Decidable (usable h t m a b x) := by
  unfold usable
  infer_instance

namespace Bins
variable (B : Bins h t m)

theorem tied {Z : Finset V} {a b g : Perm V} (ha : a * h = h * a) (hb : b * h = h * b)
    (hz : ∀ z ∈ Z, g z ∈ retained h t m ∧ a (g z) = b (g z)) (hu : Z ⊆ F) :
    K * Z.card ≤ (B.centres.filter fun x => a x = b x).card * K ^ 2 + (B.ties F g).card := by
  let D := B.centres.filter fun x => a x = b x
  let c := fun z => B.pick (g z)
  let W (x) := Z.filter fun z => c z = x
  have hc : ∑ x ∈ D, (W x).card = Z.card := by
    unfold W
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro z ht
    obtain ⟨h₁, h₂⟩ := hz z ht
    exact mem_filter.mpr ⟨(B.assigned _ h₁).1, (B.centre_agree ha hb h₁).mpr h₂⟩
  have hs : ∑ x ∈ D, (W x).card ^ 2 ≤ (B.ties F g).card := by
    have he (x : V) : (W x).card ^ 2 ≤ ((B.ties F g).filter fun p => c p.1 = x).card := by
      rw [sq,← card_product]
      apply card_le_card
      rintro ⟨z, w⟩ hw
      obtain ⟨h₁, h₂⟩ := mem_product.mp hw
      obtain ⟨h₁, e₁⟩ := mem_filter.mp h₁
      obtain ⟨h₂, e₂⟩ := mem_filter.mp h₂
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu h₁, hu h₂⟩,
        (hz _ h₁).1, (hz _ h₂).1, e₁.trans e₂.symm⟩, e₁⟩
    refine (sum_le_sum fun x _ => he x).trans ?_
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [← hc, mul_sum]
  calc
    _ ≤ ∑ x ∈ D, (K ^ 2 + (W x).card ^ 2) := by
      refine sum_le_sum ?_
      intro x _
      rcases le_total K (W x).card with he|he <;> nlinarith
    _ ≤ _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]; exact Nat.add_le_add_left hs _

theorem usable_size (H : Scale (Fintype.card V) t m s) (hf : F.card = K * t)
    {g a b : Perm V} (hg : B.stable F g)
    (ha : a * h = h * a) (hb : b * h = h * b)
    (he : a ≠ b → 200000 * (agree a b).card ≤ Fintype.card V) :
    5 * (F.filter fun z => ¬ usable h t m a b (g z)).card ≤ F.card := by
  let Z := F.filter fun z => g z ∈ retained h t m ∧ a ≠ b ∧ a (g z) = b (g z)
  have hm : (F.filter fun z => ¬ usable h t m a b (g z)) ⊆ missed h t m F g ∪ Z := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    by_cases h₁ : g z ∈ retained h t m
    swap
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h₁⟩)
    apply mem_union_right
    unfold usable at hn
    exact mem_filter.mpr ⟨hz, h₁, by tauto⟩
  have hz : 10 * (K * Z.card) ≤ K * F.card + 10 * (B.ties F g).card := by
    by_cases e : a = b
    · simp [Z, e]
    have hd := (B.agree_count ha hb)
    let D := B.centres.filter fun x => a x = b x
    have hc : 10 * D.card ≤ t := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 20000 * m from Nat.mul_pos (by decide) H.bin)
      calc
        _ = 200000 * (D.card * m) := by ring
        _ ≤ 200000 * (agree a b).card := Nat.mul_le_mul_left _ hd
        _ ≤ _ := (he e).trans (H.cover.trans_eq (by ring))
    have hu := B.tied (Z := Z) (F := F) (g := g) ha hb
      (fun _ hx => ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2.2⟩) (filter_subset _ _)
    refine (Nat.mul_le_mul_left 10 hu).trans ?_
    rw [Nat.mul_add]
    apply Nat.add_le_add_right
    rw [hf,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)
  have hh := Nat.mul_le_mul_left K ((card_le_card hm).trans (card_union_le _ _))
  rw [Nat.mul_add] at hh
  apply Nat.le_of_mul_le_mul_left _ K_pos
  rw [mul_left_comm K 5]
  unfold stable at hg
  omega

end Bins

theorem separated {S : Finset (Perm V)} {U W k b : ℕ} {ρ : ℝ}
    (H : Sparse S U W k b ρ) {a c : Perm V}
    (ha : a ∈ ball S (8 * W)) (hc : c ∈ ball S (8 * W)) (hne : a ≠ c) :
    200000 * (agree a c).card ≤ Fintype.card V := by
  have hn : 0 < Fintype.card V := (by decide : 0 < 9).trans_le H.frame.nine_le
  have hm : c⁻¹ * a ∈ ball S (30 * W) :=
    ball_mono (by omega : 2 * (8 * W) ≤ 30 * W) (quotient_mem H.frame.symm ha hc)
  have hne' : c⁻¹ * a ≠ 1 := fun e => hne (inv_mul_eq_one.mp e).symm
  have hlt : (PolyDiam.fixed (c⁻¹ * a) : ℝ) < (Fintype.card V : ℝ) ^ (1-tau) :=
    lt_of_not_ge fun he => H.few ⟨_, hm, hne', he⟩
  have ht := many_tiny hn (log_floor H.frame.logs H.frame.pos)
  have he : (agree a c).card ≤ PolyDiam.fixed (c⁻¹ * a) := by
    refine card_le_card ?_
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, c.symm_apply_eq.mpr (mem_filter.mp hx).2⟩
  have hu : 1000 * K * (agree a c).card ≤ Fintype.card V := by
    have hu' := (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr he).trans hlt.le)
      (by positivity : (0 : ℝ) ≤ 1000 * K)).trans ht.le
    exact_mod_cast hu'
  exact (Nat.mul_le_mul_right _ (by norm_num [K] : 200000 ≤ 1000 * K)).trans hu

end
end PolyDiam.Short

end

-- PolyListThin
section

/-! # Thinning the marked points to separate all arrows -/
namespace PolyDiam.Short
open Finset Equiv WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The apart functions of type `a ≠ b → ∀ z ∈ D, ∀ w ∈ D, a (g z) ≠ b (g w)`. -/
def Apart (g a b : Perm V) (D : Finset V) :=
  a ≠ b → ∀ z ∈ D, ∀ w ∈ D, a (g z) ≠ b (g w)

/--
The shadows given by `D.image (fun z => (b * g)⁻¹ ((a * g) z)) ∪ D.image (fun z => (a * g)⁻¹
((b * g) z))`.
-/
def shadows (g a b : Perm V) (D : Finset V) :=
  D.image (fun z => (b * g)⁻¹ ((a * g) z)) ∪ D.image (fun z => (a * g)⁻¹ ((b * g) z))

omit [Fintype V] in
theorem shadow_count (g a b : Perm V) (D : Finset V) : (shadows g a b D).card ≤ 2 * D.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype V] in
theorem apart_insert {g a b : Perm V} {D : Finset V} {z : V} (h : Apart g a b D)
    (hl : a ≠ b → a (g z) ≠ b (g z)) (he : z ∉ shadows g a b D) :
    Apart g a b (insert z D) := by
  intro hne u hu w hw e
  rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hw with rfl|hw'
  · exact hl hne e
  · exact he (mem_union_right _ (mem_image.mpr ⟨w, hw', (a * g).symm_apply_eq.mpr e.symm⟩))
  · exact he (mem_union_left _ (mem_image.mpr ⟨u, hu', (b * g).symm_apply_eq.mpr e⟩))
  · exact h hne u hu' w hw' e

omit [Fintype V] [DecidableEq V] in
theorem extract_apart (F : Finset V) (g u a b c d : Perm V)
    (hx : ∀ z ∈ F, a ≠ b → a (g z) ≠ b (g z))
    (hy : ∀ z ∈ F, c ≠ d → c (u z) ≠ d (u z)) :
    ∃ D ⊆ F, F.card ≤ 5 * D.card ∧ Apart g a b D ∧ Apart u c d D := by
  classical
  let A := F.powerset.filter fun D => Apart g a b D ∧ Apart u c d D
  have he : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Apart]⟩⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image A Finset.card he
  obtain ⟨hs, h₁, h₂⟩ := mem_filter.mp hD
  have hsub := mem_powerset.mp hs
  refine ⟨D, hsub,?_, h₁, h₂⟩
  have hc : F ⊆ D ∪ (shadows g a b D ∪ shadows u c d D) := by
    intro z hz
    by_contra hne
    have hh : z ∉ D := fun h => hne (mem_union_left _ h)
    have hi : insert z D ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz hsub),
      apart_insert h₁ (hx z hz) (fun h => hne (mem_union_right _ (mem_union_left _ h))),
      apart_insert h₂ (hy z hz) (fun h => hne (mem_union_right _ (mem_union_right _ h)))⟩
    have hn := hmax _ hi
    rw [card_insert_of_notMem hh] at hn
    omega
  have H := (card_le_card hc).trans (card_union_le _ _)
  have hle := (card_union_le _ _).trans (Nat.add_le_add (shadow_count g a b D)
      (shadow_count u c d D))
  omega

/-- The eligible data used by `Short`, carrying `sub`, `size`, `left`, `right`, `first`. -/
structure Eligible (h : Perm V) (t m : ℕ) (F : Finset V)
    (X Y a b c d : Perm V) (D : Finset V) : Prop where
  sub : D ⊆ F
  size : F.card ≤ 10 * D.card
  left : ∀ z ∈ D, X z ∈ retained h t m
  right : ∀ z ∈ D, Y z ∈ retained h t m
  first : Apart X a b D
  second : Apart Y c d D

variable {h : Perm V} {t m s : ℕ} {F : Finset V}

theorem Bins.thin (B : Bins h t m) (H : Scale (Fintype.card V) t m s)
    (hf : F.card = K * t) {X Y a b c d : Perm V}
    (hX : B.stable F X) (hY : B.stable F Y)
    (ha : a * h = h * a) (hb : b * h = h * b) (hc : c * h = h * c) (hd : d * h = h * d)
    (he : a ≠ b → 200000 * (agree a b).card ≤ Fintype.card V)
    (he' : c ≠ d → 200000 * (agree c d).card ≤ Fintype.card V) :
    ∃ D, Eligible h t m F X Y a b c d D := by
  let L := fun z => usable h t m a b (X z)
  let R := fun z => usable h t m c d (Y z)
  let Z := F.filter fun z => L z ∧ R z
  have hZ : F.card ≤ 2 * Z.card := by
    have hx := B.usable_size H hf hX ha hb he
    have hy := B.usable_size H hf hY hc hd he'
    have hs : F.filter (fun z => ¬ (L z ∧ R z)) ⊆
        F.filter (fun z => ¬L z) ∪ F.filter (fun z => ¬R z) := by
      intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      by_cases h : L z
      · exact mem_union_right _ (mem_filter.mpr ⟨hz, fun h' => he ⟨h, h'⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)
    have hcard := (card_le_card hs).trans (card_union_le _ _)
    have hsum : Z.card + (F.filter fun z => ¬ (L z ∧ R z)).card = F.card :=
      card_filter_add_card_filter_not (s := F) (fun z => L z ∧ R z)
    change 5 * (F.filter fun z => ¬ L z).card ≤ F.card at hx
    change 5 * (F.filter fun z => ¬ R z).card ≤ F.card at hy
    omega
  obtain ⟨D, hD, hsize, h₁, h₂⟩ := extract_apart Z X Y a b c d
    (fun _ hz => (mem_filter.mp hz).2.1.2) (fun _ hz => (mem_filter.mp hz).2.2.2)
  exact ⟨D, hD.trans (filter_subset _ _), by omega, fun _ hz => (mem_filter.mp (hD hz)).2.1.1,
    fun _ hz => (mem_filter.mp (hD hz)).2.2.1, h₁, h₂⟩

end
end PolyDiam.Short

end

end BabaiDiameter

namespace BabaiDiameter

-- PolyListRectangle
section

/-! # Counting small rectangles containing many marked edges -/
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    {p : Dist Ω} {G H : Ω → Perm V} {a : ℝ} {s : ℕ}

/-- Enumerate a small set using an injection into a fixed index type. -/
theorem cover_by_list {X : Type} [DecidableEq X] {B D : Finset X}
    (hd : D ⊆ B) {r : ℕ} (hr : D.card ≤ r) (hb : B.Nonempty) :
    ∃ f : Fin r → ↥B, D ⊆ univ.image (fun i => (f i).val) := by
  classical
  have : Nonempty ↥B := hb.coe_sort
  obtain ⟨e⟩ : Nonempty (↥D ↪ Fin r) := Function.Embedding.nonempty_of_card_le (by simpa)
  let g (d : ↥D) : ↥B := ⟨d.val, hd d.property⟩
  let f := Function.extend e g (fun _ => Classical.arbitrary ↥B)
  refine ⟨f,?_⟩
  intro x hx
  let z : ↥D := ⟨x, hx⟩
  refine mem_image.mpr ⟨e z, mem_univ _,?_⟩
  unfold f
  rw [e.injective.extend_apply]

theorem numbered {X : Type} {D : Finset X} {r : ℕ} (hr : r ≤ D.card) :
    ∃ e : Fin r → X, Function.Injective e ∧ ∀ i, e i ∈ D := by
  obtain ⟨e⟩ : Nonempty (Fin r ↪ ↥D) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

omit [Fintype V] [DecidableEq V] in
theorem PairSpread.all_in (hg : PairSpread p G H s a) (_ha : 0 ≤ a)
    {x : Fin s → V} (hx : Function.Injective x) (L R : Finset V) :
    p.mass (fun g => ∀ i, G g (x i) ∈ L ∧ H g (x i) ∈ R) ≤
      (L.card : ℝ) ^ s * (R.card : ℝ) ^ s * (a ^ s * a ^ s) := by
  classical
  let C := (Fin s → ↥L) × (Fin s → ↥R)
  let A := fun (z : C) g => (∀ i, G g (x i) = (z.1 i).val) ∧ (∀ i, H g (x i) = (z.2 i).val)
  have h (z : C) (_ : z ∈ univ) : p.mass (A z) ≤ a ^ s * a ^ s := by
    simpa only [Fintype.card_fin] using hg.both
      (by simp : Fintype.card (Fin s) ≤ s) (by simp : Fintype.card (Fin s) ≤ s)
      x (fun i => (z.1 i).val) x (fun i => (z.2 i).val) hx hx
  have he : (L.card : ℝ) ^ s * (R.card : ℝ) ^ s = (univ : Finset C).card := by
    simp [C]
  rw [he]
  refine p.cover_bound univ A ?_ h
  intro g he
  exact ⟨(fun i => ⟨_, (he i).1⟩, fun i => ⟨_, (he i).2⟩), mem_univ _, fun _ => rfl, fun _ => rfl⟩

omit [Fintype V] in
theorem PairSpread.rect (hg : PairSpread p G H s a) (ha : 0 ≤ a)
    (F L R : Finset V) :
    p.mass (fun g => s ≤ (F.filter fun z => G g z ∈ L ∧ H g z ∈ R).card) ≤
      (F.card : ℝ) ^ s * ((L.card : ℝ) ^ s * (R.card : ℝ) ^ s * (a ^ s * a ^ s)) := by
  classical
  let f := fun (z : Fin s → ↥F) g =>
    Function.Injective z ∧ ∀ i, G g (z i).val ∈ L ∧ H g (z i).val ∈ R
  have he : (F.card : ℝ) ^ s = (univ : Finset (Fin s → ↥F)).card := by
    simp
  rw [he]
  refine p.cover_bound univ f ?_ ?_
  · intro g hh
    obtain ⟨e, hi, hm⟩ := numbered hh
    exact ⟨fun i => ⟨_, (mem_filter.mp (hm i)).1⟩, mem_univ _,
      fun i j h => hi (congrArg Subtype.val h), fun i => (mem_filter.mp (hm i)).2⟩
  intro z _
  by_cases hz : Function.Injective z
  · exact (p.bound (fun u (hu : f z u) => hu.2)).trans (hg.all_in ha
      (x := fun i => (z i).val) (Subtype.val_injective.comp hz) L R)
  rw [p.zero (fun _ hu => hz hu.1)]
  positivity

namespace Bins
variable {h : Perm V} {t m : ℕ} (B : Bins h t m)

/-- The vertices given by `B.centres.disjSum B.centres`. -/
def vertices := B.centres.disjSum B.centres

/-- The filtered set `(retained h t m).filter fun z => ι (B.pick z) ∈ D` used by `Bins`. -/
def region (ι : V → V ⊕ V) (D : Finset (V ⊕ V)) :=
  (retained h t m).filter fun z => ι (B.pick z) ∈ D

/-- The uniform condition on sparse used in the bins argument. -/
def sparse (s : ℕ) (F : Finset V) (X Y : Perm V) : Prop :=
  ∀ D ⊆ B.vertices, D.card ≤ 2 * s →
    (F.filter fun z => X z ∈ B.region Sum.inl D ∧ Y z ∈ B.region Sum.inr D).card < 4 * s

theorem region_bound {ι : V → V ⊕ V} (hi : Function.Injective ι) (D : Finset (V ⊕ V)) :
    (B.region ι D).card ≤ D.card * (2 * m) := by
  let U := B.centres.filter fun x => ι x ∈ D
  have hu : U.card ≤ D.card := card_le_card_of_injOn ι (fun _ h => (mem_filter.mp h).2) hi.injOn
  have hsub : B.region ι D ⊆ U.biUnion B.box := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨(B.assigned x hx).1, he⟩, B.in_box hx⟩
  have hh := sum_le_card_nsmul U (fun i => (B.box i).card) (2 * m) (fun i _ => B.box_card i)
  rw [smul_eq_mul] at hh
  exact ((card_le_card hsub).trans card_biUnion_le).trans (hh.trans (Nat.mul_le_mul_right _ hu))

theorem vertices_bound (H : Scale (Fintype.card V) t m s) :
    B.vertices.card ≤ 40000 * t := by
  rw [vertices, card_disjSum]
  have := B.size H
  omega

theorem density_bound (hp : PairSpread p G H (4 * s) a) (ha : 0 ≤ a)
    (hs : 0 < s) (F : Finset V) :
    p.mass (fun u => ¬ B.sparse s F (G u) (H u)) ≤
      (B.vertices.card : ℝ) ^ (2 * s) *
      ((F.card : ℝ) ^ (4 * s) * (((4 * s * m : ℝ) ^ (4 * s)) ^ 2 * (a ^ (4 * s) * a ^
          (4 * s)))) := by
  classical
  let L := Fin (2 * s) → ↥B.vertices
  let D (l : L) := univ.image fun i => (l i).val
  let f := fun (l : L) g => 4 * s ≤ (F.filter fun z =>
    G g z ∈ B.region Sum.inl (D l) ∧ H g z ∈ B.region Sum.inr (D l)).card
  have he : (B.vertices.card : ℝ) ^ (2 * s) = (univ : Finset L).card := by
    simp [L]
  rw [he]
  refine p.cover_bound univ f ?_ ?_
  · intro g hn
    unfold sparse at hn
    push Not at hn
    obtain ⟨Z, hZ, hs', hh⟩ := hn
    obtain ⟨z, hz⟩ := card_pos.mp ((Nat.mul_pos (by decide) hs).trans_le hh)
    have hmem := (mem_filter.mp (mem_filter.mp hz).2.1).2
    obtain ⟨l, hl⟩ := cover_by_list hZ hs' ⟨_, hZ hmem⟩
    refine ⟨l, mem_univ _, hh.trans (card_le_card ?_)⟩
    intro y hy
    obtain ⟨hy, hx, hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, mem_filter.mpr ⟨(mem_filter.mp hx).1, hl (mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨(mem_filter.mp hy').1, hl (mem_filter.mp hy').2⟩⟩
  intro l _
  have hd : (D l).card ≤ 2 * s := card_image_le.trans_eq (by simp)
  have hu {ι} (hi : Function.Injective ι) : ((B.region ι (D l)).card : ℝ) ≤ 4 * s * m := by
    have hle := (B.region_bound hi (D l)).trans (Nat.mul_le_mul_right _ hd)
    exact_mod_cast (hle.trans_eq (by ring : 2 * s * (2 * m) = 4 * s * m))
  refine (hp.rect ha F (B.region Sum.inl (D l)) (B.region Sum.inr (D l))).trans ?_
  rw [sq]
  have hl := hu Sum.inl_injective
  have hr := hu Sum.inr_injective
  gcongr

end Bins
end
end PolyDiam.Short

end

-- PolyListCollisionBounds
section

/-! # Counting factors for sparse rectangles, stars and paths -/
namespace PolyDiam.Short
open Real Finset Equiv
noncomputable section
variable {n t m s : ℕ}

theorem Scale.sparse_num (H : Scale n t m s) {c f : ℕ}
    (hc : c ≤ 40000 * t) (hf : f = K * t) :
    (c : ℝ) ^ (2 * s) * ((f : ℝ) ^ (4 * s) * (((4 * s * m : ℝ) ^ (4 * s)) ^ 2 *
      ((4 / (n : ℝ)) ^ (4 * s) * (4 / (n : ℝ)) ^ (4 * s)))) ≤ 1 / 10 := by
  let u : ℝ := 4 * s * m * (4 / (n : ℝ))
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr H.bands
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : t * u ≤ (s : ℝ) := by
    have hh : 10000 * ((m : ℝ) * t) ≤ n := by exact_mod_cast H.small
    have hm : (16 : ℝ) * (m * t) ≤ n := by linarith only [hh, show (0 : ℝ) ≤ m * t by positivity]
    unfold u
    rw [← mul_div_assoc,← mul_div_assoc, div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) s)]
  have hc' : (c : ℝ) ≤ 40000 * t := by exact_mod_cast hc
  have hl : (n : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by exact_mod_cast H.large
  have h₂ : (c : ℝ) ^ 2 * (f : ℝ) ^ 4 * u ^ 8 ≤ 1 / 10 := by
    apply le_of_mul_le_mul_left _ (pow_pos ht 2)
    rw [hf, Nat.cast_mul]
    calc
      _ ≤ (t : ℝ) ^ 2 * ((40000 * t : ℝ) ^ 2 * (K * t : ℝ) ^ 4 * u ^ 8) := by gcongr
      _ = 40000 ^ 2 * (K : ℝ) ^ 4 * (t * u) ^ 8 := by ring
      _ ≤ 40000 ^ 2 * (K : ℝ) ^ 4 * (s : ℝ) ^ 8 := by gcongr
      _ ≤ _ := by
        have he := H.power
        unfold K
        norm_num
        linarith only [he, hl, show (0 : ℝ) ≤ (s : ℝ) ^ 8 by positivity]
  have hs : 1 ≤ s := (by decide : 1 ≤ 10).trans H.path
  calc
    _ = ((c : ℝ) ^ 2 * (f : ℝ) ^ 4 * u ^ 8) ^ s := by
      have idn (x y : ℝ) : (c : ℝ) ^ (2 * s) * ((f : ℝ) ^ (4 * s) * ((x ^ (4 * s)) ^ 2 * (y ^
          (4 * s) * y ^ (4 * s)))) =
          ((c : ℝ) ^ 2 * (f : ℝ) ^ 4 * (x * y) ^ 8) ^ s := by
        simp only [pow_mul, mul_pow]
        ring
      exact idn _ _
    _ ≤ (1 / 10 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) h₂ s
    _ ≤ _ := by simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num) hs

theorem Scale.path_num (H : Scale n t m s) :
    (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 3 * t * m) ^ s * ((4 / (n : ℝ)) ^ (2 * s) * (4 / (n : ℝ)) ^
        (2 * s)) ≤ 1 / 10 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  have h₁ : 4 * (n : ℝ) ^ 3 * t * m * (4 / (n : ℝ)) ^ 4 ≤ 1 / 4 := by
    have hh : 10000 * ((m : ℝ) * t) ≤ n := by exact_mod_cast H.small
    field_simp
    linarith only [hh, show (0 : ℝ) ≤ m * t by positivity]
  have h₂ : (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ s ≤ 1 / 10 := by
    have hl : (2 : ℝ) ≤ log n := le_trans
      (by linarith only [log_two_gt_d9] : (2 : ℝ) ≤ 5 * log 2) (by
        rw [← show ((5 : ℕ) : ℝ) = 5 by norm_num,← log_pow]
        exact log_le_log (by norm_num) ((by norm_num : (2 : ℝ) ^ 5 ≤ 1000).trans
          (by exact_mod_cast H.degree)))
    have hh : (log (1 / 4) : ℝ) ≤ -1 := by
      rw [log_div (by norm_num) (by norm_num), log_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
      linarith only [log_two_gt_d9]
    have h₃ : (log (1 / 10) : ℝ) ≥ -4 := by
      rw [log_div (by norm_num) (by norm_num), log_one]
      have hg : log 10 ≤ log ((2 : ℝ) ^ 4) := log_le_log (by norm_num) (by norm_num)
      rw [log_pow] at hg
      norm_num at hg
      linarith only [hg, log_two_lt_d9]
    rw [← log_le_log_iff (by positivity) (by norm_num), log_mul (by positivity)
      (by positivity), log_pow, log_pow]
    push_cast
    linarith only [hl, H.enough, h₃, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s)]
  refine le_trans ?_ h₂
  rw [mul_assoc ((n : ℝ) ^ 2),← pow_add, show 2 * s + 2 * s = 4 * s by omega, pow_mul _ 4,
    ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ s) (sq_nonneg _)

theorem Scale.star_num (H : Scale n t m s) :
    (n : ℝ) ^ 2 * (2 * m * n : ℝ) ^ 10 * (4 / (n : ℝ)) ^ 20 ≤ 1 / 10 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  let u : ℝ := 32 * m / n
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : (t : ℝ) * u ≤ 1 := by
    have hh : 10000 * ((m : ℝ) * t) ≤ n := by exact_mod_cast H.small
    rw [show (t : ℝ) * u = 32 * (m * t) / n by unfold u; ring, div_le_iff₀ hn]
    linarith only [hh, show (0 : ℝ) ≤ m * t by positivity]
  have h₂ : (n : ℝ) * u ^ 2 ≤ 2 := by
    have hl : (n : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by exact_mod_cast H.large
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (by
      rw [mul_assoc,← mul_pow]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity) h₁))
  have h₃ : (1000 : ℝ) ≤ n := by exact_mod_cast H.degree
  apply le_of_mul_le_mul_left _ (pow_pos hn 3)
  calc
    _ = ((n : ℝ) * u ^ 2) ^ 5 := by unfold u; field_simp; ring
    _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h₂ _
    _ ≤ (1000 : ℝ) ^ 3 * (1 / 10) := by norm_num
    _ ≤ _ := by gcongr

end
end PolyDiam.Short

end

-- PolyListNames
section

/-! # Names for marked points
A point in a known box costs at most 2m choices. The image of a point
in a known period class costs at most t choices. -/
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem name_exists (D : Finset V) {k : ℕ} (hp : 0 < k) :
    ∃ f : V → Fin k, D.card ≤ k → Set.InjOn f D := by
  classical
  by_cases he : D.card ≤ k
  swap
  · exact ⟨fun _ => ⟨0, hp⟩, fun h => False.elim (he h)⟩
  obtain ⟨e⟩ : Nonempty (↥D ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa)
  let f (x : V) := if hx : x ∈ D then e ⟨x, hx⟩ else (⟨0, hp⟩ : Fin k)
  refine ⟨f, fun _ x hx y hy h => ?_⟩
  have hx' : x ∈ D := hx
  have hy' : y ∈ D := hy
  simp only [f, hx', hy',↓reduceDIte] at h
  exact congrArg Subtype.val (e.injective h)

/-- The label given by `Classical.choose (name_exists D hp)`. -/
def label (D : Finset V) {k : ℕ} (hp : 0 < k) : V → Fin k :=
  Classical.choose (name_exists D hp)

/-- The location given by `label (B.box (B.pick x)) (Nat.mul_pos (by decide) hm) x`. -/
def location (B : Bins h t m) (hm : 0 < m) (x : V) : Fin (2 * m) :=
  label (B.box (B.pick x)) (Nat.mul_pos (by decide) hm) x

theorem location_inj (B : Bins h t m) (hm : 0 < m) {x y : V}
    (hx : x ∈ retained h t m) (hy : y ∈ retained h t m) (e : B.pick x = B.pick y)
    (he : location B hm x = location B hm y) : x = y := by
  unfold location at he
  rw [e] at he
  exact (Classical.choose_spec (name_exists (B.box (B.pick y))
    (Nat.mul_pos (by decide : 0 < 2) hm))) (B.box_card _)
    (show x ∈ B.box (B.pick y) from e ▸ B.in_box hx) (B.in_box hy) he

/-- The class name given by `label (cyc h (period h x)) ht y`. -/
def className (h : Perm V) (ht : 0 < t) (x y : V) : Fin t :=
  label (cyc h (period h x)) ht y

theorem className_inj (ht : 0 < t) {x : V} {a b : Perm V}
    (ha : a * h = h * a) (hb : b * h = h * b)
    (hx : x ∈ retained h t m)
    (he : className h ht x (a x) = className h ht x (b x)) : a x = b x := by
  have hu := (mem_filter.mp hx).2.2
  exact (Classical.choose_spec (name_exists (cyc h (period h x)) ht)) hu
    (mem_filter.mpr ⟨mem_univ _, period_under ha _⟩)
    (mem_filter.mpr ⟨mem_univ _, period_under hb _⟩) he

/-- The arrow inputs given by `Sum.elim (fun i => a (x i)) (fun i => b (x i))`. -/
def arrowInputs (a b : Perm V) (x : Fin s → V) : Fin s ⊕ Fin s → V :=
  Sum.elim (fun i => a (x i)) (fun i => b (x i))

omit [Fintype V] [DecidableEq V] in
theorem arrowInputs_inj {a b : Perm V} {x : Fin s → V}
    (hx : Function.Injective x) (hd : ∀ i j, a (x i) ≠ b (x j)) :
    Function.Injective (arrowInputs a b x) := by
  intro i j e
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hx (a.injective e))
    | inr j => exact False.elim (hd i j e)
  | inr i =>
    cases j with
    | inl j => exact False.elim (hd j i e.symm)
    | inr j => exact congrArg Sum.inr (hx (b.injective e))

namespace Bins
variable (B : Bins h t m)

theorem star_points {D : Finset V} (X : Perm V) (hs : 10 * B.centres.card ≤ D.card)
    (hp : 0 < D.card) (hl : ∀ z ∈ D, X z ∈ retained h t m) :
    ∃ e : Fin 10 → V, Function.Injective e ∧ (∀ i, e i ∈ D) ∧
      ∀ i j, B.pick (X (e i)) = B.pick (X (e j)) := by
  let f := fun z => B.pick (X z)
  have he : ∑ _x ∈ B.centres, 10 ≤
      ∑ x ∈ B.centres, (D.filter fun z => f z = x).card := by
    rw [sum_const, smul_eq_mul, mul_comm, sum_card_fiberwise_eq_card_filter,
      filter_eq_self.mpr (fun z hz => (B.assigned _ (hl z hz)).1)]
    exact hs
  obtain ⟨z, hz⟩ := card_pos.mp hp
  obtain ⟨u, _, hu⟩ := exists_le_of_sum_le ⟨f z, (B.assigned _ (hl z hz)).1⟩ he
  obtain ⟨e, hi, hm⟩ := numbered hu
  exact ⟨e, hi, fun i => (mem_filter.mp (hm i)).1,
    fun i j => (mem_filter.mp (hm i)).2.trans (mem_filter.mp (hm j)).2.symm⟩

end Bins
end
end PolyDiam.Short

end

-- PolyListStar
section

/-! # A certificate for one differing endpoint
The ten true connector values are recorded. The other ten are forced. -/
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {G : Ω → Perm V} {a b : Perm V}

/-- The star data used by `Short`, carrying `draw`, `alt`, `x`, `commute`, `live`. -/
structure Star (B : Bins h t m) (G : Ω → Perm V) (a b : Perm V) where
  /-- The draw component of `Star`, of type `Ω`. -/
  draw : Ω
  /-- The alt component of `Star`, of type `Perm V`. -/
  alt : Perm V
  /-- The `x` component of `Star`, of type `Fin 10 → V`. -/
  x : Fin 10 → V
  commute : alt * h = h * alt
  live : ∀ i, x i ∈ retained h t m
  same : ∀ i j, B.pick (x i) = B.pick (x j)
  adj : ∀ i, G draw (alt (x i)) = b (G draw (a (x i)))
  inj : Function.Injective x
  free : ∀ i j, a (x i) ≠ alt (x j)

/-- The existence condition `∃ w : Star B G a b, w.draw = u`. -/
def starEvent (B : Bins h t m) (G : Ω → Perm V) (a b : Perm V) (u : Ω) : Prop :=
  ∃ w : Star B G a b, w.draw = u

namespace Star

/--
The name given by `((w.x 0, w.alt (w.x 0)), fun i => (location B hm (w.x i), G w.draw (a (w.x
i))))`.
-/
def name (hm : 0 < m) (w : Star B G a b) : (V × V) × (Fin 10 → Fin (2 * m) × V) :=
  ((w.x 0, w.alt (w.x 0)), fun i => (location B hm (w.x i), G w.draw (a (w.x i))))

theorem decode {hm : 0 < m} {v w : Star B G a b} (e : name hm v = name hm w) :
    ∀ i, G v.draw (a (w.x i)) = G w.draw (a (w.x i)) ∧
      G v.draw (w.alt (w.x i)) = G w.draw (w.alt (w.x i)) := by
  intro i
  have h₀ : v.x 0 = w.x 0 := congrArg (fun z => z.1.1) e
  have ha : v.alt (v.x 0) = w.alt (w.x 0) := congrArg (fun z => z.1.2) e
  have hu : location B hm (v.x i) = location B hm (w.x i) := congrArg (fun z => (z.2 i).1) e
  have hx := location_inj B hm (v.live i) (w.live i)
    (by rw [v.same i 0, h₀, w.same 0 i]) hu
  rw [h₀] at ha
  have hy := B.extend v.commute w.commute (w.live 0) (w.live i) (w.same 0 i) ha
  have hh : G v.draw (a (v.x i)) = G w.draw (a (w.x i)) := congrArg (fun z => (z.2 i).2) e
  refine ⟨by rwa [hx] at hh,?_⟩
  rw [w.adj,← hy,← hh,← hx, v.adj]

variable [Fintype Ω] {p : Dist Ω}

end Star
end
end PolyDiam.Short

end

-- PolyListTravel
section

/-! # Static certificates for two differing endpoints
Each route edge records its outgoing point, the alternate image within
its period class and the incoming position within the preceding box.
The first incoming point and its alternate image are given separately.
No conditional probability for adaptive queries is needed. -/
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {G H : Ω → Perm V} {a b c : Perm V}

/-- The travel data used by `Short`, carrying `draw`, `left`, `right`, `x`, `y`. -/
structure Travel (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V) (a b c : Perm V) where
  /-- The draw component of `Travel`, of type `Ω`. -/
  draw : Ω
  /-- The left component of `Travel`, of type `Perm V`. -/
  left : Perm V
  /-- The right component of `Travel`, of type `Perm V`. -/
  right : Perm V
  /-- The `x` component of `Travel`, of type `Fin s → V`. -/
  x : Fin s → V
  /-- The `y` component of `Travel`, of type `Fin s → V`. -/
  y : Fin s → V
  /-- The dir component of `Travel`, of type `Fin s → Bool`. -/
  dir : Fin s → Bool
  cl : left * h = h * left
  cr : right * h = h * right
  lx : ∀ i, x i ∈ retained h t m
  ly : ∀ i, y i ∈ retained h t m
  main : ∀ i, H draw (c (y i)) = b (G draw (a (x i)))
  alt : ∀ i, H draw (right (y i)) = G draw (left (x i))
  ix : Function.Injective x
  iy : Function.Injective y
  fx : ∀ i j, a (x i) ≠ left (x j)
  fy : ∀ i j, c (y i) ≠ right (y j)
  turn : ∀ i j : Fin s, i.val + 1 = j.val → dir j = !(dir i)
  link : ∀ i j : Fin s, i.val + 1 = j.val →
    Graph.back (B.pick (x i)) (B.pick (y i)) (dir i) =
    Graph.front (B.pick (x j)) (B.pick (y j)) (dir j)

/-- The existence condition `∃ w : Travel B s G H a b c, w.draw = u`. -/
def travelEvent (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V) (a b c : Perm V) (u : Ω) : Prop :=
  ∃ w : Travel B s G H a b c, w.draw = u

namespace Travel
variable (w : Travel B s G H a b c)

/-- The entry given by `Graph.front (w.x i) (w.y i) (w.dir i)`. -/
def entry (i : Fin s) := Graph.front (w.x i) (w.y i) (w.dir i)
/-- The exit point given by `Graph.back (w.x i) (w.y i) (w.dir i)`. -/
def exitPt (i : Fin s) := Graph.back (w.x i) (w.y i) (w.dir i)
/-- The enter map given by `if w.dir i then w.left else w.right`. -/
def enterMap (i : Fin s) := if w.dir i then w.left else w.right
/-- The exit map given by `if w.dir i then w.right else w.left`. -/
def exitMap (i : Fin s) := if w.dir i then w.right else w.left

theorem entry_live (i : Fin s) : w.entry i ∈ retained h t m := by
  unfold entry Graph.front
  split
  · exact w.lx _
  exact w.ly _

theorem exit_live (i : Fin s) : w.exitPt i ∈ retained h t m := by
  unfold exitPt Graph.back
  split
  · exact w.ly _
  exact w.lx _

theorem exit_comm (i : Fin s) : w.exitMap i * h = h * w.exitMap i := by
  unfold exitMap
  split
  · exact w.cr
  exact w.cl

theorem join (i j : Fin s) (hij : i.val + 1 = j.val) :
    B.pick (w.exitPt i) = B.pick (w.entry j) := by
  have he := w.link i j hij
  cases h₁ : w.dir i <;> cases h₂ : w.dir j <;>
    simpa only [exitPt, entry, Graph.back, Graph.front, h₁, h₂,
        Bool.false_eq_true,↓reduceIte] using he

theorem nextMap (i j : Fin s) (hij : i.val + 1 = j.val) :
    w.enterMap j = w.exitMap i := by
        cases hi : w.dir i <;> simp [enterMap, exitMap, w.turn i j hij, hi]

/-- The name functions of type `(V × V) × (Fin s → Bool × V × V × V × Fin t × Fin (2 * m))`. -/
abbrev Name (V : Type) (s t m : ℕ) :=
  (V × V) × (Fin s → Bool × V × V × V × Fin t × Fin (2 * m))

/-- The name data in the travel construction. -/
def name (hs : 0 < s) (ht : 0 < t) (hm : 0 < m) (w : Travel B s G H a b c) : Name V s t m :=
  let i : Fin s := ⟨0, hs⟩
  ((w.entry i, w.enterMap i (w.entry i)), fun j => (w.dir j, G w.draw (a (w.x j)),
    G w.draw (w.left (w.x j)), w.exitPt j, className h ht (w.exitPt j) (w.exitMap j (w.exitPt j)),
    location B hm (w.entry j)))

variable {w} {v : Travel B s G H a b c} {hs : 0 < s} {ht : 0 < t} {hm : 0 < m}

theorem know_exit (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    v.exitPt i = w.exitPt i ∧
    v.exitMap i (v.exitPt i) = w.exitMap i (w.exitPt i) := by
  have he : v.exitPt i = w.exitPt i := congrArg (fun z => (z.2 i).2.2.2.1) e
  have hu : className h ht (v.exitPt i) (v.exitMap i (v.exitPt i)) =
      className h ht (w.exitPt i) (w.exitMap i (w.exitPt i)) :=
    congrArg (fun z => (z.2 i).2.2.2.2.1) e
  refine ⟨he,?_⟩
  rw [he] at hu ⊢
  exact className_inj ht (v.exit_comm i) (w.exit_comm i) (w.exit_live i) hu

theorem know_entry (e : name hs ht hm v = name hs ht hm w) (j : Fin s) :
    v.entry j = w.entry j ∧ v.enterMap j (v.entry j) = w.enterMap j (w.entry j) := by
  by_cases hj : j.val = 0
  · have hj' : j = ⟨0, hs⟩ := Fin.ext hj
    subst j
    exact ⟨congrArg (fun z => z.1.1) e, congrArg (fun z => z.1.2) e⟩
  let i : Fin s := ⟨j.val-1, by omega⟩
  have hij : i.val + 1 = j.val := by unfold i; simp; omega
  obtain ⟨hx, hv⟩ := know_exit e i
  have hbox : B.pick (v.entry j) = B.pick (w.entry j) := by
    rw [← v.join i j hij, hx, w.join i j hij]
  have hloc : location B hm (v.entry j) = location B hm (w.entry j) :=
    congrArg (fun z => (z.2 j).2.2.2.2.2) e
  have he := location_inj B hm (v.entry_live j) (w.entry_live j) hbox hloc
  refine ⟨he,?_⟩
  rw [he, v.nextMap i j hij, w.nextMap i j hij]
  rw [hx] at hv
  exact B.extend (v.exit_comm i) (w.exit_comm i) (w.exit_live i) (w.entry_live j)
    (w.join i j hij) hv

theorem know_ends (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    v.x i = w.x i ∧ v.y i = w.y i ∧ v.left (v.x i) = w.left (w.x i) ∧
      v.right (v.y i) = w.right (w.y i) := by
  have hd : v.dir i = w.dir i := congrArg (fun z => (z.2 i).1) e
  have h₁ := know_entry e i
  have h₂ := know_exit e i
  cases hdir : w.dir i <;>
    simp only [entry, exitPt, enterMap, exitMap, Graph.front, Graph.back, hd, hdir, ↓reduceIte]
      at h₁ h₂ <;>
    tauto

theorem decode (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    G v.draw (a (w.x i)) = G w.draw (a (w.x i)) ∧
    G v.draw (w.left (w.x i)) = G w.draw (w.left (w.x i)) ∧
    H v.draw (c (w.y i)) = H w.draw (c (w.y i)) ∧
    H v.draw (w.right (w.y i)) = H w.draw (w.right (w.y i)) := by
  obtain ⟨hx, hy, hl, hr⟩ := know_ends e i
  have he : G v.draw (a (v.x i)) = G w.draw (a (w.x i)) := congrArg (fun z => (z.2 i).2.1) e
  have hf : G v.draw (v.left (v.x i)) = G w.draw (w.left (w.x i)) :=
    congrArg (fun z => (z.2 i).2.2.1) e
  exact ⟨by rwa [hx] at he, by rwa [hl] at hf, by rw [← hy, v.main, he, hy, w.main],
    by rw [← hr, v.alt, hf, hr, w.alt]⟩

theorem rare [Fintype Ω] {p : Dist Ω} (L : Scale (Fintype.card V) t m s)
    (hg : PairSpread p G H (4 * s) (4 / (Fintype.card V : ℝ))) :
    p.mass (travelEvent B s G H a b c) ≤ 1 / 10 := by
  let q : ℝ := 4 / (Fintype.card V : ℝ)
  have hs : 0 < s := lt_of_lt_of_le (by decide) L.path
  have hl : (Fintype.card (Name V s t m) : ℝ) * (q ^ (2 * s) * q ^ (2 * s)) ≤ 1 / 10 := by
    have he : (Fintype.card (Name V s t m) : ℝ) =
        (Fintype.card V : ℝ) ^ 2 * (4 * (Fintype.card V : ℝ) ^ 3 * t * m) ^ s := by
      simp only [Name, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      apply congrArg₂ (· * ·)
      · ring
      exact congrArg (fun z : ℝ => z ^ s) (by ring)
    rw [he]
    exact L.path_num
  refine le_trans (p.coded (fun w : Travel B s G H a b c => w.draw) (name hs L.bands L.bin)
    (fun _ h => h) (show 0 ≤ q ^ (2 * s) * q ^ (2 * s) by positivity) ?_) hl
  intro w
  let x := arrowInputs a w.left w.x
  let y := arrowInputs c w.right w.y
  have ht : Fintype.card (Fin s ⊕ Fin s) = 2 * s := by simp [two_mul]
  have he := hg.both (ht.le.trans (by omega)) (ht.le.trans (by omega))
    x (fun i => G w.draw (x i)) y (fun i => H w.draw (y i))
    (arrowInputs_inj w.ix w.fx) (arrowInputs_inj w.iy w.fy)
  rw [ht] at he
  refine (p.bound ?_).trans he
  rintro u ⟨v, rfl, e⟩
  constructor <;> rintro (i|i)
  · exact (decode e i).1
  · exact (decode e i).2.1
  · exact (decode e i).2.2.1
  · exact (decode e i).2.2.2

end Travel
end
end PolyDiam.Short

end

-- PolyListWitness
section

/-! # Extracting the collision certificate from a competing marking -/
namespace PolyDiam.Short
open Equiv Finset Real
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {X Y a a' b c c' : Perm V} {D F : Finset V}

/-- The sound data used by `Short`, carrying `first`, `second`, `sparse`. -/
structure Sound (B : Bins h t m) (s : ℕ) (F : Finset V) (X Y : Perm V) : Prop where
  first : B.stable F X
  second : B.stable F Y
  sparse : B.sparse s F X Y

theorem marked_path (L : Scale (Fintype.card V) t m s) (hf : F.card = K * t)
    (hg : Sound B s F X Y) (hd : Eligible h t m F X Y a a' c c' D) :
    ∃ (e : Fin s → V) (d : Fin s → Bool),
      Graph.Route D (fun z => B.pick (X z)) (fun z => B.pick (Y z)) e d := by
  have hcover (z) (hz : z ∈ D) :
      Sum.inl (B.pick (X z)) ∈ B.vertices ∧ Sum.inr (B.pick (Y z)) ∈ B.vertices :=
    ⟨inl_mem_disjSum.mpr (B.assigned _ (hd.left z hz)).1,
      inr_mem_disjSum.mpr (B.assigned _ (hd.right z hz)).1⟩
  have hcard : 4 * s + 4 * B.vertices.card ≤ D.card := by
    have hh := hd.size
    have hv := B.vertices_bound L
    have hs := L.spare
    unfold K at hf
    omega
  refine Graph.route hcover hcard ((by decide : 0 < 10).trans_le L.path) ?_
  intro U hU hcap
  apply lt_of_le_of_lt _ (hg.sparse U hU hcap)
  apply card_le_card
  intro z hz
  obtain ⟨hz, hx, hy⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hd.sub hz, mem_filter.mpr ⟨hd.left z hz, hx⟩,
    mem_filter.mpr ⟨hd.right z hz, hy⟩⟩

/--
The suspect given by `starEvent B G a b u ∨ starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c
u`.
-/
def suspect (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V)
    (a b c : Perm V) (u : Ω) : Prop :=
  starEvent B G a b u ∨ starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u

theorem detect (L : Scale (Fintype.card V) t m s) (hf : F.card = K * t)
    (hg : Sound B s F X Y) (hd : Eligible h t m F X Y a a' c c' D)
    (ha : a' * h = h * a') (hc : c' * h = h * c') (he : a ≠ a' ∨ c ≠ c')
    {G H : Ω → Perm V} {u : Ω}
    (hm : ∀ z ∈ F, H u (c (Y z)) = b (G u (a (X z))))
    (hw : ∀ z ∈ F, H u (c' (Y z)) = G u (a' (X z))) :
    suspect B s G H a b c u := by
  have hs : 10 * B.centres.card ≤ D.card := by
    have hh := hd.size
    have hv := B.size L
    unfold K at hf
    omega
  have hp : 0 < D.card := by
    have hh := hd.size
    have hx : 0 < F.card := hf.symm ▸ Nat.mul_pos K_pos L.bands
    omega
  by_cases h₁ : c = c'
  · have he' := he.resolve_right (not_not.mpr h₁)
    obtain ⟨e, hi, hd', hbox⟩ := B.star_points X hs hp hd.left
    refine .inl ⟨⟨u, a', fun i => X (e i), ha, fun i => hd.left _ (hd' i), hbox,?_,
      X.injective.comp hi, fun i j => hd.first he' _ (hd' i) _ (hd' j)⟩, rfl⟩
    intro i
    have hx := hd.sub (hd' i)
    rw [← hw _ hx,← h₁, hm _ hx]
  by_cases h₂ : a = a'
  · obtain ⟨e, hi, hd', hbox⟩ := B.star_points Y hs hp hd.right
    refine .inr (.inl ⟨⟨u, c', fun i => Y (e i), hc, fun i => hd.right _ (hd' i), hbox,?_,
      Y.injective.comp hi, fun i j => hd.second h₁ _ (hd' i) _ (hd' j)⟩, rfl⟩)
    intro i
    have hx := hd.sub (hd' i)
    rw [hw _ hx,← h₂, hm _ hx]
    exact (b.symm_apply_apply _).symm
  obtain ⟨e, d, hpath⟩ := marked_path L hf hg hd
  refine .inr (.inr ⟨⟨u, a', c', fun i => X (e i), fun i => Y (e i), d, ha, hc,
    fun i => hd.left _ (hpath.edges i), fun i => hd.right _ (hpath.edges i),
    fun i => hm _ (hd.sub (hpath.edges i)), fun i => hw _ (hd.sub (hpath.edges i)),
    X.injective.comp hpath.injective, Y.injective.comp hpath.injective,
    fun i j => hd.first h₂ _ (hpath.edges i) _ (hpath.edges j),
    fun i j => hd.second h₁ _ (hpath.edges i) _ (hpath.edges j),
    hpath.turn, hpath.matchBox⟩, rfl⟩)

theorem sound_failure [Fintype Ω] {p : Dist Ω} {G H : Ω → Perm V}
    (B : Bins h t m) (ht : Threshold h t) (L : Scale (Fintype.card V) t m s)
    (hf : F.card = K * t)
    (hp : PairSpread p G H (4 * s) (4 / (Fintype.card V : ℝ))) :
    p.mass (fun u => ¬ Sound B s F (G u) (H u)) ≤ 3 / 10 := by
  let f (u : Ω) := ¬ B.stable F (G u)
  let g (u : Ω) := ¬ B.stable F (H u)
  let r (u : Ω) := ¬ B.sparse s F (G u) (H u)
  have h₁ : p.mass f ≤ 1 / 10 := B.unstable ht L hp.fst hf
  have h₂ : p.mass g ≤ 1 / 10 := B.unstable ht L hp.snd hf
  have h₃ : p.mass r ≤ 1 / 10 :=
    (B.density_bound hp (by positivity) ((by decide : 0 < 10).trans_le L.path) F).trans
      (L.sparse_num (B.vertices_bound L) hf)
  have hh : p.mass (fun u => g u ∨ r u) ≤ p.mass g + p.mass r := p.union fun _ h => h
  refine (p.union (Q := f) (R := fun u => g u ∨ r u) ?_).trans ?_
  · intro u hu
    by_contra! H'
    exact hu ⟨by simpa [f] using H'.1, by simpa [g] using H'.2.1, by simpa [r] using H'.2.2⟩
  linarith only [h₁, h₂, h₃, hh]

end
end PolyDiam.Short

end

-- PolyListDanger
section

/-! # Probability of a competing certificate
At a star the alternate image of the root has at most t choices.
Keeping this saving leaves room for all exceptional events together. -/
namespace PolyDiam.Short
open Equiv Finset Real
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {G H : Ω → Perm V} {a b c : Perm V} {p : Dist Ω}

theorem Star.root_bound (L : Scale (Fintype.card V) t m s)
    (hg : Spread p G (4 * s) (4 / (Fintype.card V : ℝ))) :
    p.mass (starEvent B G a b) ≤ 1 / 100 := by
  let n := Fintype.card V
  let C := (V × Fin t) × (Fin 10 → Fin (2 * m) × V)
  let f (w : Star B G a b) : C :=
    ((w.x 0, className h L.bands (w.x 0) (w.alt (w.x 0))), (name L.bin w).2)
  let q : ℝ := 4 / (n : ℝ)
  have hl : (Fintype.card C : ℝ) * q ^ 20 ≤ 1 / 100 := by
    have he : (Fintype.card C : ℝ) = ((n : ℝ) * t) * (2 * m * n : ℝ) ^ 10 := by simp [C, n]
    have ht : (10 : ℝ) * t ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_right t (by norm_num [K] : 10 ≤ K)).trans L.cap
    have ht' : (n : ℝ) * t ≤ (n : ℝ) ^ 2 / 10 := by
      linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)]
    rw [he]
    calc
      _ ≤ ((n : ℝ) ^ 2 / 10) * (2 * m * n : ℝ) ^ 10 * q ^ 20 := by gcongr
      _ = ((n : ℝ) ^ 2 * (2 * m * n : ℝ) ^ 10 * q ^ 20) / 10 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right L.star_num (by norm_num : (0 : ℝ) ≤ 10)).trans_eq
        (by norm_num)
  refine le_trans (p.coded (fun w : Star B G a b => w.draw) f
    (fun _ h => h) (show 0 ≤ q ^ 20 by positivity) ?_) hl
  intro w
  let x := arrowInputs a w.alt w.x
  let y := fun i => G w.draw (x i)
  have ht : Fintype.card (Fin 10 ⊕ Fin 10) = 20 := by simp
  have hu := hg (ht.le.trans (by have := L.path; omega)) x y (arrowInputs_inj w.inj w.free)
  rw [ht] at hu
  refine (p.bound ?_).trans hu
  rintro u ⟨v, rfl, e⟩
  have h₁ : v.x 0 = w.x 0 := congrArg (fun z => z.1.1) e
  have h₂ : className h L.bands (v.x 0) (v.alt (v.x 0)) =
      className h L.bands (w.x 0) (w.alt (w.x 0)) := congrArg (fun z => z.1.2) e
  rw [h₁] at h₂
  have h₃ := className_inj L.bands v.commute w.commute (w.live 0) h₂
  have he : name L.bin v = name L.bin w := Prod.ext
    (Prod.ext h₁ (by
      change v.alt (v.x 0) = w.alt (w.x 0)
      rwa [h₁])) (congrArg (fun z : C => z.2) e)
  rintro (i|i)
  · exact (decode he i).1
  exact (decode he i).2

theorem suspect_rare (L : Scale (Fintype.card V) t m s)
    (hg : PairSpread p G H (4 * s) (4 / (Fintype.card V : ℝ))) :
    p.mass (suspect B s G H a b c) ≤ 1 / 5 := by
  have hr := p.union (Q := starEvent B H c b⁻¹) (R := travelEvent B s G H a b c)
    (P := fun u => starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u) (fun _ h => h)
  refine (p.union (Q := starEvent B G a b)
    (R := fun u => starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u)
    (fun _ h => h)).trans ?_
  have he := add_le_add (Star.root_bound (B := B) (a := a) (b := b) L hg.fst)
    (hr.trans (add_le_add (Star.root_bound L hg.snd) (Travel.rare L hg)))
  exact he.trans (by norm_num)

end
end PolyDiam.Short

end

-- PolyListTriple
section

/-! # A common pair of connectors
The two endpoint variables enter symmetrically. For connectors u,v the
product used here is (v c)⁻¹ b (u a), with both u and v drawn from the
same precise law. -/
namespace PolyDiam.Short
open Equiv Finset Real WordBall Law
noncomputable section

/-- The connector given by `Perm V × Perm V`. -/
abbrev Connector (V : Type) := Perm V × Perm V

variable {V : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {t m s : ℕ} {B : Bins h t m} {A C : Finset (Perm V)}

/-- The triple given by `↥A × ↥C × ↥A`. -/
abbrev Triple (A C : Finset (Perm V)) := ↥A × ↥C × ↥A

/-- The word given by `(u.2 * d.2.2.val)⁻¹ * (d.2.1.val * (u.1 * d.1.val))`. -/
def word (u : Connector V) (d : Triple A C) : Perm V :=
  (u.2 * d.2.2.val)⁻¹ * (d.2.1.val * (u.1 * d.1.val))

/-- The numerical unique good used in the short estimate. -/
def uniqueGood (B : Bins h t m) (s : ℕ) (F : ↥C → Finset V)
    (u : Connector V) (d : Triple A C) : Prop :=
  Sound B s (F d.2.1) (u.1 * d.1.val)⁻¹ (u.2 * d.2.2.val)⁻¹ ∧
  ¬ suspect B s Prod.fst Prod.snd d.1.val d.2.1.val d.2.2.val u

theorem many_unique {p : Prob V} (B : Bins h t m)
    (L : Scale (Fintype.card V) t m s) (ht : Threshold h t)
    (hp : PairSpread (pair p) Prod.fst Prod.snd (4 * s) (4 / (Fintype.card V : ℝ)))
    {F : ↥C → Finset V} (hf : ∀ b, (F b).card = K * t) (d : Triple A C) :
    1 / 2 ≤ (pair p).mass (fun u => uniqueGood B s F u d) := by
  let U := fun u : Connector V => Sound B s (F d.2.1) (u.1 * d.1.val)⁻¹ (u.2 * d.2.2.val)⁻¹
  let R := suspect B s Prod.fst Prod.snd d.1.val d.2.1.val d.2.2.val
  have hu : (pair p).mass (fun u => ¬ U u) ≤ 3 / 10 :=
    sound_failure B ht L (hf _) (pair_inv hp (by positivity) _ _)
  have hr : (pair p).mass R ≤ 1 / 5 := suspect_rare L hp
  have he := (pair p).fail (fun u => uniqueGood B s F u d)
  have hh := (pair p).union (P := fun u => ¬ uniqueGood B s F u d)
    (Q := fun u => ¬ U u) (R := R) (by
      intro u h'
      by_cases e : U u
      · exact .inr (of_not_not fun hn => h' ⟨e, hn⟩)
      exact .inl e)
  linarith only [hu, hr, he, hh]

omit [Fintype V] [DecidableEq V] in
theorem true_arrow {u : Connector V} {d : Triple A C} {x y : V}
    (e : word u d x = y) :
    u.2 (d.2.2.val y) = d.2.1.val (u.1 (d.1.val x)) :=
  ((u.2 * d.2.2.val).symm_apply_eq.mp e).symm

omit [Fintype V] [DecidableEq V] in
theorem marked_arrow {u : Connector V} {d e : Triple A C} (he : word u d = word u e)
    (z : V) (hz : e.2.1.val z = z) :
    let x := (u.1 * e.1.val)⁻¹ z
    let y := (u.2 * e.2.2.val)⁻¹ z
    u.2 (d.2.2.val y) = d.2.1.val (u.1 (d.1.val x)) := by
  intro x y
  apply true_arrow (u := u) (d := d)
  rw [he]
  have hx : (u.1 * e.1.val) x = z := (u.1 * e.1.val).apply_symm_apply _
  change (u.2 * e.2.2.val)⁻¹ (e.2.1.val ((u.1 * e.1.val) x)) = _
  rw [hx, hz]

omit [Fintype V] [DecidableEq V] in
theorem endpoints_equal {u : Connector V} {d e : Triple A C}
    (he : word u d = word u e) (hl : d.1.val = e.1.val) (hr : d.2.2.val = e.2.2.val) : d = e := by
  unfold word at he
  rw [hl, hr] at he
  exact Prod.ext (Subtype.ext hl)
    (Prod.ext (Subtype.ext (mul_right_cancel (mul_left_cancel he))) (Subtype.ext hr))

theorem unique_inj (L : Scale (Fintype.card V) t m s) {F : ↥C → Finset V}
    (hf : ∀ b, (F b).card = K * t) (hfix : ∀ b, ∀ z ∈ F b, b.val z = z)
    (hm : ∀ a ∈ A, a * h = h * a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 200000 * (agree a b).card ≤ Fintype.card V)
    {u : Connector V} {d e : Triple A C}
    (hd : uniqueGood B s F u d) (he : uniqueGood B s F u e)
    (hword : word u d = word u e) : d = e := by
  by_cases hends : d.1.val = e.1.val ∧ d.2.2.val = e.2.2.val
  · exact endpoints_equal hword hends.1 hends.2
  obtain ⟨D, hD⟩ := B.thin L (hf e.2.1) he.1.first he.1.second
    (hm _ d.1.property) (hm _ e.1.property) (hm _ d.2.2.property) (hm _ e.2.2.property)
    (hsep _ d.1.property _ e.1.property) (hsep _ d.2.2.property _ e.2.2.property)
  refine False.elim (hd.2 (detect L (hf e.2.1) he.1 hD (hm _ e.1.property)
    (hm _ e.2.2.property) (not_and_or.mp hends) ?_ ?_))
  · intro z hz
    exact marked_arrow hword z (hfix _ _ hz)
  intro z _
  exact ((u.2 * e.2.2.val).apply_symm_apply z).trans ((u.1 * e.1.val).apply_symm_apply z).symm

theorem product_count {p : Prob V} (B : Bins h t m)
    (L : Scale (Fintype.card V) t m s) (ht : Threshold h t)
    (hp : PairSpread (pair p) Prod.fst Prod.snd (4 * s) (4 / (Fintype.card V : ℝ)))
    {F : ↥C → Finset V} (hf : ∀ b, (F b).card = K * t) (hfix : ∀ b, ∀ z ∈ F b, b.val z = z)
    (hm : ∀ a ∈ A, a * h = h * a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 200000 * (agree a b).card ≤ Fintype.card V)
    {T : Finset (Perm V)} (hw : ∀ u, (pair p).w u ≠ 0 → ∀ d : Triple A C, word u d ∈ T) :
    A.card * C.card * A.card ≤ 2 * T.card := by
  classical
  obtain ⟨u, hu, hsize⟩ := (pair p).large (fun u (d : Triple A C) => uniqueGood B s F u d)
    (many_unique B L ht hp hf)
  let D := univ.filter fun d : Triple A C => uniqueGood B s F u d
  have he : D.card ≤ T.card := by
    apply card_le_card_of_injOn (word u) (fun _ _ => hw u hu _)
    intro d hd e he
    exact unique_inj L hf hfix hm hsep (mem_filter.mp hd).2 (mem_filter.mp he).2
  simp only [Triple, Fintype.card_prod, Fintype.card_coe] at hsize
  rw [mul_assoc A.card]
  exact hsize.trans (Nat.mul_le_mul_left _ he)

end
end PolyDiam.Short

end

-- PolyListQuery
section

/-! # Supplying the connector queries from the precise law
Every conjugate of a suitable power supplies the required number of
marks. The radius of a represented product is at most 21W. -/
namespace PolyDiam.Short
open Equiv Real Finset WordBall Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ}
    {ρ : ℝ} {a h : Perm V}

theorem orbit_marks {d : ℕ} (hd : d ≤ PolyDiam.fixed h) (v : ↥(orbit S W h)) :
    ∃ F : Finset V, F.card = d ∧ ∀ z ∈ F, v.val z = z := by
  obtain ⟨E, he, hc⟩ := exists_subset_card_eq
    (show d ≤ (univ.filter fun x => h x = x).card from hd)
  obtain ⟨g, _, hg⟩ := mem_image.mp v.property
  refine ⟨E.image g, (card_image_of_injective _ g.injective).trans hc,?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  rw [← hg, Perm.mul_apply, Perm.mul_apply, show g⁻¹ (g x) = x from g.symm_apply_apply _,
    (mem_filter.mp (he hx)).2]

theorem word_length {p : Prob V} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hh : h ∈ ball S W)
    (hp : p.Supported S W) (u : Connector V) (hu : (pair p).w u ≠ 0)
    (d : Triple (central S W a) (orbit S W h)) : word u d ∈ ball S (30 * W) := by
  have h₁ := hp u.1 (fun ht => hu (by simp [pair, ht]))
  have h₂ := hp u.2 (fun ht => hu (by simp [pair, ht]))
  have hm : d.2.1.val ∈ ball S (W + W + W) := by
    obtain ⟨g, hg, he⟩ := mem_image.mp d.2.1.property
    rw [← he]
    exact WordBall.mul_mem (WordBall.mul_mem hg hh) (inv_mem hs hg)
  exact ball_mono (by omega : W + 8 * W + (W + W + W + (W + 8 * W)) ≤ 30 * W)
    (WordBall.mul_mem (inv_mem hs (WordBall.mul_mem h₂ (mem_filter.mp d.2.2.property).1))
      (WordBall.mul_mem hm (WordBall.mul_mem h₁ (mem_filter.mp d.1.property).1)))

theorem query_product (H : Sparse S U W k b ρ) : Product S W := by
  intro a t ht h hh hf
  have hn : 1000 ≤ Fintype.card V := le_trans (by decide) H.frame.degree
  obtain ⟨m, s, L, hscale⟩ := choose_scale ht hn (log_floor H.frame.logs H.frame.pos)
  obtain ⟨B⟩ := make_bins a t m L.bin
  obtain ⟨p, hp, hprec⟩ := H.precision
  have hq := precise_spread hprec (hscale.trans H.lower) ((by decide : 0 < 1000).trans_le hn) L.room
  choose F hF hfix using orbit_marks (S := S) (W := W) hf
  exact product_count B L ht hq hF hfix
    (fun _ hg => (mem_filter.mp hg).2)
    (fun _ hg _ hh => separated H (mem_filter.mp hg).1 (mem_filter.mp hh).1)
    (word_length H.frame.symm hh hp)

end
end PolyDiam.Short

end

-- PolyListVerified
section

/-! # The short lists, Appendix A12–A20
The degree assumptions already included in the starting frame suffice. -/
namespace PolyDiam.Short

theorem product_step : ProductStep 0 := by
  intro X _ _ S U W k _ H
  exact query_product H

theorem list_step : ListStep powerBudget 0 rho := step_of_product product_step

end PolyDiam.Short

end

end BabaiDiameter
