/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Uniform.SliceEnd

/-!
Front.lean — the first m points and the other N points of [N + m].

  * `J S Z`             the subset of [N + m] with trace S on the first m points and trace Z on the
    others
  * `SI.dominate`       a shifted increasing function does not drop if all initial segments contain
    at least as many points of the set
  * `bl N₀ a S`         the function Z ↦ a(J S Z), made blind on the first N₀ of the other points:
    the minimum over all rearrangements there
  * `gB`, `dB`          the means of `bl N₀ a S` and of Z ↦ a(J S Z) over the sets Z with #S + #Z =
    r
  * `SI_gB`             gB is shifted increasing in S
  * `dB_le_gB`          dB(S) ≤ gB(S') for S ⊆ S' with N₀ more points:  blindness costs N₀ points
    of the front
-/

@[expose] public section

open Finset

namespace UniformEMC

variable {N m : ℕ}

/-! ### Gluing -/

/-- The subset of `[N + m]` with trace `S` on the first `m` points and trace `Z` on the others. -/
def J (S : Finset (Fin m)) (Z : Finset (Fin N)) : Finset (Fin (N + m)) :=
  S.map (Fin.castLEEmb (Nat.le_add_left m N)) ∪ Z.map (Fin.addNatEmb m)

lemma mem_J {S : Finset (Fin m)} {Z : Finset (Fin N)} {x : Fin (N + m)} :
    x ∈ J S Z ↔ (∃ i ∈ S, i.val = x.val) ∨ ∃ i ∈ Z, i.val + m = x.val := by
  simp only [J, mem_union, mem_map, Fin.ext_iff]
  rfl

lemma disjoint_front_rest (S : Finset (Fin m)) (Z : Finset (Fin N)) :
    Disjoint (S.map (Fin.castLEEmb (Nat.le_add_left m N))) (Z.map (Fin.addNatEmb m)) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  obtain ⟨j, _, h⟩ := mem_map.mp hy
  have h' : j.val + m = i.val := congrArg Fin.val h
  omega

lemma card_J (S : Finset (Fin m)) (Z : Finset (Fin N)) : #(J S Z) = #S + #Z := by
  rw [J, card_union_of_disjoint (disjoint_front_rest S Z), card_map, card_map]

/-- The number of points of `J S Z` in an initial segment. -/
lemma count_J (S : Finset (Fin m)) (Z : Finset (Fin N)) (x : ℕ) :
    #((J S Z).filter fun i => i.val < x) = #(S.filter fun i => i.val < x) + #(Z.filter fun i =>
      i.val + m < x) := by
  rw [J, filter_union, card_union_of_disjoint ((disjoint_front_rest S Z).mono (filter_subset _ _)
    (filter_subset _ _)), filter_map, filter_map,
    card_map, card_map]
  rfl

lemma disjoint_J {S S' : Finset (Fin m)} {Z Z' : Finset (Fin N)} (hS : Disjoint S S') (hZ :
    Disjoint Z Z') : Disjoint (J S Z) (J S' Z') := by
  rw [disjoint_left]
  intro x hx hx'
  rw [mem_J] at hx hx'
  rcases hx with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;> rcases hx' with ⟨j, hj, e'⟩ | ⟨j, hj, e'⟩
  · obtain rfl : i = j := Fin.ext (e.trans e'.symm)
    exact disjoint_left.mp hS hi hj
  · omega
  · omega
  · obtain rfl : i = j := Fin.ext (by omega)
    exact disjoint_left.mp hZ hi hj

/-- The first point belongs to the front. -/
lemma J_insert (S : Finset (Fin m)) (Z : Finset (Fin N)) :
    insert 0 ((J S Z).map (Fin.succEmb (N + m))) = J (m := m + 1) (insert 0 (S.map (Fin.succEmb
      m))) Z := by
  ext x
  rw [mem_J]
  refine Fin.cases ?_ (fun x => ?_) x
  · exact ⟨fun _ => Or.inl ⟨0, mem_insert_self _ _, rfl⟩, fun _ => mem_insert_self _ _⟩
  · rw [mem_insert, or_iff_right (Fin.succ_ne_zero x), show x.succ = Fin.succEmb (N + m) x from
    rfl, mem_map', mem_J]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i.succ, mem_insert_of_mem (mem_map_of_mem _ hi), congrArg (· + 1) e⟩
    · rintro ⟨i, hi, e⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact absurd e.symm (Nat.succ_ne_zero _)
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        exact ⟨j, hj, Nat.succ_injective e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, congrArg (· + 1) e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, Nat.succ_injective e⟩

lemma J_map (S : Finset (Fin m)) (Z : Finset (Fin N)) : (J S Z).map (Fin.succEmb (N + m)) = J (m :=
    m + 1) (S.map (Fin.succEmb m)) Z := by
  have h0 : (0 : Fin (N + m + 1)) ∉ J (m := m + 1) (S.map (Fin.succEmb m)) Z := by
    intro h
    rcases mem_J.mp h with ⟨i, hi, e⟩ | ⟨i, _, e⟩
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact Nat.succ_ne_zero _ e
    · exact Nat.succ_ne_zero _ e
  have h := congrArg (fun T => T.erase 0) (J_insert S Z)
  rw [erase_insert (zero_notMem_map_succ _)] at h
  rw [h]
  ext x
  rw [mem_erase]
  constructor
  · rintro ⟨hx, h'⟩
    rcases mem_J.mp h' with ⟨i, hi, e⟩ | h''
    · rcases mem_insert.mp hi with rfl | hi
      · exact absurd (Fin.ext e.symm) hx
      · exact mem_J.mpr (Or.inl ⟨i, hi, e⟩)
    · exact mem_J.mpr (Or.inr h'')
  · intro h'
    refine ⟨fun hx => h0 (hx ▸ h'), ?_⟩
    rcases mem_J.mp h' with ⟨i, hi, e⟩ | h''
    · exact mem_J.mpr (Or.inl ⟨i, mem_insert_of_mem hi, e⟩)
    · exact mem_J.mpr (Or.inr h'')

/-! ### Domination -/

/-- **Domination.**  If every initial segment contains at least as many points of `R'` as of `R`,
  then `a(R) ≤ a(R')`. -/
theorem SI.dominate {n : ℕ} {a : Finset (Fin n) → ℝ} (h : SI a) : ∀ (k : ℕ) (R R' : Finset (Fin
    n)), #(R \ R') = k →
    (∀ x : ℕ, #(R.filter fun i => i.val < x) ≤ #(R'.filter fun i => i.val < x)) → a R ≤ a R' := by
  intro k
  induction k with
  | zero =>
    intro R R' hc _
    exact h.mono _ _ (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hc))
  | succ k ih =>
    intro R R' hc hd
    have hne : (R \ R').Nonempty := card_pos.mp (by omega)
    -- the smallest point of R \ R'
    set j := (R \ R').min' hne with hj
    have hjm : j ∈ R \ R' := min'_mem _ _
    obtain ⟨hjR, hjR'⟩ := mem_sdiff.mp hjm
    have below : ∀ x ∈ R, x < j → x ∈ R' := fun x hx hxj => by
      by_contra hx'
      exact absurd (min'_le _ x (mem_sdiff.mpr ⟨hx, hx'⟩)) (not_le.mpr hxj)
    -- R' has a point i < j outside R
    obtain ⟨i, hi', hi⟩ : ∃ i ∈ R'.filter fun x => x.val < j.val, i ∉ R.filter fun x =>
      x.val < j.val := by
      by_contra hcon
      push Not at hcon
      have h1 := card_le_card (fun x hx => hcon x hx : (R'.filter fun x =>
        x.val < j.val) ⊆ R.filter fun x => x.val < j.val)
      have h2 := hd (j.val + 1)
      have e1 : (R.filter fun x => x.val < j.val + 1) = insert j (R.filter fun x =>
        x.val < j.val) := by
        ext x
        simp only [mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨hx, h' | h'⟩
          · exact Or.inr ⟨hx, h'⟩
          · exact Or.inl (Fin.ext h')
        · rintro (rfl | ⟨hx, h'⟩)
          · exact ⟨hjR, Or.inr rfl⟩
          · exact ⟨hx, Or.inl h'⟩
      have e2 : (R'.filter fun x => x.val < j.val + 1) = R'.filter fun x => x.val < j.val := by
        ext x
        simp only [mem_filter, Nat.lt_succ_iff_lt_or_eq, and_congr_right_iff, or_iff_left_iff_imp]
        intro hx h'
        exact absurd (Fin.ext h' ▸ hx) hjR'
      rw [e1, e2, card_insert_of_notMem (by simp)] at h2
      omega
    rw [mem_filter] at hi'
    have hiR : i ∉ R := fun h' => hi (mem_filter.mpr ⟨h', hi'.2⟩)
    have hij : i < j := Fin.lt_def.mpr hi'.2
    refine (h.shift R i j hij hjR hiR).trans (ih _ R' ?_ fun x => ?_)
    · have : insert i (R.erase j) \ R' = (R \ R').erase j := by
        ext y
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd hi'.1 h2
          · exact ⟨h1.1, h1.2, h2⟩
        · exact fun h1 => ⟨Or.inr ⟨h1.1, h1.2.1⟩, h1.2.2⟩
      rw [this, card_erase_of_mem hjm, hc]
      rfl
    · rcases le_or_gt x j.val with hx | hx
      · -- below j everything lies in R'
        refine card_le_card fun y hy => ?_
        rw [mem_filter, mem_insert, mem_erase] at hy
        rw [mem_filter]
        refine ⟨?_, hy.2⟩
        rcases hy.1 with rfl | h1
        · exact hi'.1
        · exact below y h1.2 (Fin.lt_def.mpr (by omega))
      · refine le_trans (le_of_eq ?_) (hd x)
        have e : ((insert i (R.erase j)).filter fun y => y.val < x) = insert i ((R.filter fun y =>
          y.val < x).erase j) := by
          ext y
          simp only [mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1.1, h1.2, h2⟩
          · rintro (rfl | h1)
            · exact ⟨Or.inl rfl, by omega⟩
            · exact ⟨Or.inr ⟨h1.1, h1.2.1⟩, h1.2.2⟩
        have m1 : j ∈ R.filter fun y => y.val < x := mem_filter.mpr ⟨hjR, hx⟩
        have m2 : i ∉ (R.filter fun y => y.val < x).erase j := fun h' =>
          hiR (mem_filter.mp (mem_erase.mp h').2).1
        rw [e, card_insert_of_notMem m2, card_erase_of_mem m1]
        have := card_pos.mpr ⟨j, m1⟩
        omega

/-- Domination for glued sets. -/
lemma SI.dominate_J {a : Finset (Fin (N + m)) → ℝ} (h : SI a) {S S' : Finset (Fin m)} {Z Z' :
    Finset (Fin N)} (hS : S ⊆ S')
    (hZ : ∀ y : ℕ, #S + #(Z.filter fun i => i.val < y) ≤ #S' + #(Z'.filter fun i =>
      i.val < y)) : a (J S Z) ≤ a (J S' Z') := by
  refine h.dominate _ _ _ rfl fun x => ?_
  rw [count_J, count_J]
  rcases le_total x m with hx | hx
  · have e : ∀ Z : Finset (Fin N), (Z.filter fun i => i.val + m < x) = ∅ := fun Z =>
    filter_eq_empty_iff.mpr fun i _ => by omega
    rw [e, e]
    exact Nat.add_le_add_right (card_le_card (filter_subset_filter _ hS)) _
  · obtain ⟨y, rfl⟩ : ∃ y, x = m + y := ⟨x - m, by omega⟩
    have e1 : ∀ S : Finset (Fin m), (S.filter fun i => i.val < m + y) = S := fun S =>
      filter_true_of_mem fun i _ => by omega
    have e2 : ∀ Z : Finset (Fin N), (Z.filter fun i => i.val + m < m + y) = Z.filter fun i =>
      i.val < y := fun Z =>
      filter_congr fun i _ => by omega
    rw [e1, e1, e2, e2]
    exact hZ y

/-! ### Blind functions -/

/-- `Z'` arises from `Z` by a rearrangement of the points among the first `N₀` ones. -/
def Cl (N₀ : ℕ) (Z Z' : Finset (Fin N)) : Prop := #Z = #Z' ∧ ∀ i : Fin N,
    N₀ ≤ i.val → (i ∈ Z ↔ i ∈ Z')

lemma Cl.refl (N₀ : ℕ) (Z : Finset (Fin N)) : Cl N₀ Z Z := ⟨rfl, fun _ _ => Iff.rfl⟩

lemma Cl.symm {N₀ : ℕ} {Z Z' : Finset (Fin N)} (h : Cl N₀ Z Z') : Cl N₀ Z' Z := ⟨h.1.symm,
    fun i hi => (h.2 i hi).symm⟩

lemma Cl.trans {N₀ : ℕ} {Z Z' Z'' : Finset (Fin N)} (h : Cl N₀ Z Z') (h' : Cl N₀ Z' Z'') : Cl N₀ Z
    Z'' :=
  ⟨h.1.trans h'.1, fun i hi => (h.2 i hi).trans (h'.2 i hi)⟩

/-- The number of points beyond `y ≥ N₀` and below `y` does not change. -/
lemma Cl.count {N₀ : ℕ} {Z Z' : Finset (Fin N)} (h : Cl N₀ Z Z') {y : ℕ} (hy : N₀ ≤ y) :
    #(Z.filter fun i => i.val < y) = #(Z'.filter fun i => i.val < y) := by
  have e : (Z.filter fun x => ¬ x.val < y) = Z'.filter fun x => ¬ x.val < y := by
    ext x
    rw [mem_filter, mem_filter, and_congr_left_iff]
    exact fun hx => h.2 x (by omega)
  have e1 := card_filter_add_card_filter_not (s := Z) fun x => x.val < y
  have e2 := card_filter_add_card_filter_not (s := Z') fun x => x.val < y
  rw [e] at e1
  have := h.1
  omega

open Classical in
/-- **The function `Z ↦ a(J S Z)`, made blind on the first `N₀` points**: the minimum over all
  rearrangements there. -/
noncomputable def bl (N₀ : ℕ) (a : Finset (Fin (N + m)) → ℝ) (S : Finset (Fin m)) (Z : Finset (Fin
    N)) : ℝ :=
  (univ.filter fun Z' => Cl N₀ Z Z').inf' ⟨Z, mem_filter.mpr ⟨mem_univ _, Cl.refl N₀ Z⟩⟩ fun Z' =>
    a (J S Z')

variable {N₀ : ℕ} {a : Finset (Fin (N + m)) → ℝ}

open Classical in
lemma bl_le {S : Finset (Fin m)} {Z Z' : Finset (Fin N)} (h : Cl N₀ Z Z') : bl N₀ a S Z ≤ a (J S
    Z') :=
  inf'_le _ (mem_filter.mpr ⟨mem_univ _, h⟩)

open Classical in
lemma le_bl {S : Finset (Fin m)} {Z : Finset (Fin N)} {c : ℝ} (h : ∀ Z',
    Cl N₀ Z Z' → c ≤ a (J S Z')) : c ≤ bl N₀ a S Z :=
  le_inf' _ _ fun Z' hZ' => h Z' (mem_filter.mp hZ').2

lemma bl_unit (h : Unit01 a) (S : Finset (Fin m)) : Unit01 (bl N₀ a S) := fun Z =>
  ⟨le_bl fun _ _ => (h _).1, (bl_le (Cl.refl N₀ Z)).trans (h _).2⟩

lemma bl_blind (S : Finset (Fin m)) : Blind N₀ (bl N₀ a S) := fun _ _ hc ht =>
  le_antisymm (le_bl fun _ h => bl_le (Cl.trans ⟨hc, ht⟩ h)) (le_bl fun _ h =>
    bl_le (Cl.trans (Cl.symm ⟨hc, ht⟩) h))

lemma bl_shift (h : SI a) (S : Finset (Fin m)) : ShI (bl N₀ a S) := by
  -- one replacement of a point of W by a larger one
  have mv : ∀ (W : Finset (Fin N)) (i j : Fin N), i < j → i ∈ W → j ∉ W → a (J S (insert j (W.erase
    i))) ≤ a (J S W) := by
    intro W i j hij hi hj
    refine h.dominate_J subset_rfl fun y => Nat.add_le_add_left ?_ _
    refine card_le_card_of_injOn (fun x => if x = j then i else x) (fun x hx =>
      ?_) fun x hx y hy hxy => ?_
    · rw [mem_coe, mem_filter, mem_insert, mem_erase] at hx
      rw [mem_coe, mem_filter]
      dsimp only
      split_ifs with h'
      · subst h'
        exact ⟨hi, lt_trans (Fin.lt_def.mp hij) hx.2⟩
      · exact ⟨(hx.1.resolve_left h').2, hx.2⟩
    · rw [mem_coe, mem_filter, mem_insert, mem_erase] at hx hy
      dsimp only at hxy
      split_ifs at hxy with h1 h2 h2
      · rw [h1, h2]
      · exact absurd hxy.symm (hy.1.resolve_left h2).1
      · exact absurd hxy (hx.1.resolve_left h1).1
      · exact hxy
  intro Z i j hij hj hi
  rcases lt_or_ge j.val N₀ with hj0 | hj0
  · -- both points are among the first N₀ ones
    refine (bl_blind S _ _ ?_ fun x hx => ?_).le
    · rw [card_insert_of_notMem (fun h' => hi (mem_of_mem_erase h')), card_erase_of_mem hj]
      have := card_pos.mpr ⟨j, hj⟩
      omega
    · rw [mem_insert, mem_erase]
      have n1 : x ≠ i := fun h' => by rw [h'] at hx; exact absurd (Fin.lt_def.mp hij) (by omega)
      have n2 : x ≠ j := fun h' => by rw [h'] at hx; omega
      exact ⟨fun h' => Or.inr ⟨n2, h'⟩, fun h' => (h'.resolve_left n1).2⟩
  · refine le_bl fun W hW => ?_
    have cZ : #(insert i (Z.erase j)) = #Z := by
      rw [card_insert_of_notMem (fun h' => hi (mem_of_mem_erase h')), card_erase_of_mem hj]
      have := card_pos.mpr ⟨j, hj⟩
      omega
    have hjW : j ∉ W := fun h' => by
      have := (hW.2 j hj0).mpr h'
      rw [mem_insert, mem_erase] at this
      rcases this with h1 | h1
      · exact absurd h1 hij.ne'
      · exact h1.1 rfl
    -- a point i' < j of W that can be moved to j
    obtain ⟨i', hi'W, hi'j, hi'⟩ : ∃ i' ∈ W, i' < j ∧ ∀ x : Fin N, N₀ ≤ x.val → (x = i' ↔ x = i)
      := by
      rcases lt_or_ge i.val N₀ with hi0 | hi0
      · -- W has a point among the first N₀ ones
        have h1 := hW.count (y := N₀) le_rfl
        have h2 : 0 < #((insert i (Z.erase j)).filter fun x => x.val < N₀) := card_pos.mpr ⟨i,
          mem_filter.mpr ⟨mem_insert_self _ _, hi0⟩⟩
        obtain ⟨i', hi'⟩ := card_pos.mp (h1 ▸ h2)
        rw [mem_filter] at hi'
        refine ⟨i', hi'.1, Fin.lt_def.mpr (by omega), fun x hx => ⟨fun h' => ?_, fun h' => ?_⟩⟩
        · rw [h'] at hx; omega
        · rw [h'] at hx; omega
      · exact ⟨i, (hW.2 i hi0).mp (mem_insert_self _ _), hij, fun x _ => Iff.rfl⟩
    refine le_trans (bl_le ⟨?_, fun x hx => ?_⟩) (mv W i' j hi'j hi'W hjW)
    · rw [card_insert_of_notMem (fun h' => hjW (mem_of_mem_erase h')), card_erase_of_mem hi'W,
      ← cZ, hW.1]
      have := card_pos.mpr ⟨i', hi'W⟩
      omega
    · rw [mem_insert, mem_erase, Ne, hi' x hx, ← hW.2 x hx, mem_insert, mem_erase]
      constructor
      · intro h'
        by_cases h1 : x = j
        · exact Or.inl h1
        · exact Or.inr ⟨fun h2 => hi (h2 ▸ h'), Or.inr ⟨h1, h'⟩⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact hj
        · exact (h2.resolve_left h1).2

/-- A rearrangement of a subset extends to a rearrangement of the whole set. -/
lemma Cl.extend {Y Z W : Finset (Fin N)} (hYZ : Y ⊆ Z) (hW : Cl N₀ Y W) : ∃ W₀,
    Cl N₀ Z W₀ ∧ W ⊆ W₀ := by
  obtain ⟨I, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := W.filter fun i => i.val < N₀) (t :=
    univ.filter fun i : Fin N => i.val < N₀)
    (n := #(Z.filter fun i => i.val < N₀)) (filter_subset_filter _ (subset_univ _))
    (by rw [← hW.count le_rfl]; exact card_le_card (filter_subset_filter _ hYZ)) (card_le_card
      (filter_subset_filter _ (subset_univ _)))
  have hd : Disjoint I (Z.filter fun i => ¬ i.val < N₀) := by
    rw [disjoint_left]
    exact fun x hx hx' => (mem_filter.mp hx').2 (mem_filter.mp (h2 hx)).2
  refine ⟨I ∪ Z.filter fun i => ¬ i.val < N₀, ⟨?_, fun i hi => ?_⟩, fun x hx => ?_⟩
  · rw [card_union_of_disjoint hd, h3, card_filter_add_card_filter_not]
  · rw [mem_union, mem_filter]
    constructor
    · exact fun h' => Or.inr ⟨h', by omega⟩
    · rintro (h' | h')
      · exact absurd (mem_filter.mp (h2 h')).2 (by omega)
      · exact h'.1
  · rw [mem_union]
    by_cases hx0 : x.val < N₀
    · exact Or.inl (h1 (mem_filter.mpr ⟨hx, hx0⟩))
    · exact Or.inr (mem_filter.mpr ⟨hYZ ((hW.2 x (by omega)).mpr hx), hx0⟩)

/-- Points of the rest are traded for points of the front. -/
lemma trade (h : SI a) {S T : Finset (Fin m)} (hST : S ⊆ T) {W W₀ : Finset (Fin N)} (hW : W ⊆ W₀)
    (hc : #S + #W₀ = #T + #W) :
    a (J S W₀) ≤ a (J T W) := by
  refine h.dominate_J hST fun y => ?_
  have h1 : #(W₀.filter fun i => i.val < y) ≤ #(W.filter fun i => i.val < y) + #(W₀ \ W) := by
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_sdiff]
    by_cases hx' : x ∈ W
    · exact Or.inl ⟨hx', hx.2⟩
    · exact Or.inr ⟨hx.1, hx'⟩
  rw [card_sdiff_of_subset hW] at h1
  have := card_le_card hW
  omega

/-- `bl` in terms of both arguments: a smaller `S` with a larger `Z` is worse. -/
lemma bl_trade (h : SI a) {S T : Finset (Fin m)} (hST : S ⊆ T) {Y Z : Finset (Fin N)} (hYZ : Y ⊆ Z)
    (hc : #S + #Z = #T + #Y) :
    bl N₀ a S Z ≤ bl N₀ a T Y := by
  refine le_bl fun W hW => ?_
  obtain ⟨W₀, h1, h2⟩ := Cl.extend hYZ hW
  exact (bl_le h1).trans (trade h hST h2 (by rw [← h1.1, ← hW.1, hc]))

/-- **Blindness costs `N₀` points of the front.** -/
lemma le_bl_of_more (h : SI a) {S T : Finset (Fin m)} (hST : S ⊆ T) (hT : #T = #S + N₀) {Y Z :
    Finset (Fin N)} (hYZ : Y ⊆ Z)
    (hc : #S + #Z = #T + #Y) : a (J S Z) ≤ bl N₀ a T Y := by
  refine le_bl fun W hW => h.dominate_J hST fun y => ?_
  rcases le_total y N₀ with hy | hy
  · have h1 : #(Z.filter fun i => i.val < y) ≤ y := by
      refine (card_le_card (filter_subset_filter _ (subset_univ _))).trans ?_
      rw [Fin.card_filter_val_lt]
      exact min_le_right _ _
    omega
  · rw [← hW.count hy]
    have h1 : #(Z.filter fun i => i.val < y) ≤ #(Y.filter fun i => i.val < y) + #(Z \ Y) := by
      refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
      rw [mem_filter] at hx
      rw [mem_union, mem_filter, mem_sdiff]
      by_cases hx' : x ∈ Y
      · exact Or.inl ⟨hx', hx.2⟩
      · exact Or.inr ⟨hx.1, hx'⟩
    rw [card_sdiff_of_subset hYZ] at h1
    have := card_le_card hYZ
    omega

/-! ### The means -/

/-- The mean of `Z ↦ a(J S Z)` over the sets `Z` with `#S + #Z = r`. -/
noncomputable def dB (r : ℕ) (a : Finset (Fin (N + m)) → ℝ) (S : Finset (Fin m)) : ℝ :=
    Av (r - #S) fun Z => a (J S Z)

/-- The mean of the blind function `bl N₀ a S` over the sets `Z` with `#S + #Z = r`. -/
noncomputable def gB (N₀ r : ℕ) (a : Finset (Fin (N + m)) → ℝ) (S : Finset (Fin m)) : ℝ :=
    Av (r - #S) (bl N₀ a S)

variable {r : ℕ}

lemma dB_unit (h : Unit01 a) (hr : r ≤ N) : Unit01 (dB r a) := fun S => Av_mem (by omega) fun Z =>
    h _

lemma gB_unit (h : Unit01 a) (hr : r ≤ N) : Unit01 (gB N₀ r a) := fun S =>
    Av_mem (by omega) (bl_unit h S)

lemma card_le_m (S : Finset (Fin m)) : #S ≤ m := (card_le_univ S).trans (Fintype.card_fin m).le

/-- `gB` is shifted increasing. -/
theorem SI_gB (h : SI a) (hmr : m ≤ r) (hr : r ≤ N) : SI (gB N₀ r a) := by
  refine ⟨fun S T hST => ?_, fun S i j hij hj hi => ?_⟩
  · have h1 := card_le_card hST
    have h2 := card_le_m T
    exact Av_le_down (by omega) (by omega) fun Y Z hY hZ hYZ => bl_trade h hST hYZ (by omega)
  · have hc : #(insert i (S.erase j)) = #S := by
      rw [card_insert_of_notMem (fun h' => hi (mem_of_mem_erase h')), card_erase_of_mem hj]
      have := card_pos.mpr ⟨j, hj⟩
      omega
    unfold gB
    rw [hc]
    refine Av_mono fun Z _ => le_bl fun W hW => (bl_le hW).trans ?_
    refine h.dominate _ _ _ rfl fun x => ?_
    rw [count_J, count_J]
    refine Nat.add_le_add_right ?_ _
    refine card_le_card_of_injOn (fun x => if x = j then i else x) (fun y hy =>
      ?_) fun y hy z hz hyz => ?_
    · rw [mem_coe, mem_filter] at hy ⊢
      dsimp only
      split_ifs with h'
      · subst h'
        exact ⟨mem_insert_self _ _, lt_trans (Fin.lt_def.mp hij) hy.2⟩
      · exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨h', hy.1⟩), hy.2⟩
    · rw [mem_coe, mem_filter] at hy hz
      dsimp only at hyz
      split_ifs at hyz with h1 h2 h2
      · rw [h1, h2]
      · exact absurd (hyz ▸ hz.1) hi
      · exact absurd (hyz ▸ hy.1) hi
      · exact hyz

/-- `dB(S) ≤ gB(T)` if `S ⊆ T` and `T` has `N₀` more points. -/
theorem dB_le_gB (h : SI a) (hmr : m ≤ r) (hr : r ≤ N) {S T : Finset (Fin m)} (hST : S ⊆ T) (hT :
    #T = #S + N₀) : dB r a S ≤ gB N₀ r a T := by
  have h2 := card_le_m T
  exact Av_le_down (by omega) (by omega) fun Y Z hY hZ hYZ => le_bl_of_more h hST hT hYZ (by omega)

end UniformEMC
