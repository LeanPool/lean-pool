/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Properties of a minimal counterexample (Noel–Reed–Wu, §1.1)

`MinCex p S L k`: the complete multipartite graph `(p, S)` has exactly `k` parts, at most
`2k+1` vertices, every list has at least `k` colours, there is no acceptable colouring, and
Ohba's statement holds for every smaller vertex set.

* `MinCex.false_of_partial`: inequalities (1.1)–(1.3) — no partial acceptable colouring can be
  completed by minimality.
* `MinCex.no_common_colour`: Lemma 1.5.
* `MinCex.exists_colour_injection`: Proposition 1.7 / Corollary 1.8.
* `MinCex.card_cols_lt`: Corollary 1.9.
* `MinCex.disjoint_lists`: Corollary 1.10.
* `MinCex.card_eq`: Corollary 1.12.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- The set of all colours `C = ⋃_{v ∈ S} L(v)`. -/
def cols (S : Finset V) (L : V → Finset C) : Finset C := S.biUnion L

/-- `N_B(c)`: the vertices of `S` whose list contains `c`. -/
def nbhd (S : Finset V) (L : V → Finset C) (c : C) : Finset V := S.filter (fun v => c ∈ L v)

/-- The minimal-counterexample context. -/
structure MinCex (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ) : Prop where
  ih : OhbaBelow p #S C
  parts : numParts p S = k
  card_le : #S ≤ 2 * k + 1
  list_card : ∀ v ∈ S, k ≤ #(L v)
  not_col : ¬ Colourable p S L

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- (1.1)–(1.3): a nonempty acceptable partial colouring cannot leave a smaller instance of
Ohba's statement. -/
theorem false_of_partial (h : MinCex p S L k) {A : Finset V} (hA : A ⊆ S) (hAne : A.Nonempty)
    {g : V → C} (hg : IsAcceptable p A L g) (κ : ℕ)
    (h1 : #(S \ A) ≤ 2 * (k - κ) + 1) (h2 : numParts p (S \ A) ≤ k - κ)
    (h3 : ∀ v ∈ S \ A, k - κ ≤ #(L v \ A.image g)) : False := by
  have hlt : #(S \ A) < #S := card_lt_card (sdiff_ssubset hA hAne)
  obtain ⟨f', hf1, hf2⟩ := h.ih (S \ A) (fun v => L v \ A.image g) (k - κ) hlt h2 h1 h3
  apply h.not_col
  refine ⟨fun v => if v ∈ A then g v else f' v, ?_, ?_⟩
  · intro v hv
    by_cases hvA : v ∈ A
    · simp only [hvA, ite_true]
      exact hg.1 v hvA
    · simp only [hvA, ite_false]
      exact (mem_sdiff.1 (hf1 v (mem_sdiff.2 ⟨hv, hvA⟩))).1
  · intro u hu v hv hp
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> simp only [huA, hvA, ite_true, ite_false]
    · exact hg.2 u huA v hvA hp
    · intro he
      apply (mem_sdiff.1 (hf1 v (mem_sdiff.2 ⟨hv, hvA⟩))).2
      rw [← he]
      exact mem_image_of_mem g huA
    · intro he
      apply (mem_sdiff.1 (hf1 u (mem_sdiff.2 ⟨hu, huA⟩))).2
      rw [he]
      exact mem_image_of_mem g hvA
    · exact hf2 u (mem_sdiff.2 ⟨hu, huA⟩) v (mem_sdiff.2 ⟨hv, hvA⟩) hp

omit [DecidableEq V] in
theorem numParts_mono {S T : Finset V} (h : S ⊆ T) : numParts p S ≤ numParts p T := by
  classical
  exact card_le_card (image_subset_image h)

omit [DecidableEq C] [DecidableEq V] in
theorem nonempty [Nonempty C] (h : MinCex p S L k) : S.Nonempty := by
  classical
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact absurd ⟨fun _ => Classical.arbitrary C, by simp [hS], by simp [hS]⟩ h.not_col
  · exact hS

omit [DecidableEq C] [DecidableEq V] in
theorem k_pos [Nonempty C] (h : MinCex p S L k) : 0 < k := by
  classical
  obtain ⟨v, hv⟩ := h.nonempty
  rw [← h.parts]
  exact card_pos.2 ⟨p v, mem_image_of_mem p hv⟩

omit [DecidableEq C] in
/-- Removing a part (or a subset meeting only one part, and the whole of it) drops the number
of parts by one. -/
theorem numParts_sdiff_part (h : MinCex p S L k) {A : Finset V} {u : V} (hu : u ∈ S)
    (hA : ∀ v ∈ S, p v = p u → v ∈ A) : numParts p (S \ A) ≤ k - 1 := by
  classical
  have hsub : (S \ A).image p ⊆ (S.image p).erase (p u) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    rw [mem_sdiff] at hv
    exact mem_erase.2 ⟨fun hpv => hv.2 (hA v hv.1 hpv), mem_image_of_mem p hv.1⟩
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_image_of_mem p hu)] at h2
  have hp := h.parts
  unfold numParts at hp ⊢
  omega

omit [DecidableEq V] in
/-- Lists lose at most one colour when a single colour is used. -/
theorem card_sdiff_image_const {A : Finset V} {c : C} (l : Finset C) :
    #l - 1 ≤ #(l \ A.image (fun _ => c)) := by
  classical
  have h1 : #(A.image (fun _ : V => c)) ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨_, -, rfl⟩ := mem_image.1 ha
    obtain ⟨_, -, rfl⟩ := mem_image.1 hb
    rfl
  have := le_card_sdiff (A.image (fun _ : V => c)) l
  omega

omit [DecidableEq C] [DecidableEq V] in
/-- **Lemma 1.5.** A part with at least two vertices has no colour common to all its lists. -/
theorem no_common_colour [Nonempty C] (h : MinCex p S L k) {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (huw : u ≠ w) (hp : p u = p w) (c : C) : ∃ v ∈ S, p v = p u ∧ c ∉ L v := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  set A := S.filter (fun v => p v = p u) with hAdef
  have hAS : A ⊆ S := filter_subset _ _
  have huA : u ∈ A := mem_filter.2 ⟨hu, rfl⟩
  have hwA : w ∈ A := mem_filter.2 ⟨hw, hp.symm⟩
  have hA2 : 2 ≤ #A := by
    have hsub : ({u, w} : Finset V) ⊆ A := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact huA
      · rw [mem_singleton.1 hx]; exact hwA
    have := card_le_card hsub
    rwa [card_pair huw] at this
  have hk := h.k_pos
  apply h.false_of_partial hAS ⟨u, huA⟩ (g := fun _ => c) ?_ 1 ?_ ?_ ?_
  · refine ⟨fun v hv => hcon v (mem_filter.1 hv).1 (mem_filter.1 hv).2, ?_⟩
    intro a ha b hb hab
    exact absurd ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) hab
  · rw [card_sdiff_of_subset hAS]
    have := h.card_le
    omega
  · exact h.numParts_sdiff_part hu (fun v hv hpv => mem_filter.2 ⟨hv, hpv⟩)
  · intro v hv
    have := card_sdiff_image_const (A := A) (c := c) (L v)
    have := h.list_card v (mem_sdiff.1 hv).1
    omega

omit [DecidableEq C] [DecidableEq V] in
/-- Two vertices forming a whole part have disjoint lists (Lemma 1.5 for parts of size two). -/
theorem disjoint_of_part_pair [Nonempty C] (h : MinCex p S L k) {u w : V} (hu : u ∈ S)
    (hw : w ∈ S) (huw : u ≠ w) (hp : p u = p w)
    (hpart : ∀ v ∈ S, p v = p u → v = u ∨ v = w) : Disjoint (L u) (L w) := by
  classical
  rw [disjoint_left]
  intro c hcu hcw
  obtain ⟨v, hv, hpv, hc⟩ := h.no_common_colour hu hw huw hp c
  rcases hpart v hv hpv with rfl | rfl
  · exact hc hcu
  · exact hc hcw

omit [DecidableEq V] in
theorem mem_nbhd {c : C} {v : V} : v ∈ nbhd S L c ↔ v ∈ S ∧ c ∈ L v := mem_filter

omit [DecidableEq V] in
theorem mem_cols {c : C} : c ∈ cols S L ↔ ∃ v ∈ S, c ∈ L v := mem_biUnion

omit [DecidableEq V] in
/-- **Proposition 1.7 / Corollary 1.8.** There is an injection `h : C → V(G)` with
`c ∈ L(h c)`. -/
theorem exists_colour_injection [Nonempty C] (h : MinCex p S L k) :
    ∃ hc : C → V, Set.InjOn hc (cols S L) ∧ ∀ c ∈ cols S L, hc c ∈ S ∧ c ∈ L (hc c) := by
  classical
  obtain ⟨v₀, hv₀⟩ := h.nonempty
  have : Nonempty V := ⟨v₀⟩
  suffices hall : ∀ T ⊆ cols S L, #T ≤ #(T.biUnion (nbhd S L)) by
    obtain ⟨f, hf, hft⟩ := exists_injOn_of_hall (cols S L) (nbhd S L) hall
    exact ⟨f, hf, fun c hc => mem_nbhd.1 (hft c hc)⟩
  by_contra hbad
  simp only [not_forall, not_le] at hbad
  -- a Hall violator of minimum size
  have hex : ∃ n, ∃ T ⊆ cols S L, #T = n ∧ #(T.biUnion (nbhd S L)) < #T := by
    obtain ⟨T, hT, hlt⟩ := hbad
    exact ⟨#T, T, hT, rfl, hlt⟩
  obtain ⟨T, hT, hTn, hTlt⟩ := Nat.find_spec hex
  have hmin : ∀ T' ⊆ cols S L, #T' < #T → #T' ≤ #(T'.biUnion (nbhd S L)) := by
    intro T' hT' hlt
    by_contra hcon
    exact Nat.find_min hex (hTn ▸ hlt) ⟨T', hT', rfl, not_le.1 hcon⟩
  obtain ⟨c, hcT⟩ : T.Nonempty := card_pos.1 (by omega)
  set S0 := T.erase c with hS0
  have hS0T : S0 ⊆ T := erase_subset c T
  have hcardS0 : #S0 = #T - 1 := card_erase_of_mem hcT
  obtain ⟨m, hm, hmN⟩ := exists_injOn_of_hall S0 (nbhd S L) (fun T' hT' =>
    hmin T' (hT'.trans (hS0T.trans hT)) (lt_of_le_of_lt (card_le_card hT') (by omega)))
  set A := S0.biUnion (nbhd S L) with hAdef
  have hAT : A ⊆ T.biUnion (nbhd S L) := biUnion_subset_biUnion_of_subset_left _ hS0T
  have hA1 : #S0 ≤ #A := hmin S0 (hS0T.trans hT) (by omega)
  have hcN : (nbhd S L c).Nonempty := by
    obtain ⟨v, hv, hcv⟩ := mem_cols.1 (hT hcT)
    exact ⟨v, mem_nbhd.2 ⟨hv, hcv⟩⟩
  have hTN : 1 ≤ #(T.biUnion (nbhd S L)) := by
    obtain ⟨v, hv⟩ := hcN
    exact card_pos.2 ⟨v, mem_biUnion.2 ⟨c, hcT, hv⟩⟩
  have hAeq : #A = #S0 := by
    have := card_le_card hAT
    omega
  -- `m` maps `S0` onto `A`
  have himg_sub : S0.image m ⊆ A := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact mem_biUnion.2 ⟨x, hx, hmN x hx⟩
  have himg : S0.image m = A := eq_of_subset_of_card_le himg_sub (by
    rw [card_image_of_injOn hm]; omega)
  have hsurj : ∀ v ∈ A, ∃ x ∈ (S0 : Set C), m x = v := by
    intro v hv
    rw [← himg] at hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact ⟨x, hx, rfl⟩
  set g := Function.invFunOn m (S0 : Set C) with hgdef
  have hgS0 : ∀ v ∈ A, g v ∈ S0 := fun v hv => Function.invFunOn_mem (hsurj v hv)
  have hgm : ∀ v ∈ A, m (g v) = v := fun v hv => Function.invFunOn_eq (hsurj v hv)
  have hAS : A ⊆ S := by
    intro v hv
    obtain ⟨x, -, hx⟩ := mem_biUnion.1 hv
    exact (mem_nbhd.1 hx).1
  have hAne : A.Nonempty := card_pos.1 (by omega)
  apply h.false_of_partial hAS hAne (g := g) ?_ 0 ?_ ?_ ?_
  · apply isAcceptable_of_injOn
    · intro u hu v hv huv
      rw [← hgm u hu, ← hgm v hv, huv]
    · intro v hv
      have := (mem_nbhd.1 (hmN (g v) (hgS0 v hv))).2
      rwa [hgm v hv] at this
  · have := card_le_card (sdiff_subset (s := S) (t := A))
    have := h.card_le
    simp only [Nat.sub_zero]
    omega
  · rw [Nat.sub_zero, ← h.parts]
    exact numParts_mono sdiff_subset
  · intro v hv
    rw [Nat.sub_zero]
    refine (h.list_card v (mem_sdiff.1 hv).1).trans (card_le_card ?_)
    intro x hx
    refine mem_sdiff.2 ⟨hx, fun hxi => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hxi
    exact (mem_sdiff.1 hv).2 (mem_biUnion.2 ⟨g u, hgS0 u hu, mem_nbhd.2 ⟨(mem_sdiff.1 hv).1, hx⟩⟩)

omit [DecidableEq V] in
/-- **Corollary 1.9.** `|C| < |V(G)|`. -/
theorem card_cols_lt [Nonempty C] (h : MinCex p S L k) : #(cols S L) < #S := by
  classical
  obtain ⟨hc, hinj, hmem⟩ := h.exists_colour_injection
  by_contra hle
  rw [not_lt] at hle
  have hsub : (cols S L).image hc ⊆ S := by
    intro v hv
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hv
    exact (hmem c hc').1
  have himg : (cols S L).image hc = S :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj]; exact hle)
  have hsurj : ∀ v ∈ S, ∃ c ∈ (cols S L : Set C), hc c = v := by
    intro v hv
    rw [← himg] at hv
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hv
    exact ⟨c, hc', rfl⟩
  apply h.not_col
  refine ⟨Function.invFunOn hc (cols S L : Set C), isAcceptable_of_injOn ?_ ?_⟩
  · intro u hu v hv huv
    rw [← Function.invFunOn_eq (hsurj u hu), ← Function.invFunOn_eq (hsurj v hv), huv]
  · intro v hv
    have h1 := (hmem _ (Function.invFunOn_mem (hsurj v hv))).2
    rwa [Function.invFunOn_eq (hsurj v hv)] at h1

omit [DecidableEq V] in
/-- **Corollary 1.10.** Two disjoint lists cover all colours, and there are `2k` colours. -/
theorem disjoint_lists [Nonempty C] (h : MinCex p S L k) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hd : Disjoint (L u) (L v)) : L u ∪ L v = cols S L ∧ #(cols S L) = 2 * k := by
  classical
  have hsub : L u ∪ L v ⊆ cols S L :=
    union_subset (subset_biUnion_of_mem L hu) (subset_biUnion_of_mem L hv)
  have hcu : #(L u ∪ L v) = #(L u) + #(L v) := card_union_of_disjoint hd
  have h1 := h.list_card u hu
  have h2 := h.list_card v hv
  have h3 := card_le_card hsub
  have h4 := h.card_cols_lt
  have h5 := h.card_le
  refine ⟨eq_of_subset_of_card_le hsub (by omega), by omega⟩

omit [DecidableEq C] [DecidableEq V] in
/-- At most one part: everything is colourable. -/
theorem two_le_k [Nonempty C] (h : MinCex p S L k) : 2 ≤ k := by
  classical
  by_contra hk
  have hk1 : k = 1 := by have := h.k_pos; omega
  apply h.not_col
  have hne : ∀ v ∈ S, (L v).Nonempty := fun v hv =>
    card_pos.1 (lt_of_lt_of_le (by omega) (h.list_card v hv))
  refine ⟨fun v => if hv : v ∈ S then (hne v hv).choose else Classical.arbitrary C, ?_, ?_⟩
  · intro v hv
    simp only [hv, dite_true]
    exact (hne v hv).choose_spec
  · intro u hu v hv hp
    exfalso
    apply hp
    have hp1 : numParts p S ≤ 1 := by rw [h.parts]; omega
    exact card_le_one.1 hp1 _ (mem_image_of_mem p hu) _ (mem_image_of_mem p hv)

omit [DecidableEq C] [DecidableEq V] in
/-- **Corollary 1.12.** `|V(G)| = 2k + 1`. -/
theorem card_eq [Nonempty C] (h : MinCex p S L k) : #S = 2 * k + 1 := by
  classical
  have hk2 := h.two_le_k
  -- the part of `u`
  let P : V → Finset V := fun u => S.filter (fun v => p v = p u)
  have hPmem : ∀ u ∈ S, u ∈ P u := fun u hu => mem_filter.2 ⟨hu, rfl⟩
  by_cases h2 : ∃ u ∈ S, #(P u) = 2
  · obtain ⟨u, hu, hP2⟩ := h2
    obtain ⟨a, b, hab, hPab⟩ := card_eq_two.1 hP2
    have ha : a ∈ P u := by rw [hPab]; simp
    have hb : b ∈ P u := by rw [hPab]; simp
    have hpa := (mem_filter.1 ha).2
    have hpb := (mem_filter.1 hb).2
    have hd := h.disjoint_of_part_pair (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab
      (hpa.trans hpb.symm) (by
        intro v hv hpv
        have : v ∈ P u := mem_filter.2 ⟨hv, hpv.trans hpa⟩
        rw [hPab] at this
        simpa using this)
    have := (h.disjoint_lists (mem_filter.1 ha).1 (mem_filter.1 hb).1 hd).2
    have := h.card_cols_lt
    have := h.card_le
    omega
  · simp only [not_exists, not_and] at h2
    by_cases h1 : ∃ u ∈ S, #(P u) = 1
    · obtain ⟨u, hu, hP1⟩ := h1
      by_contra hne
      have hle : #S ≤ 2 * k := by have := h.card_le; omega
      have hPu : ∀ v ∈ S, p v = p u → v = u := by
        intro v hv hpv
        have hvP : v ∈ P u := mem_filter.2 ⟨hv, hpv⟩
        obtain ⟨a, ha⟩ := card_eq_one.1 hP1
        rw [ha] at hvP
        have huP := hPmem u hu
        rw [ha] at huP
        rw [mem_singleton.1 hvP, mem_singleton.1 huP]
      obtain ⟨c, hc⟩ : (L u).Nonempty :=
        card_pos.1 (lt_of_lt_of_le (by omega) (h.list_card u hu))
      apply h.false_of_partial (A := {u}) (singleton_subset_iff.2 hu) (singleton_nonempty u)
        (g := fun _ => c) ?_ 1 ?_ ?_ ?_
      · refine ⟨fun v hv => by rw [mem_singleton.1 hv]; exact hc, ?_⟩
        intro a ha b hb hab
        rw [mem_singleton.1 ha, mem_singleton.1 hb] at hab
        exact absurd rfl hab
      · rw [card_sdiff_of_subset (singleton_subset_iff.2 hu), card_singleton]
        omega
      · exact h.numParts_sdiff_part hu (fun v hv hpv => mem_singleton.2 (hPu v hv hpv))
      · intro v hv
        have := card_sdiff_image_const (A := {u}) (c := c) (L v)
        have := h.list_card v (mem_sdiff.1 hv).1
        omega
    · -- every part has at least three vertices: `3k ≤ 2k+1`, impossible for `k ≥ 2`
      simp only [not_exists, not_and] at h1
      exfalso
      have h3 : ∀ i ∈ S.image p, 3 ≤ #{a ∈ S | p a = i} := by
        intro i hi
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
        have hpos : 0 < #(P u) := card_pos.2 ⟨u, hPmem u hu⟩
        have := h1 u hu
        have := h2 u hu
        change 3 ≤ #(P u)
        omega
      have hsum := card_eq_sum_card_image p S
      have hge : (S.image p).card * 3 ≤ ∑ i ∈ S.image p, #{a ∈ S | p a = i} := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum h3
      have hp := h.parts
      unfold numParts at hp
      have := h.card_le
      omega

end MinCex

end OhbaNRW
