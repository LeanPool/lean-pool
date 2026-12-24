/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.NearAcceptable
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Constructing near-acceptable colourings (Noel–Reed–Wu, §3)

* `nearAcc_of_phases`: an acceptable partial colouring `g` of `V₁` avoiding `F`, a colouring of
  `W ⊆ S \ V₁` by colours of `F` (proper, acceptable), and room in `F \ c₂(W)` for the rest give a
  near-acceptable colouring (phase 3: the rest is mapped injectively into `F \ c₂(W)`).
* `Ph1.improve`: recolouring step of phase 1 (statements (i), (ii) of the paper).
* `MinCex.exists_nearAcc_of_frequent` (**Lemma 3.1**): `k` frequent colours give a
  near-acceptable colouring.
* `MinCex.card_frequent_lt`: fewer than `k` colours are frequent (Lemmas 2.3 and 3.1).

Phase 2 is formalised with an extremal choice instead of the paper's ordered greedy procedure:
a set `I` of parts with residue of size at least two, coloured injectively by colours of `F`
available on the whole residue, maximising the number of vertices coloured. Two exchange
arguments (adding a part, or swapping a part for one with a larger residue) replace the
ordering; the counting of the paper then forces `I = ∅` (see `BLUEPRINT.md`).
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- A bounded natural-valued objective attains its maximum on a nonempty predicate. -/
theorem exists_max_of_bounded {α : Type*} (P : α → Prop) (w : α → ℕ) (B : ℕ)
    (hB : ∀ a, P a → w a ≤ B) (hne : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → w b ≤ w a := by
  classical
  let W := (range (B + 1)).filter (fun n => ∃ a, P a ∧ w a = n)
  obtain ⟨a0, ha0⟩ := hne
  have hW : W.Nonempty :=
    ⟨w a0, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hB a0 ha0)), a0, ha0, rfl⟩⟩
  obtain ⟨n, hn, hmax⟩ := W.exists_max_image id hW
  obtain ⟨-, a, ha, rfl⟩ := mem_filter.1 hn
  exact ⟨a, ha, fun b hb =>
    hmax (w b) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hB b hb)), b, hb, rfl⟩)⟩

theorem injOn_update_insert {c : ℕ → C} {I : Finset ℕ} {q : ℕ} {u : C}
    (hc : Set.InjOn c I) (hq : q ∉ I) (hu : u ∉ I.image c) :
    Set.InjOn (Function.update c q u) ↑(insert q I) := by
  intro a ha b hb hab
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  have hne : ∀ x ∈ I, x ≠ q := fun x hx => ne_of_mem_of_not_mem hx hq
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne (hne b hb)] at hab
    exact absurd (mem_image.2 ⟨b, hb, hab.symm⟩) hu
  · rw [hb, Function.update_self, Function.update_of_ne (hne a ha)] at hab
    exact absurd (mem_image.2 ⟨a, ha, hab⟩) hu
  · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] at hab
    exact hc ha hb hab

/-- Phase-1 data: an acceptable partial colouring of `V₁ ⊆ S` using no colour of `F`. -/
def Ph1 (p : V → ℕ) (S : Finset V) (L : V → Finset C) (F : Finset C) (V1 : Finset V)
    (g : V → C) : Prop :=
  V1 ⊆ S ∧ (∀ v ∈ V1, g v ∈ L v ∧ g v ∉ F) ∧ ∀ u ∈ V1, ∀ v ∈ V1, p u ≠ p v → g u ≠ g v

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- The recolouring step of phase 1: colour `W` (inside one part `q`, outside `V₁`) by `c`, and
uncolour the vertices of other parts coloured `c`. -/
theorem Ph1.improve {F : Finset C} {V1 : Finset V} {g : V → C} (h1 : Ph1 p S L F V1 g) {q : ℕ}
    {c : C} (hcF : c ∉ F) {W : Finset V} (hWS : W ⊆ S)
    (hW : ∀ w ∈ W, p w = q ∧ w ∉ V1 ∧ c ∈ L w) :
    Ph1 p S L F ((V1 \ V1.filter (fun v => g v = c ∧ p v ≠ q)) ∪ W)
        (fun v => if v ∈ W then c else g v) ∧
      #((V1 \ V1.filter (fun v => g v = c ∧ p v ≠ q)) ∪ W) +
        #(V1.filter (fun v => g v = c ∧ p v ≠ q)) = #V1 + #W := by
  obtain ⟨hS, hg, hgp⟩ := h1
  set D := V1.filter (fun v => g v = c ∧ p v ≠ q) with hDdef
  have hDV : D ⊆ V1 := filter_subset _ _
  have hdisj : Disjoint (V1 \ D) W :=
    disjoint_left.2 (fun v hv hvW => (hW v hvW).2.1 (mem_sdiff.1 hv).1)
  refine ⟨⟨union_subset (sdiff_subset.trans hS) hWS, ?_, ?_⟩, ?_⟩
  · intro v hv
    by_cases hvW : v ∈ W
    · simp only [hvW, ite_true]
      exact ⟨(hW v hvW).2.2, hcF⟩
    · simp only [hvW, ite_false]
      exact hg v (mem_sdiff.1 ((mem_union.1 hv).resolve_right hvW)).1
  · intro u hu v hv hp
    by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W <;> simp only [huW, hvW, ite_true, ite_false]
    · exact absurd ((hW u huW).1.trans (hW v hvW).1.symm) hp
    · obtain ⟨hvV, hvD⟩ := mem_sdiff.1 ((mem_union.1 hv).resolve_right hvW)
      intro he
      exact hvD (mem_filter.2 ⟨hvV, he.symm, fun h => hp ((hW u huW).1.trans h.symm)⟩)
    · obtain ⟨huV, huD⟩ := mem_sdiff.1 ((mem_union.1 hu).resolve_right huW)
      intro he
      exact huD (mem_filter.2 ⟨huV, he, fun h => hp (h.trans (hW v hvW).1.symm)⟩)
    · obtain ⟨huV, -⟩ := mem_sdiff.1 ((mem_union.1 hu).resolve_right huW)
      obtain ⟨hvV, -⟩ := mem_sdiff.1 ((mem_union.1 hv).resolve_right hvW)
      exact hgp u huV v hvV hp
  · rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hDV]
    have := card_le_card hDV
    omega

/-- **Phase 3.** Assembling a near-acceptable colouring. -/
theorem nearAcc_of_phases [Nonempty C] {F : Finset C} (hF : F ⊆ cols S L)
    (hfreq : ∀ c ∈ F, IsFrequent p S L k c) {V1 : Finset V} {g : V → C}
    (h1 : Ph1 p S L F V1 g) {W : Finset V} (hW : W ⊆ S \ V1) {c2 : V → C}
    (hc2 : ∀ w ∈ W, c2 w ∈ F ∧ c2 w ∈ L w)
    (hc2p : ∀ u ∈ W, ∀ v ∈ W, p u ≠ p v → c2 u ≠ c2 v)
    (hcard : #((S \ V1) \ W) ≤ #(F \ W.image c2)) : ∃ f : V → C, IsNearAcc p S L k f := by
  obtain ⟨hV1S, hg, hgp⟩ := h1
  obtain ⟨φ, hφinj, hφU⟩ := exists_injOn_of_card_le_lists (S := (S \ V1) \ W)
    (L := fun _ => F \ W.image c2) (fun _ _ => hcard)
  set f : V → C := fun v => if v ∈ V1 then g v else if v ∈ W then c2 v else φ v with hfdef
  have hWV1 : ∀ w ∈ W, w ∉ V1 := fun w hw => (mem_sdiff.1 (hW hw)).2
  have hA : ∀ v ∈ V1, f v = g v := fun v hv => by simp [f, hv]
  have hB : ∀ v ∈ W, f v = c2 v := fun v hv => by simp [f, hv, hWV1 v hv]
  have hmem3 : ∀ v ∈ S, v ∉ V1 → v ∉ W → v ∈ (S \ V1) \ W := fun v hv h1 h2 =>
    mem_sdiff.2 ⟨mem_sdiff.2 ⟨hv, h1⟩, h2⟩
  have hC : ∀ v ∈ S, v ∉ V1 → v ∉ W → f v = φ v ∧ φ v ∈ F ∧ φ v ∉ W.image c2 := by
    intro v hv h1 h2
    have := hφU v (hmem3 v hv h1 h2)
    exact ⟨by simp [f, h1, h2], (mem_sdiff.1 this).1, (mem_sdiff.1 this).2⟩
  have hWimg : ∀ w ∈ W, c2 w ∈ W.image c2 := fun w hw => mem_image_of_mem c2 hw
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u hu v hv hp
    by_cases hu1 : u ∈ V1
    · rw [hA u hu1]
      by_cases hv1 : v ∈ V1
      · rw [hA v hv1]
        exact hgp u hu1 v hv1 hp
      · by_cases hvW : v ∈ W
        · rw [hB v hvW]
          intro he
          exact (hg u hu1).2 (by rw [he]; exact (hc2 v hvW).1)
        · rw [(hC v hv hv1 hvW).1]
          intro he
          exact (hg u hu1).2 (by rw [he]; exact (hC v hv hv1 hvW).2.1)
    · by_cases huW : u ∈ W
      · rw [hB u huW]
        by_cases hv1 : v ∈ V1
        · rw [hA v hv1]
          intro he
          exact (hg v hv1).2 (by rw [← he]; exact (hc2 u huW).1)
        · by_cases hvW : v ∈ W
          · rw [hB v hvW]
            exact hc2p u huW v hvW hp
          · rw [(hC v hv hv1 hvW).1]
            intro he
            exact (hC v hv hv1 hvW).2.2 (by rw [← he]; exact hWimg u huW)
      · rw [(hC u hu hu1 huW).1]
        by_cases hv1 : v ∈ V1
        · rw [hA v hv1]
          intro he
          exact (hg v hv1).2 (by rw [← he]; exact (hC u hu hu1 huW).2.1)
        · by_cases hvW : v ∈ W
          · rw [hB v hvW]
            intro he
            exact (hC u hu hu1 huW).2.2 (by rw [he]; exact hWimg v hvW)
          · rw [(hC v hv hv1 hvW).1]
            intro he
            apply hp
            rw [hφinj (mem_coe.2 (hmem3 u hu hu1 huW)) (mem_coe.2 (hmem3 v hv hv1 hvW)) he]
  · intro v hv
    by_cases hv1 : v ∈ V1
    · rw [hA v hv1]
      exact subset_biUnion_of_mem L hv (hg v hv1).1
    · by_cases hvW : v ∈ W
      · rw [hB v hvW]
        exact hF (hc2 v hvW).1
      · rw [(hC v hv hv1 hvW).1]
        exact hF (hC v hv hv1 hvW).2.1
  · intro v hv
    by_cases hv1 : v ∈ V1
    · left
      rw [hA v hv1]
      exact (hg v hv1).1
    · by_cases hvW : v ∈ W
      · left
        rw [hB v hvW]
        exact (hc2 v hvW).2
      · right
        obtain ⟨hfv, hφF, hφW⟩ := hC v hv hv1 hvW
        refine ⟨by rw [hfv]; exact hfreq _ hφF, ?_⟩
        apply eq_singleton_iff_unique_mem.2 ⟨mem_cls.2 ⟨hv, rfl⟩, ?_⟩
        intro w hw
        obtain ⟨hwS, hwf⟩ := mem_cls.1 hw
        rw [hfv] at hwf
        by_cases hw1 : w ∈ V1
        · rw [hA w hw1] at hwf
          exact ((hg w hw1).2 (by rw [hwf]; exact hφF)).elim
        · by_cases hwW : w ∈ W
          · rw [hB w hwW] at hwf
            exact (hφW (by rw [← hwf]; exact hWimg w hwW)).elim
          · rw [(hC w hwS hw1 hwW).1] at hwf
            exact hφinj (mem_coe.2 (hmem3 w hwS hw1 hwW)) (mem_coe.2 (hmem3 v hv hv1 hvW)) hwf

namespace MinCex

/-- A maximal first phase bounds recolourings and meets every two-vertex part. -/
private theorem choose_first_phase [Nonempty C] (h : MinCex p S L k) {F : Finset C}
    (hF : F ⊆ cols S L) (hFcard : #F = k) (hfreq : ∀ c ∈ F, IsFrequent p S L k c)
    (hno : ¬ ∃ f : V → C, IsNearAcc p S L k f) :
    ∃ (V1 : Finset V) (g : V → C), Ph1 p S L F V1 g ∧
      (∀ (q : ℕ) (c : C), c ∉ F →
        ∀ W ⊆ S, (∀ w ∈ W, p w = q ∧ w ∉ V1 ∧ c ∈ L w) →
          #W ≤ #(V1.filter (fun v => g v = c ∧ p v ≠ q))) ∧
      (∀ q : ℕ, #(S.filter (fun v => p v = q)) = 2 → ∃ v ∈ V1, p v = q) := by
  have hS := h.card_eq
  have hk2 := h.two_le_k
  have hparts := h.parts
  have hnp : ∀ V1 ⊆ S, numParts p V1 ≤ k := fun V1 hV => hparts ▸ numParts_mono (p := p) hV
  /- Phase 1: maximise `(|V₁|, #parts met)` lexicographically. -/
  obtain ⟨⟨V1, g⟩, h1, hmax1⟩ := exists_max_of_bounded
    (fun a : Finset V × (V → C) => Ph1 p S L F a.1 a.2)
    (fun a => #a.1 * (k + 1) + numParts p a.1) (#S * (k + 1) + k)
    (fun a ha => by
      have := Nat.mul_le_mul_right (k + 1) (card_le_card ha.1)
      have := hnp a.1 ha.1
      omega)
    ⟨(∅, fun _ => Classical.arbitrary C), by simp [Ph1]⟩
  have h1 : Ph1 p S L F V1 g := h1
  have hV1S : V1 ⊆ S := h1.1
  -- (i) and (ii): a colour outside `F` available on `W ⊆` part `q` is used at least `|W|` times
  -- outside the part `q`
  have hM1 : ∀ (q : ℕ) (c : C), c ∉ F → ∀ W ⊆ S, (∀ w ∈ W, p w = q ∧ w ∉ V1 ∧ c ∈ L w) →
      #W ≤ #(V1.filter (fun v => g v = c ∧ p v ≠ q)) := by
    intro q c hcF W hWS hW
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨h1', hcard⟩ := h1.improve hcF hWS hW
    have hw := hmax1 (_, _) h1'
    dsimp only at hw
    have hnpV := hnp V1 hV1S
    have hle : #V1 + 1 ≤ #((V1 \ V1.filter (fun v => g v = c ∧ p v ≠ q)) ∪ W) := by omega
    have hmul := Nat.mul_le_mul_right (k + 1) hle
    rw [add_mul, one_mul] at hmul
    omega
  /- Claim 3.2: every part of size two meets `V₁`. -/
  have hclaim : ∀ q : ℕ, #(S.filter (fun v => p v = q)) = 2 → ∃ v ∈ V1, p v = q := by
    intro q hq2
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    obtain ⟨u, w, huw, hpart⟩ := card_eq_two.1 hq2
    have hu : u ∈ S.filter (fun v => p v = q) := by rw [hpart]; simp
    have hw : w ∈ S.filter (fun v => p v = q) := by rw [hpart]; simp
    obtain ⟨huS, hpu⟩ := mem_filter.1 hu
    obtain ⟨hwS, hpw⟩ := mem_filter.1 hw
    have hd := h.disjoint_of_part_pair huS hwS huw (hpu.trans hpw.symm) (by
      intro v hv hpv
      have : v ∈ S.filter (fun v => p v = q) := mem_filter.2 ⟨hv, hpv.trans hpu⟩
      rw [hpart] at this
      simpa using this)
    obtain ⟨hunion, hcols2k⟩ := h.disjoint_lists huS hwS hd
    have huV : u ∉ V1 := fun hv => hnone u hv hpu
    have hwV : w ∉ V1 := fun hv => hnone w hv hpw
    -- every colour outside `F` is used on `V₁`
    have hused : cols S L \ F ⊆ V1.image g := by
      intro c hc
      obtain ⟨hcC, hcF⟩ := mem_sdiff.1 hc
      by_contra hcu
      have hD : V1.filter (fun v => g v = c ∧ p v ≠ q) = ∅ :=
        filter_eq_empty_iff.2 (fun v hv hvc => hcu (mem_image.2 ⟨v, hv, hvc.1⟩))
      rw [← hunion, mem_union] at hcC
      rcases hcC with hcu' | hcw'
      · have := hM1 q c hcF {u} (singleton_subset_iff.2 huS) (by
          intro x hx
          rw [mem_singleton.1 hx]
          exact ⟨hpu, huV, hcu'⟩)
        rw [hD, card_singleton, card_empty] at this
        omega
      · have := hM1 q c hcF {w} (singleton_subset_iff.2 hwS) (by
          intro x hx
          rw [mem_singleton.1 hx]
          exact ⟨hpw, hwV, hcw'⟩)
        rw [hD, card_singleton, card_empty] at this
        omega
    have hcFcard : #(cols S L \ F) = k := by rw [card_sdiff_of_subset hF]; omega
    have hk1 := card_le_card hused
    have hk2' : #(V1.image g) ≤ #V1 := card_image_le
    -- if `|V₁| ≥ k+1`, phase 3 alone gives a near-acceptable colouring
    have hV1eq : #V1 = k := by
      by_contra hne
      apply hno
      apply nearAcc_of_phases hF hfreq h1 (W := ∅) (empty_subset _) (c2 := g) (by simp)
        (by simp)
      simp only [sdiff_empty, image_empty]
      rw [card_sdiff_of_subset hV1S]
      omega
    have himg : #(V1.image g) = #V1 := le_antisymm hk2' (by omega)
    have hginj : Set.InjOn g V1 := card_image_iff.1 himg
    -- two vertices of `V₁` in a common part
    have hqimg : q ∈ S.image p := mem_image.2 ⟨u, huS, hpu⟩
    have hnpV1 : #(V1.image p) < #V1 := by
      have hsub : V1.image p ⊆ (S.image p).erase q := by
        intro i hi
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
        exact mem_erase.2 ⟨hnone v hv, mem_image_of_mem p (hV1S hv)⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hqimg] at this
      unfold numParts at hparts
      omega
    obtain ⟨x, hx, y, hy, hxy, hpxy⟩ := exists_ne_map_eq_of_card_image_lt hnpV1
    have hgxF := (h1.2.1 x hx).2
    have hgx : g x ∈ cols S L := subset_biUnion_of_mem L (hV1S hx) (h1.2.1 x hx).1
    obtain ⟨z, hzS, hpz, hzV, hz⟩ : ∃ z ∈ S, p z = q ∧ z ∉ V1 ∧ g x ∈ L z := by
      rw [← hunion, mem_union] at hgx
      rcases hgx with h' | h'
      · exact ⟨u, huS, hpu, huV, h'⟩
      · exact ⟨w, hwS, hpw, hwV, h'⟩
    obtain ⟨h1', hcard'⟩ := h1.improve (q := q) hgxF (W := {z}) (singleton_subset_iff.2 hzS)
      (by intro t ht; rw [mem_singleton.1 ht]; exact ⟨hpz, hzV, hz⟩)
    set D := V1.filter (fun v => g v = g x ∧ p v ≠ q) with hDdef
    have hDx : D = {x} := by
      ext t
      simp only [D, mem_filter, mem_singleton]
      constructor
      · rintro ⟨ht, hgt, -⟩
        exact hginj ht hx hgt
      · intro ht
        rw [ht]
        exact ⟨hx, rfl, hnone x hx⟩
    have hD1 : #D = 1 := by rw [hDx, card_singleton]
    rw [card_singleton] at hcard'
    have hceq : #((V1 \ D) ∪ {z}) = #V1 := by omega
    have hnew : numParts p V1 + 1 ≤ numParts p ((V1 \ D) ∪ {z}) := by
      unfold numParts
      have hsub : insert q (V1.image p) ⊆ ((V1 \ D) ∪ {z}).image p := by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact mem_image.2 ⟨z, mem_union_right _ (mem_singleton_self z), hpz⟩
        · obtain ⟨t, ht, rfl⟩ := mem_image.1 hi
          by_cases htx : t = x
          · refine mem_image.2 ⟨y, mem_union_left _ (mem_sdiff.2 ⟨hy, ?_⟩), ?_⟩
            · rw [hDx, mem_singleton]
              exact fun h' => hxy h'.symm
            · rw [htx]
              exact hpxy.symm
          · exact mem_image.2 ⟨t, mem_union_left _ (mem_sdiff.2 ⟨ht, by
              rw [hDx, mem_singleton]; exact htx⟩), rfl⟩
      have hq : q ∉ V1.image p := fun hq => by
        obtain ⟨t, ht, hpt⟩ := mem_image.1 hq
        exact hnone t ht hpt
      have := card_le_card hsub
      rw [card_insert_of_notMem hq] at this
      exact this
    have hw' := hmax1 (_, _) h1'
    dsimp only at hw'
    rw [hceq] at hw'
    omega
  exact ⟨V1, g, h1, hM1, hclaim⟩

/-- The maximal second phase leaves a part whose residue cannot use any free colour
or any colour assigned to a smaller residue. -/
private theorem choose_second_phase [Nonempty C] (h : MinCex p S L k) {F : Finset C}
    (hF : F ⊆ cols S L) (hFcard : #F = k) (hfreq : ∀ c ∈ F, IsFrequent p S L k c)
    (hno : ¬ ∃ f : V → C, IsNearAcc p S L k f)
    {V1 : Finset V} {g : V → C} (h1 : Ph1 p S L F V1 g)
    (R : ℕ → Finset V) (hmemR : ∀ j v, v ∈ R j ↔ v ∈ S ∧ p v = j ∧ v ∉ V1) :
    ∃ (I : Finset ℕ) (c : ℕ → C) (q : ℕ), Set.InjOn c I ∧
      (∀ j ∈ I, 2 ≤ #(R j)) ∧ 2 ≤ #(R q) ∧
      k - #I + 1 ≤ #((S \ V1) \ I.biUnion R) ∧
      F \ I.image c ⊆ F.filter (fun u => ∃ v ∈ R q, u ∉ L v) ∧
      (I.filter (fun j => #(R j) < #(R q))).image c ⊆
        F.filter (fun u => ∃ v ∈ R q, u ∉ L v) := by
  have hparts := h.parts
  have hRsub : ∀ j, R j ⊆ S \ V1 := fun j v hv => by
    obtain ⟨hS, -, hV1⟩ := (hmemR j v).1 hv
    exact mem_sdiff.2 ⟨hS, hV1⟩
  /- Phase 2: colour whole residues (of size `≥ 2`) of a set `I` of parts by distinct colours of
  `F`, maximising the number of vertices coloured. -/
  set E := (S.image p).filter (fun j => 2 ≤ #(R j)) with hEdef
  obtain ⟨⟨I, c⟩, h2, hmax2⟩ := exists_max_of_bounded
    (fun a : Finset ℕ × (ℕ → C) => a.1 ⊆ E ∧ Set.InjOn a.2 a.1 ∧
      ∀ j ∈ a.1, a.2 j ∈ F ∧ ∀ v ∈ R j, a.2 j ∈ L v)
    (fun a => ∑ j ∈ a.1, #(R j)) (∑ j ∈ S.image p, #(R j))
    (fun a ha => sum_le_sum_of_subset (ha.1.trans (filter_subset _ _)))
    ⟨(∅, fun _ => Classical.arbitrary C), empty_subset _, by simp, by simp⟩
  obtain ⟨hIE, hcinj, hcI⟩ := h2
  have hIimg : I ⊆ S.image p := hIE.trans (filter_subset _ _)
  have hIk : #I ≤ k := by
    have := card_le_card hIimg
    unfold numParts at hparts
    omega
  set V2 := I.biUnion R with hV2def
  set V3 := (S \ V1) \ V2 with hV3def
  have hV2sub : V2 ⊆ S \ V1 := biUnion_subset.2 (fun j _ => hRsub j)
  -- if the rest fits into the unused colours of `F`, phase 3 finishes
  have hstuck : k - #I + 1 ≤ #V3 := by
    by_contra hlt
    rw [not_le] at hlt
    apply hno
    apply nearAcc_of_phases hF hfreq h1 (W := V2) hV2sub (c2 := fun v => c (p v))
    · intro w hw
      obtain ⟨j, hj, hwj⟩ := mem_biUnion.1 hw
      obtain ⟨-, hpw, -⟩ := (hmemR j w).1 hwj
      rw [hpw]
      exact ⟨(hcI j hj).1, (hcI j hj).2 w hwj⟩
    · intro u hu v hv hp he
      obtain ⟨i, hi, hui⟩ := mem_biUnion.1 hu
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hv
      obtain ⟨-, hpu, -⟩ := (hmemR i u).1 hui
      obtain ⟨-, hpv, -⟩ := (hmemR j v).1 hvj
      exact hp (hcinj (by rw [mem_coe, hpu]; exact hi) (by rw [mem_coe, hpv]; exact hj) he)
    · have hsub : V2.image (fun v => c (p v)) ⊆ I.image c := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hv
        obtain ⟨-, hpv, -⟩ := (hmemR j v).1 hvj
        rw [hpv]
        exact mem_image_of_mem c hj
      have himgI : #(V2.image (fun v => c (p v))) ≤ #I :=
        (card_le_card hsub).trans card_image_le
      calc #((S \ V1) \ V2) ≤ k - #I := Nat.lt_succ_iff.1 hlt
        _ ≤ #F - #(V2.image (fun v => c (p v))) := by
          rw [hFcard]; exact Nat.sub_le_sub_left himgI k
        _ ≤ _ := le_card_sdiff _ _
  /- The stuck part `q`: an outside part with the largest residue. -/
  set O := S.image p \ I with hOdef
  have hV3sub : V3 ⊆ O.biUnion R := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    obtain ⟨hvS, hvV1⟩ := mem_sdiff.1 hv1
    have hvR : v ∈ R (p v) := (hmemR _ v).2 ⟨hvS, rfl, hvV1⟩
    have hpI : p v ∉ I := fun hpI => hv2 (mem_biUnion.2 ⟨p v, hpI, hvR⟩)
    exact mem_biUnion.2 ⟨p v, mem_sdiff.2 ⟨mem_image_of_mem p hvS, hpI⟩, hvR⟩
  have hOcard : #O = k - #I := by
    rw [hOdef, card_sdiff_of_subset hIimg]
    unfold numParts at hparts
    omega
  have hOne : O.Nonempty := by
    by_contra hO
    rw [not_nonempty_iff_eq_empty] at hO
    rw [hO, biUnion_empty] at hV3sub
    have := card_le_card hV3sub
    rw [card_empty] at this
    omega
  obtain ⟨q, hqO, hqmax⟩ := exists_max_image O (fun j => #(R j)) hOne
  obtain ⟨hqS, hqI⟩ := mem_sdiff.1 hqO
  let m := #(R q)
  have hm2 : 2 ≤ m := by
    by_contra hm
    rw [not_le] at hm
    have h1' := card_le_card hV3sub
    have h2' : #(O.biUnion R) ≤ ∑ j ∈ O, #(R j) := card_biUnion_le
    have h3' : ∑ j ∈ O, #(R j) ≤ ∑ _j ∈ O, 1 :=
      sum_le_sum (fun j hj => by have := hqmax j hj; omega)
    rw [← card_eq_sum_ones] at h3'
    omega
  have hqE : q ∈ E := mem_filter.2 ⟨hqS, hm2⟩
  -- colours of `F` missing from some vertex of the residue of `q`
  let M := F.filter (fun u => ∃ v ∈ R q, u ∉ L v)
  have hunused : F \ I.image c ⊆ M := by
    intro u hu
    obtain ⟨huF, huI⟩ := mem_sdiff.1 hu
    refine mem_filter.2 ⟨huF, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have hval := hmax2 (insert q I, Function.update c q u) ⟨insert_subset hqE hIE,
      injOn_update_insert hcinj hqI huI, by
        intro j hj
        rcases mem_insert.1 hj with hj | hj
        · subst hj
          simp only [Function.update_self]
          exact ⟨huF, hall⟩
        · dsimp only
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hqI)]
          exact hcI j hj⟩
    dsimp only at hval
    rw [sum_insert hqI] at hval
    omega
  have hsmall : (I.filter (fun j => #(R j) < m)).image c ⊆ M := by
    intro u hu
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hu
    obtain ⟨hPI, hPlt⟩ := mem_filter.1 hP
    refine mem_filter.2 ⟨(hcI P hPI).1, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have hqI' : q ∉ I.erase P := fun h' => hqI (mem_of_mem_erase h')
    have hcP : c P ∉ (I.erase P).image c := by
      intro h'
      obtain ⟨j, hj, hcj⟩ := mem_image.1 h'
      exact (ne_of_mem_erase hj) (hcinj (mem_coe.2 (mem_of_mem_erase hj)) (mem_coe.2 hPI) hcj)
    have hval := hmax2 (insert q (I.erase P), Function.update c q (c P))
      ⟨insert_subset hqE ((erase_subset P I).trans hIE),
        injOn_update_insert (hcinj.mono (coe_subset.2 (erase_subset P I))) hqI' hcP, by
        intro j hj
        rcases mem_insert.1 hj with hj | hj
        · subst hj
          simp only [Function.update_self]
          exact ⟨(hcI P hPI).1, hall⟩
        · dsimp only
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hqI')]
          exact hcI j (mem_of_mem_erase hj)⟩
    dsimp only at hval
    rw [sum_insert hqI'] at hval
    have := add_sum_erase I (fun j => #(R j)) hPI
    omega
  exact ⟨I, c, q, hcinj, fun j hj => (mem_filter.1 (hIE hj)).2,
    hm2, hstuck, hunused, hsmall⟩

/-- **Lemma 3.1.** If `C` contains at least `k` frequent colours, there is a near-acceptable
colouring. -/
theorem exists_nearAcc_of_frequent [Nonempty C] (h : MinCex p S L k) (F0 : Finset C)
    (hF0 : F0 ⊆ cols S L) (hFk : k ≤ #F0) (hfreq0 : ∀ c ∈ F0, IsFrequent p S L k c) :
    ∃ f : V → C, IsNearAcc p S L k f := by
  obtain ⟨F, hFF0, hFcard⟩ := exists_subset_card_eq hFk
  have hF : F ⊆ cols S L := hFF0.trans hF0
  have hfreq : ∀ c ∈ F, IsFrequent p S L k c := fun c hc => hfreq0 c (hFF0 hc)
  by_contra hno
  have hS := h.card_eq
  have hk2 := h.two_le_k
  obtain ⟨V1, g, h1, hM1, hclaim⟩ := h.choose_first_phase hF hFcard hfreq hno
  have hV1S : V1 ⊆ S := h1.1
  set R : ℕ → Finset V := fun j => (S.filter (fun v => p v = j)) \ V1
  have hmemR : ∀ j v, v ∈ R j ↔ v ∈ S ∧ p v = j ∧ v ∉ V1 := by
    intro j v
    simp only [R, mem_sdiff, mem_filter, and_assoc]
  have hRsub : ∀ j, R j ⊆ S \ V1 := fun j v hv => by
    obtain ⟨h1, -, h3⟩ := (hmemR j v).1 hv
    exact mem_sdiff.2 ⟨h1, h3⟩
  obtain ⟨I, c, q, hcinj, hIlarge, hm2, hstuck, hunused, hsmall⟩ :=
    h.choose_second_phase hF hFcard hfreq hno h1 R hmemR
  set V2 := I.biUnion R
  set V3 := (S \ V1) \ V2
  have hV2sub : V2 ⊆ S \ V1 := biUnion_subset.2 (fun j _ => hRsub j)
  have hV2card : #V2 = ∑ j ∈ I, #(R j) := by
    rw [card_biUnion]
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro v hvi hvj
    exact hij (((hmemR i v).1 hvi).2.1.symm.trans ((hmemR j v).1 hvj).2.1)
  set m := #(R q) with hmdef
  set M := F.filter (fun u => ∃ v ∈ R q, u ∉ L v)
  have hRqS : R q ⊆ S := (hRsub q).trans sdiff_subset
  -- counting
  set Is := I.filter (fun j => #(R j) < m) with hIsdef
  set Ib := I.filter (fun j => ¬ #(R j) < m) with hIbdef
  have hIsb : #Is + #Ib = #I := card_filter_add_card_filter_not _
  have hdisjM : Disjoint (F \ I.image c) (Is.image c) :=
    disjoint_left.2 (fun u hu hu' =>
      (mem_sdiff.1 hu).2 (image_subset_image (filter_subset _ _) hu'))
  have hIs_card : #(Is.image c) = #Is :=
    card_image_of_injOn (hcinj.mono (coe_subset.2 (filter_subset _ _)))
  have hMlow : k - #I + #Is ≤ #M := by
    have := card_le_card (union_subset hunused hsmall)
    rw [card_union_of_disjoint hdisjM, hIs_card] at this
    have := le_card_sdiff (I.image c) F
    have := card_image_le (s := I) (f := c)
    omega
  have hF1 : #M ≤ ∑ v ∈ R q, #(F \ L v) := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro u hu
    obtain ⟨huF, v, hv, huv⟩ := mem_filter.1 hu
    exact mem_biUnion.2 ⟨v, hv, mem_sdiff.2 ⟨huF, huv⟩⟩
  have hF2 : ∑ v ∈ R q, #(F \ L v) ≤ ∑ v ∈ R q, #(L v \ F) := by
    apply sum_le_sum
    intro v hv
    have e1 := card_sdiff_add_card_inter F (L v)
    have e2 := card_sdiff_add_card_inter (L v) F
    rw [inter_comm] at e2
    have := h.list_card v (hRqS hv)
    omega
  have hF3 : ∑ v ∈ R q, #(L v \ F) =
      ∑ d ∈ cols S L \ F, #((R q).filter (fun v => d ∈ L v)) := by
    have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R q)
      (t := cols S L \ F) (r := fun v d => d ∈ L v)
    calc ∑ v ∈ R q, #(L v \ F)
          = ∑ v ∈ R q, #((cols S L \ F).bipartiteAbove (fun v d => d ∈ L v) v) := by
            apply sum_congr rfl
            intro v hv
            congr 1
            ext d
            simp only [bipartiteAbove, mem_filter, mem_sdiff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨subset_biUnion_of_mem L (hRqS hv) h1, h2⟩, h1⟩,
              fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      _ = ∑ d ∈ cols S L \ F, #((R q).bipartiteBelow (fun v d => d ∈ L v) d) := hdc
      _ = _ := rfl
  have hF45 : ∑ d ∈ cols S L \ F, #((R q).filter (fun v => d ∈ L v)) ≤
      #(V1.filter (fun v => p v ≠ q)) := by
    calc _ ≤ ∑ d ∈ cols S L \ F, #(V1.filter (fun v => g v = d ∧ p v ≠ q)) := by
          apply sum_le_sum
          intro d hd
          refine hM1 q d (mem_sdiff.1 hd).2 _ ((filter_subset _ _).trans hRqS) ?_
          intro w hw
          obtain ⟨hwR, hdw⟩ := mem_filter.1 hw
          obtain ⟨-, hpw, hwV⟩ := (hmemR q w).1 hwR
          exact ⟨hpw, hwV, hdw⟩
      _ = #((cols S L \ F).biUnion (fun d => V1.filter (fun v => g v = d ∧ p v ≠ q))) := by
          rw [card_biUnion]
          intro d _ e _ hde
          rw [Function.onFun, disjoint_left]
          intro v hv hv'
          exact hde ((mem_filter.1 hv).2.1.symm.trans (mem_filter.1 hv').2.1)
      _ ≤ _ := card_le_card (biUnion_subset.2 (fun d _ v hv =>
          mem_filter.2 ⟨(mem_filter.1 hv).1, (mem_filter.1 hv).2.2⟩))
  have hpart : #V1 + #V2 + #V3 = 2 * k + 1 := by
    have e1 : #(S \ V1) = #S - #V1 := card_sdiff_of_subset hV1S
    have e2 : #V3 = #(S \ V1) - #V2 := card_sdiff_of_subset hV2sub
    have := card_le_card hV1S
    have := card_le_card hV2sub
    omega
  have hV1f : #(V1.filter (fun v => p v ≠ q)) ≤ #V1 := card_filter_le _ _
  have hV2low : m * #Ib + 2 * #Is ≤ #V2 := by
    have hsplitI : ∑ j ∈ I, #(R j) = ∑ j ∈ Is, #(R j) + ∑ j ∈ Ib, #(R j) :=
      (sum_filter_add_sum_filter_not I (fun j => #(R j) < m) _).symm
    have hb : m * #Ib ≤ ∑ j ∈ Ib, #(R j) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun j hj => not_lt.1 (mem_filter.1 hj).2)
    have hs : 2 * #Is ≤ ∑ j ∈ Is, #(R j) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun j hj => hIlarge j (mem_filter.1 hj).1)
    omega
  have key : m * #Ib + #Is ≤ 2 * #Ib := by omega
  have h2b : 2 * #Ib ≤ m * #Ib := Nat.mul_le_mul_right _ hm2
  have hIs0 : #Is = 0 := by omega
  -- in all cases the residue of `q` is the whole part `q`
  have hfull : #(V1.filter (fun v => p v ≠ q)) = #V1 ∧ (m = 2 ∨ #I = 0) := by
    by_cases hm3 : 3 ≤ m
    · have : 3 * #Ib ≤ m * #Ib := Nat.mul_le_mul_right _ hm3
      have hIb0 : #Ib = 0 := by omega
      refine ⟨by omega, Or.inr (by omega)⟩
    · refine ⟨by omega, Or.inl (by omega)⟩
  have hV1q : ∀ v ∈ V1, p v ≠ q := filter_card_eq hfull.1
  have hRq : R q = S.filter (fun v => p v = q) := by
    ext v
    rw [hmemR, mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hv => hV1q v hv h2⟩⟩
  rcases hfull.2 with hm | hI0
  · -- residue of size two: contradicts Claim 3.2
    obtain ⟨v, hv, hpv⟩ := hclaim q (by rw [← hRq]; exact hm)
    exact hV1q v hv hpv
  · -- `I = ∅`, `|V₁| = k`: two vertices of the part `q` share a colour of `F`
    have hI : I = ∅ := card_eq_zero.1 hI0
    have hV20 : #V2 = 0 := by rw [hV2card, hI, sum_empty]
    have hV1k : #V1 = k := by omega
    have hm3 : 3 ≤ m := by
      by_contra hm3
      have hm' : m = 2 := by omega
      obtain ⟨v, hv, hpv⟩ := hclaim q (by rw [← hRq]; exact hm')
      exact hV1q v hv hpv
    have hsplit : ∀ v ∈ R q, #(L v \ F) + #(L v ∩ F) = #(L v) := fun v _ =>
      card_sdiff_add_card_inter _ _
    have hsumL : m * k ≤ ∑ v ∈ R q, #(L v) := by
      rw [hmdef, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun v hv => h.list_card v (hRqS hv))
    have hT : ∑ v ∈ R q, #(L v ∩ F) = ∑ u ∈ F, #((R q).filter (fun v => u ∈ L v)) := by
      have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R q) (t := F)
        (r := fun v u => u ∈ L v)
      calc ∑ v ∈ R q, #(L v ∩ F)
            = ∑ v ∈ R q, #(F.bipartiteAbove (fun v u => u ∈ L v) v) := by
              apply sum_congr rfl
              intro v _
              congr 1
              ext u
              simp only [bipartiteAbove, mem_filter, mem_inter]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        _ = ∑ u ∈ F, #((R q).bipartiteBelow (fun v u => u ∈ L v) u) := hdc
        _ = _ := rfl
    have hsum2 : ∑ v ∈ R q, #(L v \ F) + ∑ v ∈ R q, #(L v ∩ F) = ∑ v ∈ R q, #(L v) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl hsplit
    have hmk : 3 * k ≤ m * k := Nat.mul_le_mul_right _ hm3
    obtain ⟨u, huF, hu2⟩ : ∃ u ∈ F, 1 < #((R q).filter (fun v => u ∈ L v)) := by
      by_contra hcon
      simp only [not_exists, not_and, not_lt] at hcon
      have : ∑ u ∈ F, #((R q).filter (fun v => u ∈ L v)) ≤ ∑ _u ∈ F, 1 := sum_le_sum hcon
      rw [← card_eq_sum_ones] at this
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hu2
    obtain ⟨hxR, hux⟩ := mem_filter.1 hx
    obtain ⟨hyR, huy⟩ := mem_filter.1 hy
    apply hno
    apply nearAcc_of_phases hF hfreq h1 (W := {x, y})
      (insert_subset (hRsub q hxR) (singleton_subset_iff.2 (hRsub q hyR))) (c2 := fun _ => u)
    · intro t ht
      rcases mem_insert.1 ht with ht | ht
      · rw [ht]
        exact ⟨huF, hux⟩
      · rw [mem_singleton.1 ht]
        exact ⟨huF, huy⟩
    · intro a ha b hb hab
      exfalso
      apply hab
      have hpa : p a = q := by
        rcases mem_insert.1 ha with ha | ha
        · rw [ha]; exact ((hmemR q x).1 hxR).2.1
        · rw [mem_singleton.1 ha]; exact ((hmemR q y).1 hyR).2.1
      have hpb : p b = q := by
        rcases mem_insert.1 hb with hb | hb
        · rw [hb]; exact ((hmemR q x).1 hxR).2.1
        · rw [mem_singleton.1 hb]; exact ((hmemR q y).1 hyR).2.1
      rw [hpa, hpb]
    · rw [image_const (insert_nonempty x {y}), card_sdiff_of_subset
        (insert_subset (hRsub q hxR) (singleton_subset_iff.2 (hRsub q hyR))),
        card_sdiff_of_subset (singleton_subset_iff.2 huF), card_pair hxy,
        card_sdiff_of_subset hV1S, card_singleton]
      omega

/-- Fewer than `k` colours are frequent (Lemmas 2.3 and 3.1). -/
theorem card_frequent_lt [Nonempty C] (h : MinCex p S L k) (F : Finset C)
    (hF : F ⊆ cols S L) (hfreq : ∀ c ∈ F, IsFrequent p S L k c) : #F < k := by
  by_contra hk
  obtain ⟨f, hf⟩ := h.exists_nearAcc_of_frequent F hF (not_lt.1 hk) hfreq
  exact h.false_of_nearAcc hf

end MinCex

end OhbaNRW
