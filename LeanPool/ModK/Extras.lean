/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alegonca
-/
module

public import LeanPool.ModK.Sharp


@[expose] public section
/-!
# Further statements from the paper

* `Gk_degree_le`: the graph `G_k` has maximum degree at most `k + 2`.
* `Gk_index_eq`: `G_k` has a `1 mod k` edge colouring with `k + 2` colours and none with `k + 1`.
* `star_sharp`: the star `K_{1,k}` is `1`-degenerate and has no `1 mod k` edge colouring with
  `k - 1` colours, so the bound of Theorem 1 is also sharp for `d = 1`.
* `weighted_sharp`: Remark 1 of the paper, the strict inequality in the weighted list lemma
  cannot be relaxed.
-/

open Finset

namespace ModK

/-- A multiplicity between `2` and `k` is never admissible. -/
public lemma not_ok_of_two_le_of_le {k m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ k) : ¬ Ok k m := by
  rintro (h | h)
  · omega
  · rcases Nat.lt_or_ge m k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hmk : m = k := by omega
      rw [hmk, Nat.mod_self] at h; omega

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a vertex of degree at most `k`, a valid colouring uses pairwise distinct colours. -/
public lemma proper_of_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {C : Type*}
    [DecidableEq C] (c : Sym2 V → C) (v : V)
    (hv : ∀ a, Ok k (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card)
    (hdeg : (univ.filter (fun u => G.Adj v u)).card ≤ k) :
    ∀ u u', G.Adj v u → G.Adj v u' → u ≠ u' → c s(v, u) ≠ c s(v, u') := by
  intro u u' hu hu' hne heq
  refine not_ok_of_two_le_of_le ?_ ?_ (hv (c s(v, u)))
  · have hsub : ({u, u'} : Finset V)
        ⊆ univ.filter (fun z => G.Adj v z ∧ c s(v, z) = c s(v, u)) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_univ _, hu, rfl⟩
      · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, hu', heq.symm⟩
    have := card_le_card hsub
    rwa [card_pair hne] at this
  · exact (card_le_card
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩)).trans hdeg

end

/-- Every vertex of `G_k` has degree at most `k + 2`. -/
public lemma Gk_degree_le (k : ℕ) (hk : 3 ≤ k) (v : Vert k) :
    (univ.filter (fun u => (Gk k).Adj v u)).card ≤ k + 2 := by
  rcases v with h | p
  · rw [deg_core, core_deg]
    cases h <;> simp only [pend] <;> omega
  · refine (card_le_card (t := {Sum.inl p.1}) ?_).trans (by simp)
    intro u hu
    have hadj := (mem_filter.mp hu).2
    rcases u with v | p'
    · rw [(adj_pend' k v p).mp hadj]; exact mem_singleton_self _
    · exact absurd hadj (not_adj_pend k p p')

/-- The modular chromatic index of `G_k` is exactly `k + 2`: there is a `1 mod k` edge colouring
with `k + 2` colours and none with `k + 1`. -/
public theorem Gk_index_eq (k : ℕ) (hk : 3 ≤ k) :
    (∃ c : Sym2 (Vert k) → Fin (k + 2), ∀ v a,
        (univ.filter (fun u => (Gk k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (Gk k).Adj v u ∧ c s(v, u) = a)).card % k = 1) ∧
    ¬ ∃ c : Sym2 (Vert k) → Fin (k + 1), ∀ v a,
        (univ.filter (fun u => (Gk k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (Gk k).Adj v u ∧ c s(v, u) = a)).card % k = 1 := by
  refine ⟨?_, Gk_no_colouring k hk⟩
  have h := modk_chromatic_index_degenerate (Gk k) k 2 (by omega) (by omega) (Gk_degenerate k)
  have e : k + 2 * 2 - 2 = k + 2 := by omega
  rw [e] at h
  exact h

/-! ## The star `K_{1,k}` -/

/-- The star with centre `none` and leaves `some i`, `i : Fin k`. -/
public def star1 (k : ℕ) : SimpleGraph (Option (Fin k)) :=
  SimpleGraph.fromRel (fun a b => a = none ∧ b ≠ none)

noncomputable instance (k : ℕ) : DecidableRel (star1 k).Adj := Classical.decRel _

public lemma star1_adj_centre (k : ℕ) (u : Option (Fin k)) : (star1 k).Adj none u ↔ u ≠ none := by
  constructor
  · intro h h'
    exact h.ne h'.symm
  · intro h
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h' => h h'.symm, Or.inl ⟨rfl, h⟩⟩

public lemma star1_adj_leaf (k : ℕ) (i : Fin k) (u : Option (Fin k)) :
    (star1 k).Adj (some i) u ↔ u = none := by
  constructor
  · intro h
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h' | h'
    · exact absurd h'.1 (Option.some_ne_none i)
    · exact h'.1
  · rintro rfl
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨Option.some_ne_none i, Or.inr ⟨rfl, Option.some_ne_none i⟩⟩

public lemma star1_degenerate (k : ℕ) : IsDegenerate (star1 k) 1 := by
  refine isDegenerate_of_rank (star1 k) 1 (fun v => if v = none then 1 else 0) ?_
  intro v
  rcases v with _ | i
  · refine (card_le_card (t := ∅) ?_).trans (by simp)
    intro u hu
    obtain ⟨-, hadj, hle⟩ := mem_filter.mp hu
    have hne := (star1_adj_centre k u).mp hadj
    simp [hne] at hle
  · refine (card_le_card (t := {none}) ?_).trans (by simp)
    intro u hu
    obtain ⟨-, hadj, -⟩ := mem_filter.mp hu
    rw [(star1_adj_leaf k i u).mp hadj]; exact mem_singleton_self _

/-- **Sharpness for `d = 1`.** For `k ≥ 2` the star `K_{1,k}` is `1`-degenerate, has a `1 mod k`
edge colouring with `k` colours (Theorem 1 with `d = 1`) and none with `k - 1` colours. -/
public theorem star_sharp (k : ℕ) (hk : 2 ≤ k) :
    IsDegenerate (star1 k) 1 ∧
    (∃ c : Sym2 (Option (Fin k)) → Fin k, ∀ v a,
        (univ.filter (fun u => (star1 k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (star1 k).Adj v u ∧ c s(v, u) = a)).card % k = 1) ∧
    ¬ ∃ c : Sym2 (Option (Fin k)) → Fin (k - 1), ∀ v a,
        (univ.filter (fun u => (star1 k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (star1 k).Adj v u ∧ c s(v, u) = a)).card % k = 1 := by
  refine ⟨star1_degenerate k, ?_, ?_⟩
  · have h := modk_chromatic_index_degenerate (star1 k) k 1 hk le_rfl (star1_degenerate k)
    have e : k + 2 * 1 - 2 = k := by omega
    rw [e] at h
    exact h
  · rintro ⟨c, hc⟩
    have hdeg : (univ.filter (fun u => (star1 k).Adj none u)).card ≤ k := by
      refine (card_le_card (t := univ.image (fun i : Fin k => some i)) ?_).trans
        (card_image_le.trans (by simp))
      intro u hu
      have hne := (star1_adj_centre k u).mp (mem_filter.mp hu).2
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.mp hne
      exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    have hprop := proper_of_degree_le (star1 k) k c none (hc none) hdeg
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin k => c s(none, some i)) (by simp; omega)
    exact hprop (some i) (some j) ((star1_adj_centre k _).mpr (by simp))
      ((star1_adj_centre k _).mpr (by simp)) (by simpa using hij) heq

/-! ## Remark 1 -/

/-- **Remark 1 of the paper.** The strict inequality in the weighted list lemma is sharp: `k`
identical lists consisting of the same `k - 1` colours have total weight exactly `k (p - k + 2)`
with `p = k - 1`, and admit no valid choice. -/
public theorem weighted_sharp {ι α : Type*} [DecidableEq ι] [DecidableEq α] (k : ℕ) (hk : 2 ≤ k)
    (E : Finset ι) (C : Finset α) (hE : E.card = k) (hC : C.card = k - 1) :
    ¬ ∃ g : ι → α, (∀ u ∈ E, g u ∈ C) ∧ ∀ a, Ok k (E.filter (fun u => g u = a)).card := by
  rintro ⟨g, hg, hok⟩
  obtain ⟨x, hx, y, hy, hxy, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by omega : C.card < E.card) hg
  refine not_ok_of_two_le_of_le ?_ ?_ (hok (g x))
  · have hsub : ({x, y} : Finset ι) ⊆ E.filter (fun u => g u = g x) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hx, rfl⟩
      · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨hy, heq.symm⟩
    have := card_le_card hsub
    rwa [card_pair hxy] at this
  · exact (card_le_card (filter_subset _ _)).trans hE.le

end ModK
