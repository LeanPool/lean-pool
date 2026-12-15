/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/
/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.IndependentDominationCKKO.Peeling
public import LeanPool.IndependentDominationCKKO.Defs
public import Mathlib.Tactic.Zify

/-!
# The degree bound

Inducts on active vertices and edges and specializes the count to even and odd maximum degree.
-/

@[expose] public section

namespace IndependentDominationCKKO

open Finset Proof

private theorem exists_witness {V : Type*} {D B : ℕ}
    (hB : ∀ t ≤ D, (D - t + 1) * (t + 1) ≤ B)
    (G : SimpleGraph V) (s : Finset V)
    (hn : ∀ x ∈ s, (neighbors G s x).Nonempty)
    (hd : ∀ x ∈ s, (neighbors G s x).card ≤ D) :
    ∃ I, Witness G s I ∧ D * s.card + B * I.card ≤ B * s.card := by
  classical
  by_cases hs : s.Nonempty
  · by_cases hl : Supported G s
    · obtain ⟨T, hT, hsmall, hnT, hext⟩ := peel hs hn hd hl hB
      have hdT : ∀ x ∈ T, (neighbors G T x).card ≤ D := by
        intro x hx
        apply le_trans (card_le_card (t := neighbors G s x) _) (hd x (hT hx))
        exact fun y hy => mem_neighbors.mpr ⟨hT (mem_neighbors.mp hy).1, (mem_neighbors.mp hy).2⟩
      have harcs : (arcs G T).card ≤ (arcs G s).card := by
        apply card_le_card
        rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb, he⟩ := mem_arcs.mp hab
        exact mem_arcs.mpr ⟨hT ha, hT hb, he⟩
      obtain ⟨I, hI, hcard⟩ := exists_witness hB G T hnT hdT
      exact hext I hI hcard
    · unfold Supported at hl
      push Not at hl
      obtain ⟨w, hw, hdw, hleaf⟩ := hl
      obtain ⟨u, hu⟩ := hn w hw
      let H := trim G w u
      have hnH : ∀ x ∈ s, (neighbors H s x).Nonempty := by
        apply trim_no_isolates G s hw hu hn
        intro x hx h
        have hxL := mem_leaves.mpr ⟨hx, h⟩
        rw [hleaf] at hxL
        exact notMem_empty _ hxL
      have hdH : ∀ x ∈ s, (neighbors H s x).card ≤ D := fun x hx =>
        (card_le_card (trim_neighbors_subset G s w u x)).trans (hd x hx)
      have hsmall := trim_arcs_lt (u := u) G s hw hdw
      obtain ⟨I, hI, hcard⟩ := exists_witness hB H s hnH hdH
      obtain ⟨J, hJ, hJI⟩ := lift_trim G s I hu hI
      exact ⟨J, hJ, (Nat.add_le_add_left (Nat.mul_le_mul_left B hJI) _).trans hcard⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp⟩
termination_by s.card + (arcs G s).card
decreasing_by all_goals omega

private theorem general_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hIso : 0 < G.minDegree) {B : ℕ}
    (hB : ∀ t ≤ G.maxDegree, (G.maxDegree - t + 1) * (t + 1) ≤ B) :
    G.maxDegree * Fintype.card V + B * G.indepDominationNumber ≤ B * Fintype.card V := by
  classical
  have hN (x : V) : neighbors G univ x = G.neighborFinset x := by
    ext y
    simp
  have hdeg (x : V) : (neighbors G univ x).card = G.degree x := by
    rw [hN, G.card_neighborFinset_eq_degree]
  obtain ⟨I, hi, hcard⟩ := exists_witness hB G univ
    (fun x _ => card_pos.mp ((hdeg x).symm ▸ hIso.trans_le (G.minDegree_le_degree x)))
    (fun x _ => (hdeg x).symm ▸ G.degree_le_maxDegree x)
  have hi' : G.indepDominationNumber ≤ I.card := by
    apply Nat.sInf_le
    exact ⟨I, ⟨fun x hx y hy _ => hi.independent x hx y hy,
      fun x => hi.dominates x (mem_univ x), rfl⟩⟩
  simpa using (Nat.add_le_add_left (Nat.mul_le_mul_left B hi') _).trans hcard

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem boundEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    (G.maxDegree + 2) ^ 2 * G.indepDominationNumber ≤ (G.maxDegree ^ 2 + 4) * Fintype.card V := by
  obtain ⟨k, hk⟩ := hEven
  have h := general_bound G hIso (B := (k + 1) ^ 2) (by
    intro t ht
    have he := Nat.sub_add_cancel ht
    have := sq_nonneg ((G.maxDegree - t : ℕ) - (t : ℤ))
    zify at he hk ⊢
    nlinarith only [he, hk, this])
  rw [hk] at h ⊢
  nlinarith only [h]

theorem boundOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    (G.maxDegree + 1) * (G.maxDegree + 3) * G.indepDominationNumber ≤
      (G.maxDegree ^ 2 + 3) * Fintype.card V := by
  obtain ⟨k, hk⟩ := hOdd
  have h := general_bound G hIso (B := (k + 1) * (k + 2)) (by
    intro t ht
    have he := Nat.sub_add_cancel ht
    let u := G.maxDegree - t
    change (u + 1) * (t + 1) ≤ _
    change u + t = _ at he
    have hne : u ≠ t := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · zify at he hk hlt ⊢
      nlinarith only [he, hk,
        mul_nonneg (by omega : (0 : ℤ) ≤ t - u - 1) (by omega : (0 : ℤ) ≤ t - u + 1)]
    · zify at he hk hgt ⊢
      nlinarith only [he, hk,
        mul_nonneg (by omega : (0 : ℤ) ≤ u - t - 1) (by omega : (0 : ℤ) ≤ u - t + 1)])
  rw [hk] at h ⊢
  nlinarith only [h]

end IndependentDominationCKKO
