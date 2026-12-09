/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Counting

/-!
The 2-core of a distance graph (Section 4, "Layers and cores").

`core A d` is defined as the union of all subsets of `A` in which every point has at least
two neighbours at distance `d`. This file shows that it has the two properties
used: every vertex of the core has degree at least two in the core, and passing from any
subset `T ⊆ A` to the core does not decrease "edges minus vertices" (the effect of
repeatedly deleting vertices of degree at most one).
-/

@[expose] public section

open Finset

namespace RareDistances

variable {α : Type*} [MetricSpace α]

open scoped Classical in
/-- The degree of `v` in the graph on `S` joining the pairs at distance `d`. -/
noncomputable def deg (S : Finset α) (d : ℝ) (v : α) : ℕ := #(S.filter fun w => dist v w = d)

open scoped Classical in
theorem coreDeg_eq_deg (A : Finset α) (d : ℝ) (v : α) : coreDeg A d v = deg (core A d) d v := rfl

open scoped Classical in
theorem deg_mono {S T : Finset α} (h : S ⊆ T) (d : ℝ) (v : α) : deg S d v ≤ deg T d v :=
  card_le_card (filter_subset_filter _ h)

/-! ### Counting ordered pairs by their first point -/

open scoped Classical in
theorem card_pairsAt_fiber {H : Finset α} {d : ℝ} (hd : d ≠ 0) {v : α} (hv : v ∈ H) :
    #((pairsAt H d).filter fun e => e.1 = v) = deg H d v := by
  have : (pairsAt H d).filter (fun e => e.1 = v) =
      (H.filter fun w => dist v w = d).image fun w => (v, w) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_pairsAt, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb, -, hdist⟩, rfl⟩
      exact ⟨b, ⟨hb, hdist⟩, rfl, rfl⟩
    · rintro ⟨w, ⟨hw, hdist⟩, rfl, rfl⟩
      exact ⟨⟨hv, hw, fun h => hd (by rw [← hdist, h, dist_self]), hdist⟩, rfl⟩
  rw [this, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]
  rfl

open scoped Classical in
theorem card_pairsAt_filter_fst {H : Finset α} {d : ℝ} (hd : d ≠ 0) (p : α → Prop)
    [DecidablePred p] :
    #((pairsAt H d).filter fun e => p e.1) = ∑ v ∈ H.filter p, deg H d v := by
  have hmaps : (((pairsAt H d).filter fun e => p e.1 : Finset (α × α)) : Set (α × α)).MapsTo
      Prod.fst (H.filter p) := by
    intro e he
    have he' := mem_filter.1 (mem_coe.1 he)
    exact mem_coe.2 (mem_filter.2 ⟨(mem_pairsAt.1 he'.1).1, he'.2⟩)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun v hv => ?_
  rw [← card_pairsAt_fiber hd (mem_filter.1 hv).1]
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨he, -⟩, hev⟩
    exact ⟨he, hev⟩
  · rintro ⟨he, hev⟩
    refine ⟨⟨he, ?_⟩, hev⟩
    rw [hev]
    exact (mem_filter.1 hv).2

open scoped Classical in
theorem card_pairsAt_eq_sum {H : Finset α} {d : ℝ} (hd : d ≠ 0) :
    #(pairsAt H d) = ∑ v ∈ H, deg H d v := by
  have h := card_pairsAt_filter_fst (H := H) hd fun _ => True
  simpa using h

open scoped Classical in
/-- Swapping endpoints preserves the distance and carries a second-endpoint filter
to the corresponding first-endpoint filter. -/
theorem card_pairsAt_filter_snd_le_fst (H : Finset α) (d : ℝ) (P : α → Prop)
    [DecidablePred P] :
    #((pairsAt H d).filter fun e => P e.2) ≤ #((pairsAt H d).filter fun e => P e.1) := by
  refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
  intro e he
  have he' := mem_filter.1 (mem_coe.1 he)
  have he'' := mem_pairsAt.1 he'.1
  refine mem_coe.2 (mem_filter.2 ⟨mem_pairsAt.2 ⟨he''.2.1, he''.1, he''.2.2.1.symm, ?_⟩, he'.2⟩)
  rw [Prod.fst_swap, Prod.snd_swap, dist_comm]
  exact he''.2.2.2

open scoped Classical in
theorem card_pairsAt_filter_snd_le (H : Finset α) (d : ℝ) (u : α) :
    #((pairsAt H d).filter fun e => e.2 = u) ≤ #((pairsAt H d).filter fun e => e.1 = u) :=
  card_pairsAt_filter_snd_le_fst H d fun v => v = u

open scoped Classical in
theorem pairsAt_mono {S T : Finset α} (h : S ⊆ T) (d : ℝ) : pairsAt S d ⊆ pairsAt T d := by
  intro e he
  have := mem_pairsAt.1 he
  exact mem_pairsAt.2 ⟨h this.1, h this.2.1, this.2.2⟩

open scoped Classical in
theorem pairsAt_zero (S : Finset α) : pairsAt S 0 = ∅ := by
  ext e
  simp only [mem_pairsAt, notMem_empty, iff_false]
  rintro ⟨-, -, hne, h0⟩
  exact hne (dist_eq_zero.1 h0)

/-! ### The core -/

open scoped Classical in
theorem mem_core {A : Finset α} {d : ℝ} {v : α} :
    v ∈ core A d ↔ ∃ S ⊆ A, v ∈ S ∧ ∀ u ∈ S, 2 ≤ deg S d u := by
  unfold core
  rw [mem_filter]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨S, hS, hv, h⟩
    exact ⟨hS hv, S, hS, hv, h⟩

open scoped Classical in
/-- A subset of `A` with all degrees at least two is contained in the core. -/
theorem subset_core {A S : Finset α} {d : ℝ} (hS : S ⊆ A) (h : ∀ u ∈ S, 2 ≤ deg S d u) :
    S ⊆ core A d :=
  fun _ hv => mem_core.2 ⟨S, hS, hv, h⟩

open scoped Classical in
/-- Every vertex of the core has at least two neighbours in the core. -/
theorem two_le_coreDeg {A : Finset α} {d : ℝ} {v : α} (hv : v ∈ core A d) :
    2 ≤ coreDeg A d v := by
  obtain ⟨S, hS, hvS, h⟩ := mem_core.1 hv
  exact (h v hvS).trans (deg_mono (subset_core hS h) d v)

open scoped Classical in
theorem deg_zero_le_one (S : Finset α) (v : α) : deg S 0 v ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  exact (dist_eq_zero.1 (mem_filter.1 ha).2).symm.trans (dist_eq_zero.1 (mem_filter.1 hb).2)

open scoped Classical in
theorem core_zero (A : Finset α) : core A 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv => ?_
  have h1 := two_le_coreDeg hv
  have h2 := deg_zero_le_one (core A 0) v
  rw [coreDeg_eq_deg] at h1
  omega

open scoped Classical in
/-- **Peeling.** For every `T ⊆ A`, the core has at least as large an excess of edges over
vertices as `T`: `e(T) - #T ≤ e(H) - #V(H)`, stated with ordered pairs and without
subtraction. -/
theorem card_pairsAt_add_le (A : Finset α) (d : ℝ) :
    ∀ T ⊆ A, #(pairsAt T d) + 2 * #(core A d) ≤ #(pairsAt (core A d) d) + 2 * #T := by
  by_cases hd : d = 0
  · intro T _
    rw [hd, pairsAt_zero, core_zero]
    simp
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    by_cases hval : ∀ u ∈ T, 2 ≤ deg T d u
    · -- `T` is contained in the core; each extra vertex brings two ordered pairs
      have hTC : T ⊆ core A d := subset_core hT hval
      have h1 : #(pairsAt T d) + #((pairsAt (core A d) d).filter fun e => e.1 ∉ T) ≤
          #(pairsAt (core A d) d) := by
        rw [← card_union_of_disjoint]
        · refine card_le_card fun e he => ?_
          rcases mem_union.1 he with h | h
          · exact pairsAt_mono hTC d h
          · exact (mem_filter.1 h).1
        · rw [disjoint_left]
          intro e h1 h2
          exact (mem_filter.1 h2).2 (mem_pairsAt.1 h1).1
      have h2 : #((pairsAt (core A d) d).filter fun e => e.1 ∉ T) =
          ∑ v ∈ (core A d).filter (· ∉ T), deg (core A d) d v :=
        card_pairsAt_filter_fst hd fun v => v ∉ T
      have h3 : 2 * #((core A d).filter (· ∉ T)) ≤
          ∑ v ∈ (core A d).filter (· ∉ T), deg (core A d) d v := by
        rw [mul_comm, ← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun v hv => two_le_coreDeg (mem_filter.1 hv).1
      have h4 : #((core A d).filter (· ∉ T)) + #T = #(core A d) := by
        rw [← card_sdiff_add_card_eq_card hTC]
        congr 2
        ext v
        simp [mem_sdiff]
      omega
    · -- delete a vertex of degree at most one
      have hval' : ∃ u ∈ T, deg T d u < 2 := by
        by_contra hno
        exact hval fun u hu => not_lt.1 fun hlt => hno ⟨u, hu, hlt⟩
      obtain ⟨u, hu, hdeg⟩ := hval'
      have ih' := ih (T.erase u) (erase_ssubset hu) ((erase_subset _ _).trans hT)
      have h1 : #(pairsAt T d) ≤ #(pairsAt (T.erase u) d) + 2 := by
        have hsub : pairsAt T d ⊆ pairsAt (T.erase u) d ∪
            ((pairsAt T d).filter fun e => e.1 = u) ∪ ((pairsAt T d).filter fun e => e.2 = u) := by
          intro e he
          by_cases h1 : e.1 = u
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨he, h1⟩))
          · by_cases h2 : e.2 = u
            · exact mem_union_right _ (mem_filter.2 ⟨he, h2⟩)
            · have he' := mem_pairsAt.1 he
              exact mem_union_left _ (mem_union_left _ (mem_pairsAt.2
                ⟨mem_erase.2 ⟨h1, he'.1⟩, mem_erase.2 ⟨h2, he'.2.1⟩, he'.2.2⟩))
        have hc := (card_le_card hsub).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        have hf : #((pairsAt T d).filter fun e => e.1 = u) = deg T d u :=
          card_pairsAt_fiber hd hu
        have hs := card_pairsAt_filter_snd_le T d u
        omega
      have h2 : #(T.erase u) + 1 = #T := card_erase_add_one hu
      omega

end RareDistances
