/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreBestCaps
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordExpand
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreOuterBridge

/-! # Core Best -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
private theorem coreBest_setup {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (n r α β : ℤ) (hr : r = α + β) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β)
    (hp : 0 < score G A B n) (hbest : bestCore G (A ∪ B ∪ C) A B n)
    (DA DB : ℤ) (hDA : DA = β + (α * β - err G A B) / (r - 1))
    (hDB : DB = α + (α * β - err G A B) / (r - 1)) :
    (0 < DA ∧ DA ≤ r ∧ err G A B ≤ DA * (r - DA)) ∧
      (0 < DB ∧ DB ≤ r ∧ err G A B ≤ DB * (r - DB)) ∧
      (∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ DA) ∧
      (∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ DB) ∧
      (∀ U : Finset V, U ⊆ C →
        0 ≤ (∑ z ∈ U, 2 * outerDelta (adj G) A B n z) +
          ∑ z ∈ U, ∑ w ∈ U, outerBias (adj G) (outerType (adj G) A B) z w) := by
  obtain ⟨hAb, hBb, hAd, hBd⟩ := coreBestCaps ho hAB n r α β hr hα hβ ha hb hp hbest DA DB hDA hDB
  refine ⟨hAb, hBb, hAd, hBd, ?_⟩
  intro U hu
  simpa only [outerDelta, outerBias] using
    coord_extend G A B C n (outerType (adj G) A B) ho hAB hUC
      (by omega) (by omega) hp hbest U hu

open scoped Classical in
theorem coreBest_total {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (n r α β : ℤ) (hn : 0 < n) (hr : r = α + β) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β) (hc : (C.card : ℤ) = n - r)
    (hp : 0 < score G A B n) (hbest : bestCore G (A ∪ B ∪ C) A B n) :
    h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B) ≤
      3 * (r * α * β - r * err G A B - 2 * r * miss G A B) := by
  let DA := β + (α * β - err G A B) / (r - 1)
  let DB := α + (α * β - err G A B) / (r - 1)
  let D := max DA DB
  obtain ⟨hAb, hBb, hAd, hBd, hU⟩ :=
    coreBest_setup ho hAB hUC n r α β hr hα hβ ha hb hp hbest DA DB rfl rfl
  have hD : 0 < D ∧ D ≤ r ∧ err G A B ≤ D * (r - D) := by
    rcases le_total DA DB with h | h
    · simpa only [D, max_eq_right h] using hBb
    · simpa only [D, max_eq_left h] using hAb
  have hcapD (u : V) (hu : u ∈ A ∪ B) : deg (jj G A B) (A ∪ B) u ≤ D := by
    rcases mem_union.mp hu with h | h
    · exact (hAd u h).trans (le_max_left _ _)
    · exact (hBd u h).trans (le_max_right _ _)
  have hcap (u : V) (hu : u ∈ A ∪ B) : deg (jj G A B) (A ∪ B) u ≤ r :=
    (hcapD u hu).trans hD.2.1
  exact coreFull_total ho hAB hUC n r α β D hn hr hα.le hβ.le ha hb hc
    hcap hD.1 hD.2.2 hcapD hU

open scoped Classical in
theorem coreBest_sides {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (n r α β : ℤ) (hn : 0 < n) (hr : r = α + β) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β) (hc : (C.card : ℤ) = n - r)
    (hp : 0 < score G A B n) (hbest : bestCore G (A ∪ B ∪ C) A B n)
    (DA DB : ℤ) (hDA : DA = β + (α * β - err G A B) / (r - 1))
    (hDB : DB = α + (α * β - err G A B) / (r - 1)) :
    (2 * (h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B)) ≤
      6 * (r * α * β - 2 * r * err G A B - 2 * r * miss G A B + 2 * (DA + DB) * miss G A B)+
        3 * (phi2 (adj G) A + phi2 (adj G) B)) ∧
    DA * phi2 (adj G) A ≤ 2 * (DA ^ 2 * arcs G A + (arcs G A) ^ 2) ∧
    DB * phi2 (adj G) B ≤ 2 * (DB ^ 2 * arcs G B + (arcs G B) ^ 2) := by
  obtain ⟨hAb, hBb, hAd, hBd, hU⟩ :=
    coreBest_setup ho hAB hUC n r α β hr hα hβ ha hb hp hbest DA DB hDA hDB
  have hcap (u : V) (hu : u ∈ A ∪ B) : deg (jj G A B) (A ∪ B) u ≤ r := by
    rcases mem_union.mp hu with h | h
    · exact (hAd u h).trans hAb.2.1
    · exact (hBd u h).trans hBb.2.1
  exact ⟨coreFull_sides ho hAB hUC n r α β DA DB hn hr hα.le hβ.le ha hb hc hcap hAd hBd hU,
    corePhi_sides ho hAB DA DB hAb.1 hBb.1 hAd hBd⟩

end Fdf
