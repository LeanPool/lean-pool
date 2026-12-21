/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedBest
public import LeanPool.FonDerFlaass.AllOrders.ShiftedOrdinary

/-! # Shifted Positive -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
theorem irreflexive_deg_bound {R : V → V → Prop} (hr : ∀ x, ¬R x x)
    (S : Finset V) (u : V) (hu : u ∈ S) : deg R S u ≤ (S.card : ℤ) - 1 := by
  have he : deg R S u = deg R (S.erase u) u := by
    unfold deg
    rw [←add_sum_erase S _ hu]
    simp [bit, hr u]
  have hd := coord_deg_le R (S.erase u) u
  have hc := card_erase_add_one hu
  omega

open scoped Classical in
theorem shiftedBest_repair {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (t s R α β : ℤ) (ht : 0 < t) (hs : s = 1 ∨ s = 2)
    (hR : R = α + β) (hRmin : 2 * s - 1 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - R) (hp : 0 < score G A B t)
    (hbest : bestCore G (A ∪ B ∪ C) A B t) :
    2 * (shiftedH3 G (A ∪ B ∪ C) t s + 6 * (C.card : ℤ) * min (arcs G A) (arcs G B)) ≤
      6 * ((R - 2 * s) * α * β - 2 * (R - s) * err G A B - 2 * t * miss G A B) +
        (6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B)) := by
  let DA := β + (α * β - err G A B) / (R - 1)
  let DB := α + (α * β - err G A B) / (R - 1)
  obtain ⟨_, _, _, _, hext⟩ := shiftedBest_setup ho hd hc t R α β hR hα hβ ha hb
    hp hbest DA DB rfl rfl
  have hcap := shiftedBest_cap ho hd t s R α β (min (arcs G A) (arcs G B))
    hs hR hRmin hα hβ ha hb hp hbest le_rfl
  have hv : 0 ≤ R - 2 * s + 1 := by omega
  have hdeg (i : V) (hi : i ∈ C) : deg (adj G) C i ≤ t - (R - 2 * s + 1) := by
    have hh := irreflexive_deg_bound (adj_symm0 ho).1 C i hi
    omega
  have hE := shiftedExterior_ordinary (adj_symm0 ho) A B C t α β (R - 2 * s + 1)
    ht hα.le hβ.le hd ha hb hv hdeg hext
  have hI := shiftedRepair_sharp ho hd hc t s α β (R - 2 * s + 1)
    (min (arcs G A) (arcs G B)) ha hb (by omega) hv
    (le_min (arcs_nonneg G A) (arcs_nonneg G B)) le_rfl hcap
  rw [←hR] at hI
  linarith only [hI, hE]

open scoped Classical in
theorem shiftedBest_Z {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B)
    (t R α β : ℤ) (hR : R = α + β) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hp : 0 < score G A B t) (hbest : bestCore G (A ∪ B ∪ C) A B t) :
    6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B) ≤ 6 * R * err G A B := by
  let DA := β + (α * β - err G A B) / (R - 1)
  let DB := α + (α * β - err G A B) / (R - 1)
  let D := max DA DB
  obtain ⟨hAb, hBb, hAd, hBd⟩ :=
    coreBestCaps ho hd t R α β hR hα hβ ha hb hp hbest DA DB rfl rfl
  have hD : 0 < D ∧ err G A B ≤ D * (R - D) := by
    rcases le_total DA DB with h | h
    · simpa only [D, max_eq_right h] using And.intro hBb.1 hBb.2.2
    · simpa only [D, max_eq_left h] using And.intro hAb.1 hAb.2.2
  have hcap (u : V) (hu : u ∈ A ∪ B) : deg (jj G A B) (A ∪ B) u ≤ D := by
    rcases mem_union.mp hu with h | h
    · exact (hAd u h).trans (le_max_left _ _)
    · exact (hBd u h).trans (le_max_right _ _)
  have hphi := corePhi_total ho hd D R hD.1 hD.2 hcap
  unfold phi2 at hphi
  have ht := core_tri6_nonneg (jj G A B) (A ∪ B)
  nlinarith only [hphi, ht]

open scoped Classical in
theorem shiftedBest_total {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (t s R α β : ℤ) (ht : 0 < t) (hs : s = 1 ∨ s = 2)
    (hR : R = α + β) (hRmin : 2 * s - 1 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - R) (hp : 0 < score G A B t)
    (hbest : bestCore G (A ∪ B ∪ C) A B t) :
    shiftedH3 G (A ∪ B ∪ C) t s + 6 * (C.card : ℤ) * min (arcs G A) (arcs G B) ≤
      3 * ((R - 2 * s) * (α * β - err G A B) - 2 * t * miss G A B) := by
  have hrep := shiftedBest_repair ho hd hc t s R α β ht hs hR hRmin hα hβ
    ha hb hC hp hbest
  have hZ := shiftedBest_Z ho hd t R α β hR hα hβ ha hb hp hbest
  nlinarith only [hrep, hZ]

end FonDerFlaassV2
