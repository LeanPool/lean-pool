/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPieces
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordExistence
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreBest
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterDeficit
public import LeanPool.FonDerFlaass.MultipleOfThree.SmallBridge

/-! # Coord Core -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_conditional (V : Type) : coordConditional V := by
  intro G S n ho hs h
  obtain ⟨A, B, C, r, α, β, hu, hd, hc, hn, hr, hα, hβ, ha, hb, hC, hp, hbest⟩ :=
    coord_pieces S n hs h
  subst S
  have htot := coreBest_total ho hd hc n r α β hn hr hα hβ ha hb hC hp hbest
  refine ⟨A, B, subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left, hd, by omega, by omega, hp, ?_⟩
  exact coord_pot_bound A B C n r α β ha hb hC hr hα hβ htot

open scoped Classical in
/-- The directed finite-core inequality used in the divisible-order proof. -/
def coordDirected (V : Type) : Prop :=
  ∀ (G : V → V → Prop) (A B : Finset V) (r : ℤ),
    oriented G → clean G → Disjoint A B → 2 ≤ r → r ≤ (A.card : ℤ) → r ≤ (B.card : ℤ) →
    (3 * qsum G (A ∪ B) r ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B -
      3 * ((A.card : ℤ) + (B.card : ℤ) - 2) * arcs G B) ∧
    (6 * qsum G (A ∪ B) r ≥ 2 * r * (r - 1) * (2 * r - 1) - 12 * (r - 1) * err G A B -
      6 * ((A.card : ℤ) - 2) * arcs G B - 3 * phi2 (adj G) B)

open scoped Classical in
theorem coord_complete (hdir : coordDirected V) (S : Finset V) (G : V → V → Prop)
    (n : ℤ) (ho : oriented G) (hclean : clean G) (hs : (S.card : ℤ) = 3 * n) :
    h3 G S n ≤ 3 * deficit G S n := by
  by_cases hpos : 0 < h3 G S n
  swap
  · have he := deficit_nonneg G S n
    omega
  have h := coord_positive coord_conditional S n hs G ho hpos
  obtain ⟨A, B, C, r, α, β, hu, hd, hc, hn, hr, hα, hβ, ha, hb, hC, hp, hbest⟩ :=
    coord_pieces S n hs h
  subst S
  let DA := β + (α * β - err G A B) / (r - 1)
  let DB := α + (α * β - err G A B) / (r - 1)
  have he : err G A B < α * β := by
    rw [score, ha, hb] at hp
    linarith only [hp]
  have hr2 : 2 ≤ r := by omega
  have hra : r ≤ (A.card : ℤ) := by omega
  have hrb : r ≤ (B.card : ℤ) := by omega
  have htot := coreBest_total ho hd hc n r α β hn hr hα hβ ha hb hC hp hbest
  obtain ⟨hside, hpa, hpb⟩ :=
    coreBest_sides ho hd hc n r α β hn hr hα hβ ha hb hC hp hbest DA DB rfl rfl
  obtain ⟨hQ0, hGQ, hΔ, hJ⟩ := deficit_chain ho hd hc n r α β ha hb hC hr.symm
  obtain ⟨hqB, hQB⟩ := hdir G A B r ho hclean hd hr2 hra hrb
  obtain ⟨hqA, hQA⟩ := hdir G B A r ho hclean hd.symm hr2 hrb hra
  rw [union_comm B A, coord_err_swap G B A] at hqA hQA
  rw [show (B.card : ℤ) + A.card - 2 = 2 * n + r - 2 by omega] at hqA
  rw [show (A.card : ℤ) + B.card - 2 = 2 * n + r - 2 by omega] at hqB
  rw [hb] at hQA
  rw [ha] at hQB
  have hQ1 : 3 * qsum G (A ∪ B) r ≥
      r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B - 3 * (2 * n + r - 2) * min (arcs G A)
        (arcs G B) := by
    rcases le_total (arcs G A) (arcs G B) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  exact allScalar n r α β (arcs G A) (arcs G B) (miss G A B) (err G A B) DA DB
    (phi2 (adj G) A) (phi2 (adj G) B) (h3 G (A ∪ B ∪ C) n) (qsum G (A ∪ B) r)
    (3 * n ^ 2 - arcs G (A ∪ B ∪ C)) (deficit G (A ∪ B ∪ C) n)
    (by omega) hr2 hα hβ hr.symm (arcs_nonneg G A) (arcs_nonneg G B)
    (miss_nonneg G A B) rfl he rfl rfl hpa hpb htot hside hQ0 hQ1 hQA hQB
    hΔ hGQ (deficit_nonneg G _ _) hJ

end Fdf
