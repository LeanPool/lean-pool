/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Coord Max -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
/-- Existence of two disjoint parts inside `S` of sizes greater than `n` with positive core
score. -/
def hasCore (G : V → V → Prop) (S : Finset V) (n : ℤ) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    n < (A.card : ℤ) ∧ n < (B.card : ℤ) ∧ 0 < score G A B n

open scoped Classical in
/-- The pair `A, B` maximizes the core potential among disjoint admissible pairs in `S`. -/
def bestCore (G : V → V → Prop) (S A B : Finset V) (n : ℤ) : Prop :=
  ∀ X Y : Finset V, X ⊆ S → Y ⊆ S → Disjoint X Y →
      n ≤ (X.card : ℤ) → n ≤ (Y.card : ℤ) → pot G X Y n ≤ pot G A B n

open scoped Classical in
theorem coord_opt (G : V → V → Prop) (S : Finset V) (n : ℤ)
    (h : hasCore G S n) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    n < (A.card : ℤ) ∧ n < (B.card : ℤ) ∧ 0 < score G A B n ∧ bestCore G S A B n := by
  let Q := (S.powerset ×ˢ S.powerset).filter (fun p =>
    Disjoint p.1 p.2 ∧ n ≤ (p.1.card : ℤ) ∧ n ≤ (p.2.card : ℤ))
  have mem : ∀ A B : Finset V, (A, B) ∈ Q ↔
      A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ n ≤ (A.card : ℤ) ∧ n ≤ (B.card : ℤ) := by
    intro A B
    simp [Q, and_assoc]
  obtain ⟨A, B, ha, hb, hd, hna, hnb, hp⟩ := h
  have hr : 0 < (A.card : ℤ) + B.card - 2 * n := by omega
  have hpos : 0 < pot G A B n := mul_pos hr hp
  have hmem := (mem A B).mpr ⟨ha, hb, hd, hna.le, hnb.le⟩
  obtain ⟨⟨X, Y⟩, hxy, hmax⟩ := Finset.exists_max_image Q (fun p => pot G p.1 p.2 n) ⟨_, hmem⟩
  obtain ⟨hx, hy, hdis, hnx, hny⟩ := (mem X Y).mp hxy
  have ht : 0 < pot G X Y n := hpos.trans_le (hmax _ hmem)
  have hp' : 0 < score G X Y n := by
    by_contra! hle
    exact (not_le_of_gt ht) (mul_nonpos_of_nonneg_of_nonpos (by omega) hle)
  have hprod : 0 < ((X.card : ℤ) - n) * ((Y.card : ℤ) - n) :=
    (err_nonneg G X Y).trans_lt (sub_pos.mp hp')
  have xlt : n < (X.card : ℤ) := by
    by_contra! hn
    rw [sub_eq_zero.mpr (le_antisymm hn hnx), zero_mul] at hprod
    omega
  have ylt : n < (Y.card : ℤ) := by
    by_contra! hn
    rw [sub_eq_zero.mpr (le_antisymm hn hny), mul_zero] at hprod
    omega
  refine ⟨X, Y, hx, hy, hdis, xlt, ylt, hp', ?_⟩
  exact fun X' Y' hx' hy' hd' hnx' hny' =>
    hmax (X', Y') ((mem X' Y').mpr ⟨hx', hy', hd', hnx', hny'⟩)

open scoped Classical in
theorem coord_bounds (α β r e : ℤ) (ha : 0 < α) (hb : 0 < β) (hr : α + β = r)
    (he : 0 ≤ e) (hep : e < α * β) :
    0 < β + (α * β - e) / (r - 1) ∧ β + (α * β - e) / (r - 1) ≤ r ∧
    e ≤ (β + (α * β - e) / (r - 1)) * (r - (β + (α * β - e) / (r - 1))) := by
  let d := (α * β - e) / (r - 1)
  have hr1 : 0 < r - 1 := by omega
  have h0 : 0 ≤ d := Int.ediv_nonneg (by omega) (by omega)
  have hd : d * (r - 1) ≤ α * β - e := Int.ediv_mul_le _ (by omega)
  have h1 : d ≤ α := by
    by_contra! hx
    have hlt := mul_lt_mul_of_pos_right hx hr1
    have hle := mul_le_mul_of_nonneg_left (show β ≤ r - 1 by omega) ha.le
    omega
  refine ⟨by omega, by omega, ?_⟩
  change e ≤ (β + d) * (r - (β + d))
  have h2 : 0 ≤ d * (2 * α - 1 - d) := mul_nonneg h0 (by omega)
  subst r
  linarith only [hd, h2]

end Fdf
