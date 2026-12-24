/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiKernel
public import Mathlib.Data.Fintype.Powerset

/-! # Chi Words -/

@[expose] public section
namespace U1.Chi
open Finset
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
noncomputable section
open Classical in
/-- The subset weight `u ^ s.card` at the prescribed label sum, and zero otherwise. -/
def term (L : I → AddChar G ℝ) (c : AddChar G ℝ) (u : ℝ) (s : Finset I) : ℝ :=
  if ∑ i ∈ s, L i = c then u ^ s.card else 0
/-- Actual distinct nonempty shell subsets bearing the specified label. -/
def W (L : I → AddChar G ℝ) (c : AddChar G ℝ) (u : ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset (Finset I)).erase ∅, term L c u s

omit [Fintype I] [DecidableEq I] in
/-- Constant or signed character weights in both copies separate exactly. -/
theorem subset_square (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (s : Finset I) :
    (∑ g, ∑ k, (c g * c k) * ∏ i ∈ s, (d ^ 2 * (L i g * L i k))) =
      (d ^ 2) ^ s.card * (∑ g, c g * (∏ i ∈ s, L i g)) ^ 2 :=
  by
  simp only [prod_mul_distrib, prod_const, sq (∑ g, _), sum_mul, mul_sum]
  apply sum_congr rfl; intro g _
  apply sum_congr rfl; intro k _
  ring

theorem character_energy (d : ℝ) (L : I → AddChar G ℝ) (h : I → Bool) (c : AddChar G ℝ)
    (hc : c + c = 0) : energy (fair I) (amp d L h c) = ∑ s : Finset I, term L c (d ^ 2) s :=
  by
  classical
  rw [energy_two_copy]
  simp_rw [prod_one_add, powerset_univ, mul_sum]
  have rot (F : G → G → Finset I → ℝ) : (∑ g, ∑ k, ∑ s, F g k s) = ∑ s, ∑ g, ∑ k, F g k s :=
    (rotate_sum (fun s g k => F g k s)).symm
  rw [rot]
  simp_rw [subset_square]
  have N : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl; intro s _
  have orth := U1.mark_orthogonal c (fun i : s => L i)
  have pp (g : G) := prod_coe_sort s (fun i => L i g)
  simp only [pp, sum_coe_sort] at orth
  rw [orth]
  have eqv : c + ∑ i ∈ s, L i = 0 ↔ ∑ i ∈ s, L i = c :=
    by
    constructor
    · intro hh; exact add_left_cancel (hh.trans hc.symm)
    · intro hh; rw [hh, hc]
  simp only [eqv]; unfold term
  split_ifs <;> simp [N]

omit [Fintype G] in
theorem full_eq_W (L : I → AddChar G ℝ) (c : AddChar G ℝ) (u : ℝ) :
    (∑ s : Finset I, term L c u s) = (if c = 0 then 1 else 0) + W L c u := by
  classical
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset I))]
  simp [term, W, eq_comm]

omit [Fintype G] in
theorem W_zero_bias (L : I → AddChar G ℝ) (c : AddChar G ℝ) : W L c 0 = 0 := by
  classical
  apply sum_eq_zero; intro s hs
  have s0 : s.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
  simp [term, zero_pow s0]
end
end U1.Chi
