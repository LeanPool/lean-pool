/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.FiniteCoding

/-! # U3 Maximal Code -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d k : ℕ} {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

omit [Nonempty M] [DecidableEq M] in
theorem expurgate_half (err : M × Bool → ℝ) (h0 : ∀ i, 0 ≤ err i) (b : ℝ) (hb : 0 ≤ b)
    (h : (∑ i, err i) ≤ 2 * (Fintype.card M : ℝ) * b) :
    ∃ f : M ↪ M × Bool, ∀ m, err (f m) ≤ 2 * b := by
  classical
  let good := univ.filter (fun i => err i ≤ 2 * b)
  have count : Fintype.card M ≤ good.card :=
    by
    by_contra! short
    let bad := univ \ good
    have cardB : Fintype.card M < bad.card :=
      by
      simp only [bad, card_sdiff, inter_univ, card_univ, Fintype.card_prod, Fintype.card_bool]
      omega
    have heavy (i) (hi : i ∈ bad) : 2 * b < err i := by
      have n := (mem_sdiff.mp hi).2
      simpa [good] using n
    have posB : bad.Nonempty := card_pos.mp (by omega)
    have bound : (∑ _i ∈ bad, 2 * b) < ∑ i, err i :=
      (sum_lt_sum_of_nonempty posB heavy).trans_le (sum_le_univ_sum_of_nonneg h0)
    simp only [sum_const, nsmul_eq_mul] at bound
    have nc : (Fintype.card M : ℝ) ≤ (bad.card : ℝ) := by exact_mod_cast cardB.le
    nlinarith [mul_le_mul_of_nonneg_right nc hb]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset count
  exact ⟨f, fun m => (mem_filter.mp (hf ⟨m, rfl⟩)).2⟩

omit [DecidableEq M] in
/-- Deterministic maximal-error one-shot achievability after halving a double-size codebook.
A tie or no surviving old decision is an abstention; all bounds refer to one actual specimen. -/
theorem maximal_report_code (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    (A : Side d k → Finset (G d)) :
    ∃ (c : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ),
      (∀ y m, D y m = 0 ∨ D y m = 1) ∧ (∀ y, ∑ m, D y m ≤ 1) ∧
      ∀ m, 1 - (∑ y, givenWrite p (c m) y * D y m) ≤
        2 * (missed p A + (2 * (Fintype.card M : ℝ) - 1) * haarMass d *
          (∑ s, sideNoise p s * (A s).card)) := by
  classical
  let b := missed p A+(2*(Fintype.card M:ℝ)-1)*haarMass d*(∑ s,sideNoise p s*(A s).card)
  obtain ⟨book,rate⟩ := attainable_report_code (M:=M × Bool) p hp hn A
  let D := uniqueReportDecoder A book
  have norm (i : M × Bool) : (∑ y : Fin (k+1) → G d,givenWrite p (book i) y)=1 :=
    givenWrite_sum p hn _ _
  let err (i : M × Bool) := 1-∑ y,givenWrite p (book i) y*D y i
  have p0 (i : M × Bool) (y : Fin (k+1) → G d) : 0≤givenWrite p (book i) y :=
    sum_nonneg fun z _ => mul_nonneg (hp z) (prod_nonneg fun _ _ => hp _)
  have d0 (y : Fin (k+1) → G d) (i : M × Bool) : 0≤D y i :=
    ((unique_valid A book y).1 i).elim (fun h => by rw [show D y i=_ from h])
      (fun h => by rw [show D y i=_ from h]; norm_num)
  have err0 (i : M × Bool) : 0≤err i := by
    apply sub_nonneg.mpr
    rw [← norm i]
    apply sum_le_sum; intro y _
    apply mul_le_of_le_one_right (p0 _ _)
    change uniqueReportDecoder A book y i≤1
    rcases (unique_valid A book y).1 i with h|h
    · rw [h]; norm_num
    · rw [h]
  have cn : (0:ℝ)<Fintype.card M := by exact_mod_cast Fintype.card_pos (α:=M)
  have two : (0:ℝ)<2*(Fintype.card M:ℝ) := by positivity
  have hrate : (∑ i,err i)≤2*(Fintype.card M:ℝ)*b := by
    change 1-(∑ i,∑ y,givenWrite p (book i) y*D y i)/(Fintype.card (M × Bool):ℝ) ≤ _ at rate
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (Fintype.card M : ℝ) 2] at rate
    rw [sub_div' two.ne',one_mul,div_le_iff₀ two] at rate
    simpa [err,b,sum_sub_distrib,mul_comm,mul_left_comm,mul_assoc] using rate
  have hb : 0≤b := by
    by_contra! neg
    have nz := mul_neg_of_pos_of_neg two neg
    have sm : 0≤∑ i,err i := sum_nonneg (fun i _ => err0 i)
    linarith
  obtain ⟨f,hf⟩ := expurgate_half err err0 b hb hrate
  refine ⟨book ∘ f,fun y m => D y (f m),fun y m => (unique_valid A book y).1 (f m),?_,hf⟩
  intro y
  calc _ = ∑ i ∈ univ.map f,D y i := (sum_map univ f (D y)).symm
       _ ≤ ∑ i,D y i := sum_le_univ_sum_of_nonneg (d0 y)
       _ ≤ _ := (unique_valid A book y).2
end
end U3
