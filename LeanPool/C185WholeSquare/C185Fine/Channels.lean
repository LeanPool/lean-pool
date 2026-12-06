/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Fine.Reconstruction

/-!
# Channels in fine-block comparison
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace C185Fine
variable {I Y Z : Type*} [Fintype Y] [Fintype Z]

/-- A kernel has nonnegative rows, each with total mass one. -/
def Rows (K : I → Y → ℝ) : Prop := ∀ i, (∀ y, 0 ≤ K i y) ∧ ∑ y, K i y = 1

/-- Apply a kernel to an input mass by summing over input outcomes. -/
def runK (u : I → ℝ) (K : I → Y → ℝ) (y : Y) := ∑' i, u i * K i y

/-- Compose two kernels by summing over their finite intermediate outcomes. -/
def compK (K : I → Y → ℝ) (L : Y → Z → ℝ) (i : I) (z : Z) := ∑ y, K i y * L y z

private theorem rows_le {K : I → Y → ℝ} (hK : Rows K) (i y) : K i y ≤ 1 := by
  rw [← (hK i).2]
  exact single_le_sum (fun j _ => (hK i).1 j) (mem_univ y)

private theorem sumK {K : I → Y → ℝ} (hK : Rows K) {u : I → ℝ} (hu : Summable u) (y) :
    Summable (fun i => u i * K i y) := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((hK _).1 _)]
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) ((hK i).1 y))
    (fun i => mul_le_of_le_one_right (abs_nonneg _) (rows_le hK i y)) hu.abs

theorem compose_rows {K : I → Y → ℝ} {L : Y → Z → ℝ} (hK : Rows K) (hL : Rows L) :
    Rows (compK K L) := by
  intro i; refine ⟨fun z => sum_nonneg fun y _ => mul_nonneg ((hK i).1 y) ((hL y).1 z),?_⟩
  unfold compK; rw [sum_comm]; simp_rw [← mul_sum, (hL _).2,mul_one]; exact (hK i).2

omit [Fintype Z] in
theorem compose_action {K : I → Y → ℝ} {L : Y → Z → ℝ} (hK : Rows K)
    {u : I → ℝ} (hu : Summable u) : runK u (compK K L) = runK (runK u K) L := by
  funext z; unfold runK compK
  simp_rw [mul_sum,← mul_assoc]
  rw [tsum_fintype (β := Y)]
  rw [Summable.tsum_finsetSum (fun y _ => (sumK hK hu y).mul_right (L y z))]
  simp_rw [tsum_mul_right]

theorem contraction {K : I → Y → ℝ} (hK : Rows K) {u v : I → ℝ}
    (hu : Summable u) (hv : Summable v) :
    C185Poisson.tv (runK u K) (runK v K) ≤ C185Poisson.tv u v := by
  have each (y) : |runK u K y - runK v K y| ≤ ∑' i, |u i-v i| * K i y := by
    unfold runK; rw [← (sumK hK hu y).tsum_sub (sumK hK hv y)]
    simp_rw [← sub_mul]
    have h := norm_tsum_le_tsum_norm (sumK hK (hu.sub hv) y).norm
    simpa [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((hK _).1 _)] using h
  unfold C185Poisson.tv; rw [tsum_fintype]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (sum_le_sum (fun y _ => each y)).trans_eq
  rw [← Summable.tsum_finsetSum (fun y _ => sumK hK (hu.sub hv).abs y)]
  simp_rw [← mul_sum,(hK _).2,mul_one]

omit [Fintype Y] in
theorem finite_triangle [Finite Y] (a b c : Y → ℝ) :
    C185Poisson.tv a c ≤ C185Poisson.tv a b + C185Poisson.tv b c := by
  let _ : Fintype Y := Fintype.ofFinite Y
  simp only [C185Poisson.tv,tsum_fintype,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum; intro y _
  simpa using abs_add_le (a y-b y) (b y-c y)

end C185Fine
