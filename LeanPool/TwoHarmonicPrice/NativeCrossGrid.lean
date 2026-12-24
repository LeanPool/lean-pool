/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleTruncatedProduct
public import LeanPool.TwoHarmonicPrice.NativeMartingaleContinuousPrefix

/-! Test a stochastic sum by an arbitrary square-integrable martingale.
Only one factor needs to be frozen. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- The real-valued processes indexed by nonnegative time. -/
abbrev Proc (Ω : Type*) :=
  ℝ≥0 → Ω → ℝ

/-- Requires the product of two processes minus the proposed bracket to be a martingale. -/
def Cross (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X Y B : Proc Ω) :=
  Martingale (fun t ω => X t ω * Y t ω - B t ω) F P

omit [IsFiniteMeasure P] in
theorem Cross.flip {X Y B : Proc Ω} (h : Cross F P X Y B) : Cross F P Y X B := by
  simpa only [Cross, mul_comm] using h

theorem Cross.stop {X Y B : Proc Ω} (h : Cross F P X Y B) (y : Martingale Y F P)
    (x2 : ∀ t, MemLp (X t) 2 P) (y2 : ∀ t, MemLp (Y t) 2 P) (x : Martingale X F P) (s : ℝ≥0) :
    Cross F P (fun r => X (min r s)) Y (fun r => B (min r s)) := by
  let D : Proc Ω := fun r => Y r - Y (min r s)
  have md : Martingale D F P := y.sub (native_martingale_deterministic_stop y s)
  have m :=
    native_martingale_left_multiply_after_zero md (s := s)
      (by intro r hr; simp [D, min_eq_left hr]) (X s) (x.stronglyMeasurable s)
      (fun r => (x2 s).integrable_mul ((y2 r).sub (y2 _)))
  have a := (native_martingale_deterministic_stop h s).add m
  unfold Cross
  convert a using 1
  funext r ω
  rcases le_total r s with l | l <;> simp [D, min_eq_left l, min_eq_right l]
  ring

theorem cross_cell {X Y B : Proc Ω} (h : Cross F P X Y B) (x : Martingale X F P)
    (y : Martingale Y F P) (x2 : ∀ t, MemLp (X t) 2 P) (y2 : ∀ t, MemLp (Y t) 2 P) {s t : ℝ≥0}
    (st : s ≤ t) (Z : Ω → ℝ) (zm : StronglyMeasurable[F s] Z) {C : ℝ} (zb : ∀ ω, ‖Z ω‖ ≤ C) :
    Cross F P (nativeMartingaleTruncatedCell X Z s t) Y
      (nativeMartingaleTruncatedCell B Z s t) := by
  let R : Proc Ω := fun u ω =>
    (X (min u t) ω * Y u ω - B (min u t) ω) - (X (min u s) ω * Y u ω - B (min u s) ω)
  have mr : Martingale R F P := Martingale.sub (h.stop y x2 y2 x t) (h.stop y x2 y2 x s)
  have hz (u : ℝ≥0) (hu : u ≤ s) : R u = 0 := by
    ext ω
    simp only [R, min_eq_left hu, min_eq_left (hu.trans st), sub_self, Pi.zero_apply]
  have a :=
    native_martingale_left_multiply_after_zero mr hz Z zm
      (fun r =>
        (mr.integrable r).bdd_mul (zm.mono (F.le s)).aestronglyMeasurable
          (Eventually.of_forall zb))
  unfold Cross
  convert a using 1
  funext u ω
  simp only [R, Pi.mul_apply, nativeMartingaleTruncatedCell]
  ring

omit [IsFiniteMeasure P] in
theorem mg_sum {δ : Type*} (s : Finset δ) {X : δ → Proc Ω}
    (h : ∀ i ∈ s, Martingale (X i) F P) : Martingale (fun t ω => ∑ i ∈ s, X i t ω) F P := by
  classical
    induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using! martingale_zero ℝ F P
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem cross_grid [Fintype ι] {X B : ι → Proc Ω} {Y : Proc Ω} (x : ∀ i, Martingale (X i) F P)
    (y : Martingale Y F P) (x2 : ∀ i t, MemLp (X i t) 2 P) (y2 : ∀ t, MemLp (Y t) 2 P)
    (h : ∀ i, Cross F P (X i) Y (B i)) (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (hm : ∀ t i, StronglyMeasurable[F t] (fun ω => H t ω i)) {C : ℝ}
    (hb : ∀ t ω i, ‖H t ω i‖ ≤ C) (n : ℕ) :
    Cross F P (nativeMartingaleTruncatedGrid T H X n) Y
      (nativeMartingaleTruncatedGrid T H B n) := by
  unfold Cross
  simp only [nativeMartingaleTruncatedGrid, sum_mul, ← sum_sub_distrib]
  refine mg_sum _ fun k _ => mg_sum _ fun i _ => ?_
  exact
    cross_cell (h i) (x i) y (x2 i) y2
      (native_martingale_uniform_date_mono T n (Nat.le_succ k)) _ (hm _ i) (fun ω => hb _ ω i)

end Bridge
end C201.AppendixB.Path
