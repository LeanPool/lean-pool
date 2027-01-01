/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JetDom

/-! # Dominating all time derivatives on compact cylinders -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

open Real

theorem jet_window (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (k : ℕ) (ha : 0 < a) (ab : a < b) (bc : b < c)
    (o : X) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x ∈ closedBall o R, ∀ y,
      |iteratedDeriv k (fun u => p u x y) t| ≤ B * p c o y := by
  let ε := (c-b)/2
  have he : 0 < ε := half_pos (sub_pos.mpr bc)
  have hc := (ha.trans ab).trans bc
  obtain ⟨B,hB,E⟩ := K.jet_dom h d m hA hΛ hδ L k ha he
  refine ⟨B * ((c/a)^(A/δ) * exp (Λ*c/δ + δ*R^2/(4*ε))),by positivity,?_⟩
  intro t ht x hx y
  have i : ε ≤ c-(t+ε) := by unfold ε; linarith [ht.2]
  have lt := sub_pos.mp (he.trans_le i)
  have u := add_pos (ha.trans_le ht.1) he
  have P := K.harnack_row h d m hδ L u lt x o y
  have V := rpow_le_rpow (by positivity : 0 ≤ c/(t+ε))
    (div_le_div_of_nonneg_left hc.le ha (ht.1.trans (le_add_of_nonneg_right he.le)))
    (by positivity : 0 ≤ A/δ)
  have J := exp_le_exp.mpr (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self c u.le) hΛ) hδ.le)
    ((div_le_div_of_nonneg_left (show 0 ≤ δ * dist x o ^ 2 by positivity)
      (by positivity : 0 < 4*ε) (mul_le_mul_of_nonneg_left i (by norm_num))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hx) 2) hδ.le) (by positivity))))
  apply (E t ht.1 x y).trans
  rw [mul_assoc B,mul_comm _ (p c o y),← mul_assoc (p c o y)]
  exact mul_le_mul_of_nonneg_left (P.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left V (K.pos _ hc _ _).le) J (exp_pos _).le
      (mul_nonneg (K.pos _ hc _ _).le (by positivity)))) hB.le

omit m [CompleteSpace X] [μ.IsOpenPosMeasure] [SigmaFinite μ] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] in
theorem jet_continuous (k : ℕ) (ht : 0 < t) (x : X) :
    Continuous (fun y => iteratedDeriv k (fun u => p u x y) t) :=
  (K.point_joint k).comp_continuous (f := fun y => (t,x,y)) (by fun_prop)
    (fun _ => ⟨ht,mem_univ _⟩)
end Kernel
end
end LiYau.FormData.IsDirichlet
