/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.FarVolume
public import LeanPool.LiYau.Form.IntrinsicB

/-! # Uniform Gaussian decay of a row and its slope on short windows -/

@[expose] public section

open Real

private theorem absorb_volume {A V B D r κ L M : ℝ} (a : 0 < A) (v : 0 < V)
    (b : 0 < B) (i : 1 ≤ B * exp (r ^ 2) * V) (l : L ≤ M) (d : 0 < D)
    (j : D * (κ + 2) ≤ 1) :
    A / V * exp (L - r^2/D) ≤ A * B * exp M * exp (-(κ+1)*r^2) := by
  have E : A / V ≤ A * (B * exp (r^2)) := by
    rw [div_le_iff₀ v,mul_assoc]
    exact le_mul_of_one_le_right a.le i
  apply (mul_le_mul_of_nonneg_right E (exp_pos _).le).trans
  rw [← mul_assoc,mul_assoc (A*B),mul_assoc (A*B),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have q : r^2 * (κ+2) ≤ r^2/D := by
    rw [le_div_iff₀ d,mul_assoc,mul_comm (κ+2)]
    exact mul_le_of_le_one_right (sq_nonneg _) j
  exact exp_le_exp.mpr (by linarith)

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

theorem far_upper (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) {κ : ℝ} (k : 0 < κ) :
    ∃ T : ℝ, 0 < T ∧ ∀ l : ℝ, 0 < l → ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc l T,
      ∀ᵐ y ∂μ, p t z y + 2 * √(h.localGamma d (p t z) y) ≤
        M * exp (-(κ+1)*dist y z ^ 2) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let C := CBmain A δ (thetaA A)
  let A₁ := GaussianKernel.CUeps A δ 1
  have hc : 0 < C := lt_of_lt_of_le one_pos (one_le_CBmain _ _ _)
  have ha : 0 < A₁ :=
    ((K.intrinsicGaussian h d m).gaussian_upper_explicit (A := A) hδ one_pos).1
  let T := 1 / (max 5 C * (κ+2))
  have pT : 0 < T := by unfold T; positivity
  refine ⟨T,pT,?_⟩
  intro l hl
  have sl := sqrt_pos.mpr hl
  obtain ⟨B,hB,E⟩ := K.far_volume h d m hA hΛ hδ L z sl
  refine ⟨A₁ * B * exp (Λ*T) + 2 * (C * (B/√l) * exp (C*Λ*T)),by positivity,?_⟩
  intro t ht
  have pt := hl.trans_le ht.1
  have st := sqrt_le_sqrt ht.1
  have V (y : X) : 0 < (μ (ball y (√t))).toReal :=
    (K.intrinsicHeat h d m).V_pos y (sqrt_pos.mpr pt)
  have F : 1 ≤ B * (μ (ball z (√t))).toReal := by simpa using E _ st z
  have D₀ (a : ℝ) (i : a ≤ max 5 C) : a*t*(κ+2) ≤ 1 := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i (by positivity)) pt.le).trans
      ((le_div_iff₀' (by positivity : 0 < max 5 C * (κ+2))).mp ht.2)
  have X₀ : (fun y => p t y z) = p t z := funext fun y => K.symm _ pt y z
  have G := K.gradient_gaussian h d m hA hΛ hδ L pt z
  rw [X₀] at G
  filter_upwards [G] with y hy
  let W := (μ (ball z (√t))).toReal * (μ (ball y (√t))).toReal
  have wp : 0 < W := mul_pos (V z) (V y)
  have J : 1 ≤ B * exp (dist y z ^ 2) * √W := by
    have H := le_mul_of_one_le_right hB.le (one_le_exp (sq_nonneg (dist y z)))
    have A₂ := F.trans (mul_le_mul_of_nonneg_right H (V z).le)
    have A₃ := one_le_mul_of_one_le_of_one_le A₂ (E _ st y)
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,Real.sq_sqrt wp.le]
    exact A₃.trans_eq (by unfold W; ring)
  have Q : 1 ≤ B / √l * exp (dist y z ^ 2) * (√t * (μ (ball z (√t))).toReal) := by
    have H := one_le_mul_of_one_le_of_one_le (E _ st z)
      (one_le_exp (sq_nonneg (dist y z)))
    simp only [dist_self,zero_pow (by decide : 2 ≠ 0),exp_zero,mul_one] at H
    apply H.trans
    have Y := mul_le_mul_of_nonneg_left ((one_le_div sl).mpr st)
      (show 0 ≤ B * (μ (ball z (√t))).toReal * exp (dist y z ^ 2) by positivity)
    convert Y using 1 <;> ring
  have U := (K.gaussian_bounds h d m hA hΛ hδ L one_pos pt z y).2
  rw [dist_comm z y,one_mul] at U
  rw [add_mul,mul_assoc (2:ℝ)]
  apply add_le_add (U.trans (absorb_volume ha (sqrt_pos.mpr wp) hB J
    (mul_le_mul_of_nonneg_left ht.2 hΛ) (by positivity) (D₀ _ (by norm_num))))
  exact mul_le_mul_of_nonneg_left (hy.trans (absorb_volume hc (mul_pos (sqrt_pos.mpr pt) (V z))
    (by positivity) Q (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc.le hΛ))
      (mul_pos hc pt) (D₀ C (le_max_right _ _)))) (by norm_num)
end Kernel
end
end LiYau.FormData.IsDirichlet
