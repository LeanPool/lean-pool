/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.HarnackRadial
public import LeanPool.LiYau.Form.MeanLocal
public import LeanPool.LiYau.Form.SolClass

/-! # Parabolic Harnack for local regular solutions under condition (iii) -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel


/-- The number of mean comparison steps determined by the chosen cutoff width. -/
def meanCount (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  2 * (exists_nat_gt (meanWidth hc hC)).choose^2

/-- The Harnack comparison constant obtained by iterating the mean comparison. -/
def phiCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  meanCost hc hC ^ meanCount hc hC * meanCost hc hC ^ meanCount hc hC

omit K m hc Dbl hC W hR in
theorem phiCost_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < phiCost hc hC := by
  have H := meanCost_pos hc hC
  unfold phiCost
  positivity

omit K m hc Dbl hC W hR in
theorem mean_scale (hc : 1 ≤ c) (hC : 0 ≤ C) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ 2*meanWidth hc hC*ρ ≤ r ∧
      r ≤ meanCount hc hC*ρ ∧ 2*meanCount hc hC*ρ^2 = r^2 := by
  let N := (exists_nat_gt (meanWidth hc hC)).choose
  have i : meanWidth hc hC < N := (exists_nat_gt _).choose_spec
  have j := meanWidth_le hc hC
  have a : 0 < (N:ℝ) := by linarith
  refine ⟨r/(2*N),by positivity,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  · change r ≤ ((2*N^2:ℕ):ℝ) * _
    push_cast
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) hr.le]
  · change 2*((2*N^2:ℕ):ℝ)*_ = _
    push_cast
    field_simp

theorem wbe_phi [ProperSpace X] : (h.solutionClass d).PHI R (phiCost hc hC) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  intro s z r hr j v vt q n u hu w hw
  obtain ⟨ρ,p,l,m₀,b,e⟩ := mean_scale hc hC hr
  have u₁ := hu.1.1
  have u₂ := hu.1.2
  have w₁ := hw.1.1
  have w₂ := hw.1.2
  apply harnack_chain (meanCost_pos hc hC).le p _ hu.2 hw.2 b (by linarith) (by linarith)
  intro a t ha ht f g o ho x hx y
  have sub : Icc (a-ρ^2/2) t ×ˢ closedBall o (2*meanWidth hc hC*ρ) ⊆
      Icc (s-4*r^2) s ×ˢ closedBall z (2*r) := by
    rintro ⟨u,w⟩ ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨⟨by nlinarith [pow_le_pow_left₀ p.le l 2],by linarith⟩,mem_closedBall.mpr
      (by linarith [mem_ball.mp ho,mem_closedBall.mp h₃,dist_triangle w o z])⟩
  exact K.wbe_harnack_step h d m hc Dbl hC W hR p (by linarith) f g y
    ((h.solutionClass d).sol_mono q sub) (fun u hu w hw => n (u,w) (sub ⟨hu,hw⟩))

end Kernel
end
end LiYau.FormData.IsDirichlet
