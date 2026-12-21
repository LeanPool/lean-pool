/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEPI

/-! # Interior gradient bound on the bounded generator algebra -/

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

/-- The radius fraction used to localize the weak gradient estimate in a cylinder. -/
def interiorEta (c C : ℝ) :=
  1 / (48 * (C * √(Interval.transition_bounds.choose^2 * C^2 / epsCut c C) + 1))

/-- The interior gradient comparison constant at the chosen radius fraction. -/
def interiorCost (c C : ℝ) :=
  1 + |6*(C/interiorEta c C + 2*C*interiorEta c C*(1+wbeCutConstant c C))|

theorem wbe_interior {o : X} {r : ℝ} (hr : 0 < r) (j : r ≤ R)
    {f g : X → ℝ} (l : D.BoundedLaplacian f g) (i : Measurable f) (k : Measurable g)
    (b : 0 ≤ M) (u : ∀ x ∈ ball o r, |f x| ≤ M)
    (v : ∀ᵐ x ∂μ, x ∈ ball o r → |g x| ≤ M / r ^ 2) :
    ∀ᵐ x ∂μ, x ∈ ball o (r/2) → √(h.localGamma d f x) ≤ interiorCost c C * M/r := by
  let : Nonempty X := ⟨o⟩
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.wbePE h d m hc Dbl hC W hR
  have w : h.HasWBE d G.p R C := by
    intro t ht
    rw [show G.p t = p t from K.intrinsicHeat_pos_eq h d m ht]
    exact W t ht
  obtain ⟨B,_,e⟩ := K.boundedLaplacian_slope d W hR l
  have a := G.local_grad_on geo_step hc Dbl hC w hR hr j l i k b u (by positivity) v
    (N0 := B) (e.mono fun _ hx _ => hx)
  filter_upwards [a] with x hx hxo
  rw [mem_ball,dist_comm] at hxo
  have z : (r - dist o x) * √(h.localGamma d f x) ≤
      3 * (C*M/interiorEta c C + 2*C*interiorEta c C*(r^2*(M/r^2)+wbeCutConstant c C*M)) :=
    hx (by rw [mem_ball,dist_comm];linarith)
  rw [mul_div_cancel₀ _ (by positivity : r^2 ≠ 0)] at z
  have z' := mul_le_mul_of_nonneg_right (show r/2 ≤ r - dist o x by linarith)
    (sqrt_nonneg (h.localGamma d f x))
  rw [le_div_iff₀ hr]
  unfold interiorCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_trans (le_abs_self _) (le_add_of_nonneg_left zero_le_one)) b)
  simp only [div_eq_mul_inv] at z ⊢
  linarith

end Kernel
end
end LiYau.FormData.IsDirichlet
