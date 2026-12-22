/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.InteriorLimit
public import LeanPool.LiYau.Form.ScaledCut
public import LeanPool.LiYau.Form.PoissonCut
public import LeanPool.LiYau.Form.SolClass

/-! # The Poisson estimate for genuine local weak solutions under (iii) -/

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


theorem wbe_poisson_ae (z : X) {r : ℝ} (hr : 0 < r) (j : r ≤ R)
    {f g : X → ℝ} (q : D.WeakPoisson (ball z (2 * r)) f g)
    (a : 0 ≤ M) (b : 0 ≤ N)
    (u : ∀ᵐ y ∂μ, y ∈ ball z (2 * r) → |f y| ≤ M)
    (v : ∀ᵐ y ∂μ, y ∈ ball z (2 * r) → |g y| ≤ N) :
    ∀ᵐ y ∂μ.restrict (ball z r), √(h.localGamma d f y) ≤
      4*interiorCost c C * (M/r+r*N) := by
  apply patch_ae
  intro o ho
  have i : ball o r ⊆ ball z (2*r) := by
    intro x hx
    rw [mem_ball] at hx ho ⊢
    linarith [dist_triangle x o z]
  obtain ⟨χ,l,s,t,_⟩ := K.wbe_spatial_cut h d m hc Dbl hC W hR o hr j
  obtain ⟨w,y,p',e,k,w'⟩ := q.cut h d isOpen_ball (by positivity) s (t.trans i) a u
  have g' : ∀ᵐ x ∂μ, x ∈ ball o (r/2) → |y x| ≤ N := by
    filter_upwards [v,k] with x hx he hxo
    rw [(he hxo).2]
    exact hx (i (ball_subset_ball (by linarith : r/2 ≤ r) hxo))
  have L := K.wbe_interior_limit h d m hc Dbl hC W hR hr j p'
    (w'.mono fun _ hx hy => hx (mt (@t _) hy)) a b e g'
  refine ⟨ball o (r/8),isOpen_ball,mem_ball_self (by positivity),?_⟩
  have E := h.localGamma_local d (f:=w) (g:=f) (c:=0) (isOpen_ball (x:=o) (ε:=r/8))
    (k.mono fun _ hx hy => by rw [add_zero];exact (hx
      (ball_subset_ball (by linarith : r/8 ≤ r/2) hy)).1)
  filter_upwards [E,ae_restrict_of_ae L,ae_restrict_mem measurableSet_ball] with x hx hl hi
  rw [← hx]
  have pos : 0 ≤ interiorCost c C := by unfold interiorCost; positivity
  refine (hl hi).trans ?_
  calc
    _ = 4*interiorCost c C * (M/r+r*N/16) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right
      (by linarith [mul_nonneg hr.le b] : r*N/16 ≤ r*N) _) (by positivity)

theorem wbe_poisson [ProperSpace X] : (h.solutionClass d).PE R (4*interiorCost c C) := by
  intro z r hr j f g M N q u v
  have i : z ∈ ball z (2*r) := mem_ball_self (by positivity)
  exact K.wbe_poisson_ae h d m hc Dbl hC W hR z hr j q
    ((abs_nonneg _).trans (u z i)) ((abs_nonneg _).trans (v z i))
    (Eventually.of_forall u) (Eventually.of_forall v)

end Kernel
end
end LiYau.FormData.IsDirichlet
