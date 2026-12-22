/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ChainLimit
public import LeanPool.LiYau.Form.WBEReverse
public import LeanPool.LiYau.Form.Transfer
public import LeanPool.LiYau.Form.Oscillation

/-! # Elliptic regularity and weak parabolic Harnack from (iii) -/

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

theorem wbe_elliptic : D.EllipticContinuity := by
  intro z t ht a ha
  apply continuous_of_essential_oscillation
  intro o ho ε hε
  obtain ⟨s,hs,i⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds ho)
  let r := min s (min R 1)
  have hr : 0 < r := by unfold r; positivity
  have b : ball o r ⊆ ball z t := (ball_subset_ball (min_le_left _ _)).trans i
  obtain ⟨v,hv,e⟩ := K.wbe_chain_limit h d m hc Dbl hC W hR hr
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) b ha
  have x : o ∈ ball o (r/4) := mem_ball_self (by positivity)
  have H := (hv.continuousAt (isOpen_ball.mem_nhds x)).preimage_mem_nhds
    (Ioo_mem_nhds (show v o - ε/3 < v o by linarith) (show v o < v o + ε/3 by linarith))
  obtain ⟨V,l,w,k⟩ := _root_.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds x) H)
  refine ⟨V,w,k,((l.trans inter_subset_left).trans
    (ball_subset_ball (by linarith : r/4 ≤ r))).trans b,v o - ε/3,v o + ε/3,by linarith,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp e] with y hy hy'
  rw [hy (l hy').1]
  exact Ioo_subset_Icc_self (l hy').2

theorem wbe_weak_phi : D.WeakPHI R (max 1 (phiCost hc hC)) := by
  let : ProperSpace X := h.intrinsic_proper d m
  have : IsLocallyFiniteMeasure (h.intrinsicEnergy d m).μ :=
    inferInstanceAs (IsLocallyFiniteMeasure μ)
  have : (h.intrinsicEnergy d m).μ.IsOpenPosMeasure := inferInstanceAs μ.IsOpenPosMeasure
  have : (h.intrinsicEnergy d m).μ.Regular := inferInstanceAs μ.Regular
  exact weakPHI_of_regular (G:=h.intrinsicEnergy d m) (D:=D) (S:=h.solutionClass d)
    (h.intrinsic_compatible d m) h (K.wbe_elliptic h d m hc Dbl hC W hR)
    (h.accepts_regular d) (K.wbe_phi_one h d m hc Dbl hC W hR)

theorem wbe_continuous_version {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}
    (hi : IsOpen I) (ho : IsOpen U) (q : D.Weak I U u)
    (n : ∀ᵐ y ∂(volume : Measure ℝ).prod μ, y ∈ I ×ˢ U → 0 ≤ u y.1 y.2) :
    ∃ v : ℝ → X → ℝ, ContinuousOn (fun y : ℝ × X => v y.1 y.2) (I ×ˢ U) ∧
      ∀ᵐ y ∂((volume : Measure ℝ).prod μ).restrict (I ×ˢ U), u y.1 y.2 = v y.1 y.2 := by
  let : ProperSpace X := h.intrinsic_proper d m
  exact q.continuous_version h (K.wbe_weak_phi h d m hc Dbl hC W hR)
    hR (lt_of_lt_of_le one_pos (le_max_left _ _)) hi ho n

end Kernel
end
end LiYau.FormData.IsDirichlet
