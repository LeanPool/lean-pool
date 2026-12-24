/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEElliptic
public import LeanPool.LiYau.Form.LocalFoundations

/-! # Local Li–Yau for integrated weak solutions of the original form -/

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

theorem wbe_locLY [ProperSpace X] :
    (h.solutionClass d).LocLY R (reverseCost hc hC) (reverseDelta hc hC) :=
  fun _ _ _ hr j _ _ q n _ a b => K.wbe_local_LY h d m hc Dbl hC W hR hr j q n a b

theorem wbe_HG [ProperSpace X] :
    (h.solutionClass d).CondHG R 3 (max 1 (phiCost hc hC))
      (8*(4*interiorCost c C)*max 1 (phiCost hc hC)*(1+theta0 3 (max 1 (phiCost hc hC)))) (1/8) :=
  (h.solutionClass d).HG_of_PHI_PE (K.wbe_phi_one h d m hc Dbl hC W hR)
    (K.wbe_poisson h d m hc Dbl hC W hR) (le_max_left _ _) (by unfold interiorCost; positivity)

theorem wbe_weak_local_LY {s r : ℝ} {o : X} {u : ℝ → X → ℝ} (hr : 0 < r)
    (j : r ≤ R) (hu : D.Cylinder s o r u) :
    ∃ (v : ℝ → X → ℝ) (w g : ℝ × X → ℝ),
      D.Weak (Ioo (s-r^2) s) (ball o r) v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod μ).restrict (ocyl s o r), u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s o r) ∧
      (∀ q ∈ ocyl s o r, 0 < v q.1 q.2) ∧
      ContinuousOn w (ocyl s o r) ∧
      (∀ q ∈ ocyl s o r, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
      Measurable g ∧ LogVersion (h.intrinsicEnergy d m) (Ioo (s-r^2) s) (ball o r) v g ∧
      (∀ J ⊆ ocyl s o r, IsCompact J → IntegrableOn g J ((volume : Measure ℝ).prod μ)) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod μ).restrict (ocyl s o (r/4)),
        g q - reverseDelta hc hC * (w q / v q.1 q.2) ≤ reverseCost hc hC/r^2 := by
  let : ProperSpace X := h.intrinsic_proper d m
  have : IsLocallyFiniteMeasure (h.intrinsicEnergy d m).μ :=
    inferInstanceAs (IsLocallyFiniteMeasure μ)
  have : (h.intrinsicEnergy d m).μ.IsOpenPosMeasure := inferInstanceAs μ.IsOpenPosMeasure
  have : (h.intrinsicEnergy d m).μ.Regular := inferInstanceAs μ.Regular
  exact (h.intrinsicEnergy d m).transfer_local (S:=h.solutionClass d) (D:=D) rfl rfl
    (h.intrinsic_compatible d m) h (h.accepts_regular d) hR (le_max_left _ _)
    (K.wbe_elliptic h d m hc Dbl hC W hR) (K.wbe_phi_one h d m hc Dbl hC W hR)
    (K.wbe_locLY h d m hc Dbl hC W hR) s o r hr j u hu

end Kernel
end
end LiYau.FormData.IsDirichlet
