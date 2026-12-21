/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEPI
public import LeanPool.LiYau.Form.LargeCut

/-! # Cutoffs with separate scale bounds on slope and generator -/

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


/-- The energy slope bound for the scaled cutoff built from the weak gradient estimate. -/
def wbeCutSlope (c C : ℝ) :=
  √(Interval.transition_bounds.choose^2 * C^2 / epsCut c C)

theorem wbe_spatial_cut (o : X) {r : ℝ} (hr : 0 < r) (j : r ≤ R) :
    ∃ χ l, h.SpatialCut d o (r/2) (max (wbeCutConstant c C/r^2) (wbeCutSlope c C/r)) χ l ∧
      tsupport χ ⊆ ball o r ∧
      (∀ᵐ x ∂μ, |l x| ≤ wbeCutConstant c C/r^2) ∧
      ∀ᵐ x ∂μ, √(h.localGamma d χ x) ≤ wbeCutSlope c C/r := by
  let : Nonempty X := ⟨o⟩
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.wbePE h d m hc Dbl hC W hR
  have w : h.HasWBE d G.p R C := by
    intro t ht
    rw [show G.p t = p t from K.intrinsicHeat_pos_eq h d m ht]
    exact W t ht
  obtain ⟨χ,e,u,v,k,s,l,_,q⟩ := G.rev_cut geo_step hc Dbl hC w hR o r hr j
  obtain ⟨g,i,_,a⟩ := (show D.GeneratorBound χ (wbeCutConstant c C/r^2) from l.1).laplacian
  have b : ∀ᵐ x ∂μ, √(h.localGamma d χ x) ≤ wbeCutSlope c C/r := by
    filter_upwards [q] with x hx
    refine (sqrt_le_sqrt hx).trans ?_
    rw [sqrt_div' _ (sq_nonneg _),sqrt_sq hr.le]
    exact le_rfl
  exact ⟨χ,g,⟨e,u,v,k,i,a.mono fun _ hx => hx.trans (le_max_left _ _),
    b.mono fun _ hx => hx.trans (le_max_right _ _)⟩,s,a,b⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
