/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.RowBound
public import LeanPool.LiYau.Form.PEKernel
public import LeanPool.LiYau.LinkKernel

/-! # Same-ball Poincaré from local doubling and weak Bakry–Émery -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {M N R C : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)


/-- The constant bounding the generator of the weak-gradient cutoff. -/
def wbeCutConstant (c C : ℝ) :=
  (2 * Interval.transition_bounds.choose + Interval.transition_bounds.choose_spec.choose * C^2)
    / epsCut c C

/-- The Poincaré constant obtained from weak Bakry–Émery, doubling, and the cutoff estimate. -/
def wbePIConstant (c C : ℝ) :=
  (8 * (4 * √(PIKernel.κ0 C))) ^ 2 *
    ((c ^ 2 * exp (4 * log c * 3)) *
      (c * PIKernel.epsPI C (wbeCutConstant c C) ^ (-logb 2 c)) *
      (c ^ 2 * exp (4 * log c * 4)))

include K m
variable {c : ℝ} (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR

/-- The Poisson-estimate kernel data constructed from doubling and weak Bakry–Émery. -/
def wbePE [Nonempty X] (K : h.Kernel p) (m : h.Intrinsic d)
    (hc : 1 ≤ c) (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R) : PEKernel X :=
  K.intrinsicPE h d m (K.rowBound_wbe h d m hc Dbl hC W hR) hR W

theorem wbe_PI : PoincR0 μ (h.localGamma d) D.LocalDomain R (wbePIConstant c C) := by
  intro o r hr j V op k f l i a
  let : Nonempty X := ⟨o⟩
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicCut h d m (K.rowBound_wbe h d m hc Dbl hC W hR)
  have w : h.HasWBE d G.p R C := by
    intro t ht
    have e : G.p t = p t := K.intrinsicHeat_pos_eq h d m ht
    rw [e]
    exact W t ht
  have y := G.semigroup_PI_iii geo_step hc Dbl hC w hR o hr j op k l i a
  refine y.trans (le_of_eq ?_)
  have e : 0 ≤ PIKernel.epsPI C (G.cutC c C) := by
    unfold PIKernel.epsPI PIKernel.lamPI PIKernel.κ0; positivity
  have p₁ : 0 ≤ c ^ 2 * exp (4 * log c * 3) := by positivity
  have p₂ : 0 ≤ c * PIKernel.epsPI C (G.cutC c C) ^ (-logb 2 c) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg e _)
  rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul p₁,
    ← ENNReal.ofReal_mul (mul_nonneg p₁ p₂),← ENNReal.ofReal_mul (by positivity)]
  have z : G.cutC c C = wbeCutConstant c C := rfl
  rw [z]
  congr 2
  unfold wbePIConstant
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
