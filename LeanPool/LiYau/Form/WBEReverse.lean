/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEPHI
public import LeanPool.LiYau.Form.WBEPE
public import LeanPool.LiYau.Form.ClassKernel
public import LeanPool.LiYau.Form.IntrinsicLY

/-! # The implication (iii) ⇒ (i) at the original radius -/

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


/-- The time derivative coefficient for the Li–Yau estimate recovered from weak Bakry–Émery. -/
def reverseDelta (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  max 1 (9 * (8 * (4*interiorCost c C) * max 1 (phiCost hc hC) *
    (1+theta0 3 (max 1 (phiCost hc hC))))^2)

/-- The inverse-time coefficient recovered from the Harnack and interior gradient estimates. -/
def reverseCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  reverseDelta hc hC * (4*theta0 3 (max 1 (phiCost hc hC)) + 16*3^2)

omit K m hc Dbl hC W hR in
theorem reverseCost_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < reverseCost hc hC := by
  have a := theta0_nonneg (b:=3) (le_max_left 1 (phiCost hc hC))
  unfold reverseCost reverseDelta
  positivity

theorem wbe_phi_one [ProperSpace X] :
    (h.solutionClass d).PHI R (max 1 (phiCost hc hC)) := by
  intro s z r hr j v vt q n u hu w hw
  refine (K.wbe_phi h d m hc Dbl hC W hR s z r hr j v vt q n u hu w hw).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (n w ?_))
  exact ⟨⟨by linarith [hw.1.1,sq_nonneg r],hw.1.2⟩,
    mem_closedBall.mpr (by linarith [mem_ball.mp hw.2])⟩

theorem wbe_to_LY :
    h.HasLY d p (4*reverseCost hc hC) (4*reverseCost hc hC/R^2) (reverseDelta hc hC) := by
  let : ProperSpace X := h.intrinsic_proper d m
  intro t ht x
  have L := (h.solutionClass d).hub_kernel hR
    (K.wbe_phi_one h d m hc Dbl hC W hR) (K.wbe_poisson h d m hc Dbl hC W hR)
    (le_max_left _ _) (by unfold interiorCost; positivity)
    (p:=p) (p':=fun s x y => iteratedDeriv 1 (fun t => p t x y) s) (x:=x)
    (fun S i => ⟨Ioi 0,univ,isOpen_Ioi,isOpen_univ,fun q hq => ⟨i q hq,mem_univ _⟩,
      K.classical_section x⟩) (fun s hs y => K.pos s hs x y) ht
  filter_upwards [L] with y hy
  change h.localGamma d (fun y => log (p t x y)) y - reverseDelta hc hC *
    (iteratedDeriv 1 (fun t => p t x y) t / p t x y) ≤ reverseCost hc hC * (4/t+1/R^2) at hy
  rw [iteratedDeriv_one] at hy
  have g : 0 ≤ reverseCost hc hC / R^2 := div_nonneg (reverseCost_pos hc hC).le (sq_nonneg _)
  simp only [div_eq_mul_inv] at hy g ⊢
  linarith

theorem wbe_local_LY {s t r : ℝ} {o : X} {v vt : ℝ → X → ℝ}
    (hr : 0 < r) (j : r ≤ R) (q : D.LocalSol (cyl t o r) v vt)
    (n : ∀ z ∈ cyl t o r, 0 < v z.1 z.2)
    (a : t - r ^ 2 / 16 < s) (b : s ≤ t) :
    ∀ᵐ y ∂μ.restrict (ball o (r/4)),
      h.localGamma d (fun y => log (v s y)) y - reverseDelta hc hC * (vt s y / v s y) ≤
        reverseCost hc hC / r^2 := by
  let : ProperSpace X := h.intrinsic_proper d m
  exact (h.solutionClass d).hub_regular
    (K.wbe_phi_one h d m hc Dbl hC W hR) (K.wbe_poisson h d m hc Dbl hC W hR)
    (le_max_left _ _) (by unfold interiorCost; positivity) hr j q n a b

end Kernel
end
end LiYau.FormData.IsDirichlet
