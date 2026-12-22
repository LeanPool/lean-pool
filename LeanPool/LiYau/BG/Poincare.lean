/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BG.Kernel
public import LeanPool.LiYau.Form.L1Poincare

/-! # The Baudoin–Garofalo corollaries from the quoted smooth-data estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K


open scoped Manifold ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H X] [IsManifold I ∞ X] [μ.IsOpenPosMeasure]


namespace BG
omit K
/-- The time-dependent coefficient multiplying the energy in the Poincaré estimate. -/
def coeff (b R t : ℝ) := b + 2*R*t/3
/-- The dimension-dependent additive error in the short-time estimate. -/
def errorTerm (b N R t : ℝ) := N*R^2*t/6 + R*N*b/2 + N*b^2/(2*t)
/-- The time-independent factor in the Poincaré constant. -/
def delta (b : ℝ) := b + 2/3
/-- The dimension-dependent cost after choosing the comparison time. -/
def cost (b N : ℝ) := N/6 + N*b/2 + N*b^2/2
/-- The product of the two factors in the resulting Poincaré constant. -/
def A (b N : ℝ) := delta b * cost b N

variable {b N ρ : ℝ}


theorem cost_pos (j : 1 ≤ b) (n : 0 < N) : 0 < cost b N := by
  have : 0 < b := zero_lt_one.trans_le j
  unfold cost
  positivity

theorem delta_one (j : 1 ≤ b) : 1 ≤ delta b := by unfold delta;linarith

theorem control (j : 1 ≤ b) (n : 0 < N) (q : 0 ≤ ρ) (ht : 0 < t) (k : ρ * t < 1) :
    1 ≤ coeff b ρ t ∧ coeff b ρ t ≤ delta b ∧ errorTerm b N ρ t ≤ cost b N / t := by
  have u := mul_nonneg q ht.le
  refine ⟨by unfold coeff;linarith,by unfold coeff delta;linarith,?_⟩
  rw [le_div_iff₀ ht]
  have v := mul_le_mul_of_nonneg_left (pow_le_one₀ u k.le (n:=2)) n.le
  have w :=
    mul_le_mul_of_nonneg_left k.le (show 0 ≤ N*b by have := zero_lt_one.trans_le j; positivity)
  unfold errorTerm cost
  rw [add_mul,show N*b^2/(2*t)*t = N*b^2/2 by field_simp]
  nlinarith

/-- The nonvertical part of the semigroup estimate quoted in the paper
(Baudoin–Garofalo, Theorem 6.1 and (6.1)), after lowering the curvature
parameter to -R. Only smooth nonnegative densities of mass one are needed. -/
def Semigroup (p : ℝ → X → X → ℝ) (b N R : ℝ) : Prop :=
  ∀ t > 0, R*t < 1 → ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
    (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) = 1 →
      DensityEstimate h d p t (coeff b R t) (errorTerm b N R t) f

variable (m : h.Intrinsic d) [CompleteSpace X]
include K m

theorem li_yau (j : 1 ≤ b) (n : 0 < N) (q : 0 ≤ ρ)
    (l : Semigroup h d I p b N ρ) : h.HasLY d p (A b N) (A b N * ρ) (delta b) :=
  K.semigroup_LY h d I m (cost_pos j n) q (delta_one j)
    (fun _ ht k => control j n q ht k) l

theorem poincare (j : 1 ≤ b) (n : 0 < N) (q : 0 ≤ ρ)
    (l : Semigroup h d I p b N ρ) (hr : 0 < r)
    (hf : D.LocalDomain (closure (ball o r)) f) :
    let C := ballConstant (A b N) (delta b) (thetaA (A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(A b N * ρ) * r)) * ∫ x in ball o r, √(h.localGamma d f x) ∂μ := by
  have y := zero_lt_one.trans_le (delta_one j)
  have a : 0 < A b N := mul_pos y (cost_pos j n)
  exact K.poincare_one h d m a (mul_nonneg a.le q) y (li_yau h d K I m j n q l) hr hf

end BG
end Kernel
end
end LiYau.FormData.IsDirichlet
