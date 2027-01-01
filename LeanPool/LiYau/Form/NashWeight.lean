/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Davies

/-! # Weighted L² propagation between successive diffusion radii -/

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
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {l : ℝ} {φ : X → ℝ} {v : Lp ℝ 2 μ}
namespace Kernel
variable (K : h.Kernel p)
include m

/-- The spatially weighted L² mass of the heat evolution. -/
def weightedMass (h : D.IsDirichlet) (v : Lp ℝ 2 μ) (r l : ℝ) (φ : X → ℝ) :=
  ∫ x, daviesWeight (l/r) φ x * (h.heat (r^2) v x)^2 ∂μ

omit [CompleteSpace X] in
theorem weighted_integrable (v : Lp ℝ 2 μ) (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M)
    (p : 0 ≤ l) (hr : 0 < r) :
    Integrable (fun x => daviesWeight (l/r) φ x * (h.heat (r^2) v x)^2) μ := by
  obtain ⟨_,e⟩ := h.davies_multiplier d m a b (div_nonneg p hr.le)
  exact (h.heatWeight_integral v e (pow_pos hr 2)).1

omit [CompleteSpace X] in
theorem weighted_lower (v : Lp ℝ 2 μ) (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M)
    (i : ∀ x, 0 ≤ φ x) (p : 0 ≤ l) (hr : 0 < r) :
    ‖h.heat (r^2) v‖^2 ≤ weightedMass h v r l φ := by
  obtain ⟨f,e⟩ := sq_L2 (h.heat (r^2) v) EventuallyEq.rfl
  rw [← e]
  apply integral_mono f (weighted_integrable h d m v a b p hr)
  intro x
  exact le_mul_of_one_le_left (sq_nonneg _)
    (one_le_exp (mul_nonneg (by positivity) (i x)))

omit [CompleteSpace X] in
theorem weighted_initial (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M)
    (p : 0 ≤ l) (j : ∀ᵐ x ∂μ, v x ≠ 0 → φ x = 0) (hr : 0 < r) :
    weightedMass h v r l φ ≤ exp (2*l^2)*‖v‖^2 := by
  have H := h.davies_initial d m a b (div_nonneg p hr.le) j (pow_pos hr 2)
  rw [show -(2*(l/r)^2)*r^2 = -(2*l^2) by field_simp,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at H
  exact H

omit [CompleteSpace X] in
theorem weighted_double (v : Lp ℝ 2 μ) (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M)
    (p : 0 ≤ l) (hr : 0 < r) :
    weightedMass h v r (2*l) φ ≤ exp (8*l^2)*weightedMass h v (r/2) l φ := by
  obtain ⟨T,e⟩ := h.davies_multiplier d m a b (show 0 ≤ 2*l/r by positivity)
  have f := pow_pos hr 2
  have g := pow_pos (half_pos hr) 2
  have L := h.heatWeight_antitone d m v e a (show (r/2)^2 ∈ Ioi (0:ℝ) from g) (show r^2 ∈ Ioi
    (0:ℝ) from f) (by nlinarith)
  dsimp only at L
  rw [(h.heatWeight_integral v e f).2,(h.heatWeight_integral v e g).2,
    show -(2*(2*l/r)^2)*r^2 = -(8*l^2) by field_simp;ring,
    show -(2*(2*l/r)^2)*(r/2)^2 = -(2*l^2) by field_simp,
    exp_neg,inv_mul_le_iff₀ (exp_pos _)] at L
  unfold weightedMass
  rw [show l/(r/2) = 2*l/r by ring]
  exact L.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (integral_nonneg fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (exp_pos _).le)

end Kernel
end
end LiYau.FormData.IsDirichlet
