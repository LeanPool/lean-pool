/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Modular
public import LeanPool.LiYau.Group.WBE
public import LeanPool.LiYau.Form.IntrinsicBF

/-! # Scale-invariant Li–Yau and the first-power gradient bound on doubling groups -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable {w : Lp ℝ 2 μ} {U : Set X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
include m
variable [IsIsometricSMul X X] (hc : 1 ≤ c) (Dbl : ∀ r > 0, VolumeBound μ r c)
include hc Dbl

/-- The coefficient of the time derivative in the group Li–Yau estimate. -/
def groupDelta (hc : 1 ≤ c) := reverseDelta hc (gradL1Cost_pos hc).le
/-- The coefficient of inverse time in the group Li–Yau estimate. -/
def groupA (hc : 1 ≤ c) := 4*reverseCost hc (gradL1Cost_pos hc).le
/-- The semigroup bound derived from the group Li–Yau constants. -/
def groupCost (hc : 1 ≤ c) := CBmain (groupA hc) (groupDelta hc) (thetaA (groupA hc))

omit K m L Dbl in
theorem groupA_pos : 0 < groupA hc :=
  mul_pos (by norm_num) (reverseCost_pos hc _)

omit K m L Dbl in
theorem groupDelta_one : 1 ≤ groupDelta hc := le_max_left _ _

omit K m L Dbl in
theorem groupCost_one : 1 ≤ groupCost hc := one_le_CBmain _ _ _

omit K L hc in
theorem group_right : μ.IsMulRightInvariant := by
  let : μ.IsHaarMeasure := ⟨⟩
  exact right_of_doubling (h.intrinsic_ball_finite d m 1) Dbl

theorem group_LY : h.HasLY d p (groupA hc) 0 (groupDelta hc) := by
  let : μ.IsMulRightInvariant := group_right d m Dbl
  apply (K.LY_all_scales h d m (groupA_pos hc)).mp
  intro R hR
  exact K.wbe_to_LY h d m hc (Dbl R hR) (gradL1Cost_pos hc).le
    (K.group_wbe d L m hc (Dbl R hR) hR) hR

theorem group_gradient (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, √(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
      groupCost hc * ∫ y, p t x y * √(h.localGamma d f y) ∂μ := by
  have q := K.gradient_domain h d m (groupA_pos hc) le_rfl
    (zero_lt_one.trans_le (groupDelta_one hc)) (K.group_LY d L m hc Dbl) ht e
  simp only [zero_mul,mul_zero,exp_zero,mul_one] at q
  have u := zero_le_one.trans (groupCost_one hc)
  filter_upwards [q] with x hx
  have i : Integrable (fun y => p t x y * √(h.localGamma d f y)) μ := (K.mem ht x).integrable_mul
    ((Lp.memLp _).ae_eq (h.formSlope_rep d e))
  have b (y) := mul_nonneg (K.pos _ ht x y).le (sqrt_nonneg (h.localGamma d f y))
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg u (integral_nonneg b))).mp
  rw [ENNReal.ofReal_mul u,ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall b)]
  simp_rw [ENNReal.ofReal_mul (K.pos _ ht x _).le]
  exact hx

end Kernel
end
end LiYau.FormData.IsDirichlet
