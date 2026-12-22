/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.LocalWBE
public import LeanPool.LiYau.Form.IntrinsicBF

/-! # The Li–Yau and first-power gradient bounds under local doubling -/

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
variable [IsIsometricSMul X X] (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include hc Dbl
open ShortTimeKernel

/-- The time-derivative coefficient for the local group Li–Yau estimate. -/
def localGroupDelta (hc : 1 ≤ c) := reverseDelta hc (modularCost_pos hc).le
/-- The inverse-time coefficient for the local group Li–Yau estimate. -/
def localGroupA (hc : 1 ≤ c) := 4*reverseCost hc (modularCost_pos hc).le
/-- The semigroup gradient cost derived from the local group constants. -/
def localGroupCost (hc : 1 ≤ c) := CBmain (localGroupA hc) (localGroupDelta hc) (thetaA
  (localGroupA hc))

omit K m L Dbl in
theorem localGroupA_pos : 0 < localGroupA hc :=
  mul_pos (by norm_num) (reverseCost_pos hc _)

omit K m L Dbl in
theorem localGroupDelta_one : 1 ≤ localGroupDelta hc := le_max_left _ _

omit K m L Dbl in
theorem localGroupCost_one : 1 ≤ localGroupCost hc := one_le_CBmain _ _ _

theorem group_local_LY (hR : 0 < R) :
    h.HasLY d p (localGroupA hc) (localGroupA hc/R^2) (localGroupDelta hc) := by
  exact K.wbe_to_LY h d m hc Dbl (modularCost_pos hc).le
    (K.group_local_wbe d L m hc Dbl hR) hR

theorem group_local_gradient (hR : 0 < R) (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, √(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
      localGroupCost hc * exp (localGroupCost hc * (localGroupA hc/R^2*t)) * ∫ y, p t x y
        * √(h.localGamma d f y) ∂μ := by
  have q := K.gradient_domain h d m (localGroupA_pos hc) (div_nonneg (localGroupA_pos hc).le
    (sq_nonneg _))
    (zero_lt_one.trans_le (localGroupDelta_one hc)) (K.group_local_LY d L m hc Dbl hR) ht e
  have u := mul_nonneg (zero_le_one.trans (localGroupCost_one hc))
    (exp_pos (localGroupCost hc * (localGroupA hc/R^2*t))).le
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
