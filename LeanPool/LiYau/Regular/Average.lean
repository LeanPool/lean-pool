/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashIterate

/-! # From dyadic average bounds to essential bounds by finite nets -/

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
namespace Regularity
open Kernel
include m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel



theorem average_bound (hr : 0 < r) (j : r ≤ R) (o : X) (a : F) (p : 0 ≤ M)
    (b : ∀ x ∈ closedBall o r, ∀ k : ℕ, |⨍ y in ball x (r/2^k), D.j a y ∂μ| ≤ M) :
    ∀ᵐ y ∂μ, y ∈ ball o r → |D.j a y| ≤ M := by
  let : ProperSpace X := h.intrinsic_proper d m
  let G : BallData X := ⟨μ,inferInstance,h.intrinsic_ball_finite d m⟩
  let f := fun y => (max (|D.j a y| - M) 0)^2
  have i : Integrable f μ := by
    refine (sq_L2 (D.j a) EventuallyEq.rfl).1.mono' ?_ (Eventually.of_forall fun y => ?_)
    · have l := (Lp.stronglyMeasurable (D.j a)).measurable
      unfold f
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f y from sq_nonneg _),← sq_abs (D.j a y)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg _)) _
  have n : ∀ᵐ y ∂μ, 0 ≤ f y := Eventually.of_forall fun _ => sq_nonneg _
  have z (k : ℕ) : (∫ y in ball o r, f y ∂μ) ≤ C*(r/2^k)^2*(c^3 * D.energy a a) := by
    let s := r/2^k
    have l : 0 < s := by unfold s; positivity
    have w : s ≤ R := (div_le_self hr.le (one_le_pow₀ (by norm_num))).trans j
    obtain ⟨S,hs,hp,q⟩ := finite_net o r l
    have u (x : X) (hx : x ∈ S) : (∫ y in ball x s, f y ∂μ) ≤
        C*s^2 * ∫ y in ball x s, h.formGamma d a y ∂μ := by
      let : IsFiniteMeasure (μ.restrict (ball x s)) :=
        isFiniteMeasure_restrict.mpr (h.intrinsic_ball_finite d m x s).ne
      refine le_trans ?_ (P.real h d hC l w x a (h.intrinsic_ball_finite d m x s))
      let A := ⨍ y in ball x s, D.j a y ∂μ
      apply integral_mono i.integrableOn (((Lp.memLp (D.j a)).restrict (ball x s)
        |>.sub (memLp_const A)).integrable_sq)
      intro y
      change f y ≤ (D.j a y - A)^2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le
        ((sub_le_sub_left (b x (hs hx) k) _).trans (abs_sub_abs_le_abs_sub _ _))
        (abs_nonneg _)) _
    refine (G.net_cover_integral q i n).trans ((Finset.sum_le_sum u).trans ?_)
    rw [← Finset.mul_sum,← h.formGamma_mass d]
    exact mul_le_mul_of_nonneg_left (G.net_integral hc Dbl l w hp
      (h.formGamma_integrable d a) (Eventually.of_forall (h.formGamma_nonneg d a))) (by positivity)
  have lim : Tendsto (fun k : ℕ => r/2^k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have g : (∫ y in ball o r, f y ∂μ) ≤ 0 := by
    simpa using ge_of_tendsto' (((lim.pow 2).const_mul C).mul_const (c^3 * D.energy a a)) z
  have e := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae n) i.integrableOn).mp
    (le_antisymm g (integral_nonneg (fun _ => sq_nonneg _)))
  rw [← ae_restrict_iff' measurableSet_ball]
  filter_upwards [e] with y hy
  exact sub_nonpos.mp ((le_max_left _ _).trans (sq_eq_zero_iff.mp hy).le)

end Regularity
end
end LiYau.FormData.IsDirichlet
