/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Patch
public import LeanPool.LiYau.Tree.Volume

/-! # Same-ball Poincaré under radial resistance and linear growth -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)

variable [μ.IsOpenPosMeasure]
variable [ProperSpace X] {R K : ℝ} (L : LinearGrowth μ R K)
variable {h d} (P : Radial h d)


include L P
theorem Radial.poincare (b : 0 ≤ K) : h.HasPoincare d R (4*K) := by
  intro o t ht i f l
  let S := ball o t
  have k := (isCompact_closedBall o t).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall
  obtain ⟨a,e⟩ := P.patch k l
  let g := P.resistance.rep a
  have j : g =ᵐ[μ.restrict S] f := by
    filter_upwards [ae_restrict_of_ae e,ae_restrict_of_ae (P.resistance.ae a),
      ae_restrict_mem measurableSet_ball] with x hx he m
    exact he.symm.trans (hx (subset_closure m))
  have p := ((l.locallyIntegrableOn.integrableOn_isCompact k).mono_set subset_closure)
  have G : h.localGamma d g =ᵐ[μ.restrict S] h.localGamma d f := by
    apply h.localGamma_local d isOpen_ball (c := 0)
    simpa only [add_zero] using (ae_restrict_iff' measurableSet_ball).mp j
  let W := ∫ z in S, h.localGamma d g z ∂μ
  have w : 0 ≤ W := integral_nonneg (h.localGamma_nonneg d g)
  have m : (∫⁻ z in S, ENNReal.ofReal (Real.sqrt (h.localGamma d f z)) ^ (2:ℝ) ∂μ) =
      ENNReal.ofReal W := by
    have u := (h.localGamma_energy d (P.resistance.ae a)).1.integrableOn (s := S)
    unfold W
    rw [ofReal_integral_eq_lintegral_ofReal u
      (ae_of_all _ (h.localGamma_nonneg d g))]
    apply lintegral_congr_ae
    filter_upwards [G] with x hx
    rw [← hx,ENNReal.rpow_two,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (h.localGamma_nonneg _ _ _)]
  have B := L o t ht (by linarith)
  refine (lintegral_sub_avg_le (μ := μ) (measure_ball_pos μ o ht).ne'
    (B.trans_lt ENNReal.ofReal_lt_top).ne p (g o) (p := 2) (by norm_num)).trans ?_
  have n : ∫⁻ x in S, ENNReal.ofReal |f x - g o| ^ (2:ℝ) ∂μ ≤
      ENNReal.ofReal (t*W) * μ S := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [j,ae_restrict_mem measurableSet_ball] with x hx h₁
    have r : dist o x < t := by rw [dist_comm]; exact h₁
    rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← hx,sub_sq_comm]
    exact ENNReal.ofReal_le_ofReal ((P.on_ball (P.resistance.cont _)
      (P.resistance.ae a) r).trans (mul_le_mul_of_nonneg_right r.le w))
  rw [m]
  refine (mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_left B zero_le))
    zero_le).trans_eq ?_
  rw [show (2:ℝ≥0∞)^(2:ℝ) = ENNReal.ofReal 4 by rw [ENNReal.rpow_two]; norm_num,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Tree
end
end LiYau
