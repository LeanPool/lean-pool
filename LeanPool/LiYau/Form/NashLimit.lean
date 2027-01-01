/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BallAverage

/-! # Exponentially weighted L² control of heat kernel rows from doubling and Poincaré -/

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
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

variable {n : ℕ} {l ε : ℝ} {φ : X → ℝ} {v : Lp ℝ 2 μ}

variable (J : HeatNash h R c C)
include J in
omit P in
theorem nash_weighted_from_heat (pε : 0 < ε) (u : ε ≤ 1) (hl : 1 ≤ l)
    (q : (exp (2 * l * n) * (4 * C * ε ^ 2 * c ^ 3) +
      exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1))) * c ≤ 1 / 2)
    (hr : 0 < r) (j : r ≤ R) (o : X) :
    (∫⁻ x, ENNReal.ofReal (exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2) ∂μ) ≤
      ENNReal.ofReal (nashBase c l ε n / (μ (ball o r)).toReal) := by
  let s := fun k : ℕ => r/2^k
  let φ := fun (k : ℕ) (x : X) => max (min (dist x o) (n*r+k) - s k) 0
  let g := fun k => h.heat (r^2) (ballInput h d m o (s k))
  let V := fun k => (μ (ball o (s k))).toReal
  let f := fun k x => ENNReal.ofReal (daviesWeight (l/r) (φ k) x * (g k x / V k)^2)
  have p₀ (k : ℕ) : 0 < s k := by unfold s; positivity
  have v₀ (k : ℕ) : 0 < V k := (K.intrinsicShort h d m).V_pos o (p₀ k)
  have lim : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have a (k : ℕ) : LipschitzWith 1 (φ k) := by
    apply LipschitzWith.max_const
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_sub_right]
    exact ((LipschitzWith.dist_left o).min_const _).dist_le_mul x y
  have b (k : ℕ) (x : X) : φ k x ≤ n*r+k :=
    max_le ((sub_le_self _ (p₀ k).le).trans (min_le_right _ _)) (by positivity)
  have z (k : ℕ) : Measurable (f k) := by
    have H := (a k).continuous.measurable
    have I : Measurable (fun x => g k x) := (Lp.stronglyMeasurable _).measurable
    exact ((measurable_const.mul H).exp.mul ((I.div_const _).pow_const _)).ennreal_ofReal
  have e : (fun x => ENNReal.ofReal (exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2)) =ᵐ[μ]
      fun x => liminf (fun k => f k x) atTop := by
    filter_upwards [K.ballInput_limit h d m (pow_pos hr 2) o p₀ lim] with x hx
    have L : Tendsto (fun k => φ k x) atTop (𝓝 (dist x o)) := by
      have l' : Tendsto (fun k => max (dist x o - s k) 0) atTop (𝓝 (dist x o)) := by
        simpa [max_eq_left dist_nonneg] using
          ((lim.const_sub (dist x o)).max (tendsto_const_nhds (x:=(0:ℝ))))
      apply l'.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x o))]
        with k hk
      unfold φ
      rw [min_eq_left (by linarith [show 0 ≤ n*r by positivity] : dist x o ≤ n*r+k)]
    have exponential := (Real.continuous_exp.tendsto _).comp (L.const_mul (2 * (l / r)))
    exact ((ENNReal.continuous_ofReal.tendsto _ |>.comp
      (exponential.mul (hx.pow 2))).liminf_eq).symm
  rw [lintegral_congr_ae e]
  apply (lintegral_liminf_le z).trans
  refine liminf_le_of_le (h:=?_)
  intro B hB
  obtain ⟨k,hk⟩ := hB.exists
  apply hk.trans
  have H := nash_iterate_from_heat h d m hc Dbl hC J pε u hl q (a k) (b k)
    (fun _ => le_max_right _ _) (o:=o) (fun x => max_le ((sub_le_self _ (p₀ k).le).trans
      (min_le_left _ _)) dist_nonneg) k hr j (s:=s k) rfl
    (fun x hx => max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans (mem_ball.mp hx).le)))
    (fun x => le_max_of_le_left (sub_le_sub_right
      (min_le_min_left _ (le_add_of_nonneg_right (Nat.cast_nonneg k))) _))
  have I := weighted_integrable h d m (ballInput h d m o (s k)) (a k) (b k)
    (zero_le_one.trans hl) hr
  have Z (x : X) : f k x = ENNReal.ofReal
      (daviesWeight (l/r) (φ k) x * (g k x)^2 / (V k)^2) := by
    unfold f
    rw [div_pow,mul_div_assoc]
  simp_rw [Z]
  have U : Integrable (fun x => daviesWeight (l/r) (φ k) x * g k x ^ 2 / V k ^ 2) μ :=
    I.div_const ((V k)^2)
  rw [← ofReal_integral_eq_lintegral_ofReal U
    (Eventually.of_forall fun x => div_nonneg
      (mul_nonneg (exp_pos _).le (sq_nonneg _)) (sq_nonneg _)),integral_div]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos (v₀ k) 2),div_mul_eq_mul_div]
  exact H

theorem nash_weighted (pε : 0 < ε) (u : ε ≤ 1) (hl : 1 ≤ l)
    (q : (exp (2 * l * n) * (4 * C * ε ^ 2 * c ^ 3) +
      exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1))) * c ≤ 1 / 2)
    (hr : 0 < r) (j : r ≤ R) (o : X) :
    (∫⁻ x, ENNReal.ofReal (exp (2*(l/r)*dist x o) * p (r^2) o x ^ 2) ∂μ) ≤
      ENNReal.ofReal (nashBase c l ε n / (μ (ball o r)).toReal) :=
  K.nash_weighted_from_heat h d m hc Dbl hC (heat_nash_of_pi h d m hc Dbl hC P) pε u hl q hr j o

end Kernel
end
end LiYau.FormData.IsDirichlet
