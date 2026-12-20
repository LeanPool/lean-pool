/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeOriginalPartitionFreezing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Signed Euler quadrature on the original physical clock -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace C201.AppendixB.Path

theorem native_uniform_physical_clock_mono {a b : ℝ} (ab : a ≤ b) (n : ℕ) :
    Monotone (nativeUniformPhysicalDate a b n) := by
  intro k l kl
  unfold nativeUniformPhysicalDate
  exact
    add_le_add (le_refl _)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast kl) (sub_nonneg.mpr ab))
        (by positivity))

@[simp]
theorem native_uniform_physical_clock_start (a b : ℝ) (n : ℕ) :
    nativeUniformPhysicalDate a b n 0 = a := by simp [nativeUniformPhysicalDate]

theorem native_uniform_physical_clock_end (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    nativeUniformPhysicalDate a b n n = b := by
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold nativeUniformPhysicalDate
  rw [mul_div_cancel_right₀ _ nz]
  ring

/-- Exact uniform left-point sum using the same order and cell durations as
the native Euler interpolation. -/
def nativeUniformDriftSum {Ω S : Type*} {a b : ℝ} (ab : a ≤ b) (X : Icc a b → Ω → S)
    (D : S → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, ((b - a) / (n : ℝ)) * D (X (nativeUniformWindowTime ab n k) ω)

private theorem uniform_left_sum_tendsto {a b : ℝ} (ab : a ≤ b) {f : ℝ → ℝ}
    (fc : Continuous f) :
    Tendsto
      (fun n : ℕ =>
        ∑ k ∈ range n, ((b - a) / (n : ℝ)) * f (nativeUniformPhysicalDate a b n k))
      atTop (𝓝 (∫ s in a..b, f s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  let e := ε / ((b - a) + 1)
  have ep : 0 < e := div_pos hp (by linarith)
  obtain ⟨δ, dp, hd⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (fc.continuousOn : ContinuousOn f (Icc a b)))
      e ep
  have mesh : Tendsto (fun n : ℕ => (b - a) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (b - a)
  filter_upwards [mesh.eventually (Iio_mem_nhds dp), eventually_gt_atTop (0 : ℕ)] with n mn np
  let T := nativeUniformPhysicalDate a b n
  let h := (b - a) / (n : ℝ)
  have hp0 : 0 ≤ h := by dsimp only [h]; positivity
  have mT := native_uniform_physical_clock_mono ab n
  have z : T 0 = a := native_uniform_physical_clock_start a b n
  have en : T n = b := native_uniform_physical_clock_end a b np
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast np.ne'
  have rate : (n : ℝ) * h = b - a := by dsimp only [h]; field_simp
  have kk (k : ℕ) (hk : k < n) : T k ∈ Icc a b := ⟨z ▸ mT (Nat.zero_le k), en ▸ mT hk.le⟩
  have cells : (∑ k ∈ range n, ∫ s in T k..T (k + 1), f s) = ∫ s in a..b, f s := by
    simpa only [z, en] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := T)
        (fun k (_ : k < n) => fc.intervalIntegrable (T k) (T (k + 1))))
  have cell_bound (k : ℕ) (hk : k < n) : ‖h * f (T k) - ∫ s in T k..T (k + 1), f s‖ ≤ e * h := by
    have hk' : k + 1 ≤ n := Nat.succ_le_of_lt hk
    have ts : T k ≤ T (k + 1) := mT (Nat.le_succ k)
    have lag : T (k + 1) - T k = h := native_uniform_physical_lag a b n k
    have const_i : IntervalIntegrable (fun _ : ℝ => f (T k)) volume (T k) (T (k + 1)) :=
      continuous_const.intervalIntegrable _ _
    have c : (∫ _s in T k..T (k + 1), f (T k)) = h * f (T k) := by simp [lag, smul_eq_mul]
    rw [← c, ← intervalIntegral.integral_sub const_i (fc.intervalIntegrable _ _)]
    have directly :
      (∀ s ∈ Set.uIoc (T k) (T (k + 1)), ‖f (T k) - f s‖ ≤ e) →
        ‖∫ s in T k..T (k + 1), (fun t => f (T k) - f t) s‖ ≤ e * |T (k + 1) - T k| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
    rw [lag, abs_of_nonneg hp0] at directly
    apply directly
    intro s hs
    rw [uIoc_of_le ts] at hs
    have sb : s ∈ Icc a b := ⟨(kk k hk).1.trans hs.1.le, hs.2.trans (en ▸ mT hk')⟩
    have dist0 : dist (T k) s < δ := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
      exact ((sub_le_sub_right hs.2 _).trans_eq lag).trans_lt mn
    simpa only [dist_eq_norm] using (hd _ (kk k hk) _ sb dist0).le
  change dist (∑ k ∈ range n, h * f (T k)) (∫ s in a..b, f s) < ε
  rw [dist_eq_norm, ← cells, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ _k ∈ range n, e * h := sum_le_sum fun k hk => cell_bound k (mem_range.mp hk)
    _ = e * (b - a) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [← mul_left_comm, rate]
    _ < ε := by
      dsimp only [e]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < b - a + 1)]
      nlinarith only [hp]

private theorem input_sq_sum_le {d : Type*} [Fintype d] (x y : d → ℝ) {r : ℝ} (r0 : 0 ≤ r)
    (hr : dist x y ≤ r) : (∑ i, (x i - y i) ^ 2) ≤ (Fintype.card d : ℝ) * r ^ 2 := by
  calc
    _ ≤ ∑ _i : d, r ^ 2 := by
      apply sum_le_sum
      intro i _
      have hi := (dist_pi_le_iff r0).1 hr i
      rw [Real.dist_eq] at hi
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) r0).2 hi
    _ = _ := by simp

/-- Pathwise convergence of drift quadrature, with the actual interval
integral as its limit and simultaneous uniform convergence of the state. -/
theorem nativeEuler_drift_quadrature {Ω d : Type*} [Fintype d] {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → d → ℝ) (Z : ℕ → Icc a b → Ω → d → ℝ) (D : (d → ℝ) → ℝ)
    (Dc : Continuous D) {L : ℝ} (Lip : ∀ x y, (D x - D y) ^ 2 ≤ L ^ 2 * ∑ i, (x i - y i) ^ 2)
    (N : ℕ → ℕ) (Npos : ∀ n, 0 < N n) (Ninf : Tendsto N atTop atTop) (ω : Ω)
    (xc : Continuous (X · ω)) (zu : TendstoUniformly (fun n t => Z n t ω) (X · ω) atTop) :
    Tendsto (fun n => nativeUniformDriftSum ab (Z n) D (N n) ω) atTop
      (𝓝 (∫ s in a..b, D (X (projIcc a b ab s) ω))) := by
  let q (n : ℕ) := nativeUniformDriftSum ab X D (N n) ω
  let p (n : ℕ) := nativeUniformDriftSum ab (Z n) D (N n) ω
  let f (s : ℝ) := D (X (projIcc a b ab s) ω)
  have fc : Continuous f := Dc.comp (xc.comp continuous_projIcc)
  have qlim : Tendsto q atTop (𝓝 (∫ s in a..b, f s)) := by
    refine ((uniform_left_sum_tendsto ab fc).comp Ninf).congr fun n => ?_
    unfold q nativeUniformDriftSum
    apply sum_congr rfl
    intro k hk
    have := native_uniform_window_time_val ab (Npos n) (mem_range.mp hk).le
    simp only [f, ← this, projIcc_val]
  have diff : Tendsto (fun n => p n - q n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let e := ε / (b - a + 1)
    have e0 : 0 < e := div_pos ep (by linarith)
    let B := L ^ 2 * (Fintype.card d : ℝ)
    have B0 : 0 ≤ B := by dsimp [B]; positivity
    let r := e / (B + 1)
    have r0 : 0 < r := div_pos e0 (by positivity)
    have set := (Metric.tendstoUniformly_iff.mp zu) r r0
    filter_upwards [set] with n h
    have w (k : ℕ) :
      ‖D (Z n (nativeUniformWindowTime ab (N n) k) ω) -
            D (X (nativeUniformWindowTime ab (N n) k) ω)‖ ≤
        e := by
      let t := nativeUniformWindowTime ab (N n) k
      have lo : dist (Z n t ω) (X t ω) ≤ r := by rw [dist_comm]; exact (h t).le
      have H :=
        (Lip (Z n t ω) (X t ω)).trans
          (mul_le_mul_of_nonneg_left (input_sq_sum_le _ _ r0.le lo) (sq_nonneg L))
      rw [← mul_assoc] at H
      have top : B * r ^ 2 ≤ e ^ 2 := by
        dsimp only [r]
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have hx : B ≤ (B + 1) ^ 2 := by nlinarith only [B0, sq_nonneg B]
        simpa only [mul_comm B, mul_comm ((B + 1) ^ 2)] using
          mul_le_mul_of_nonneg_left hx (sq_nonneg e)
      exact
        (sq_le_sq₀ (norm_nonneg _) e0.le).1
          (by simpa only [Real.norm_eq_abs, sq_abs, B] using H.trans top)
    let hstep := (b - a) / (N n : ℝ)
    have h0 : 0 ≤ hstep := by dsimp only [hstep]; positivity
    have nonzero : (N n : ℝ) ≠ 0 := by exact_mod_cast (Npos n).ne'
    have total : (N n : ℝ) * hstep = b - a := by dsimp only [hstep]; field_simp
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    change ‖p n - q n‖ < ε
    dsimp only [p, q, nativeUniformDriftSum]
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    calc
      _ ≤ ∑ _k ∈ range (N n), hstep * e := by
        apply sum_le_sum
        intro k _
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (w k) h0
      _ = e * (b - a) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [← mul_assoc, total, mul_comm]
      _ < ε := by
        dsimp only [e]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < b - a + 1)]
        nlinarith only [ep]
  simpa only [sub_add_cancel, zero_add] using diff.add qlim

/-- A pointwise almost-everywhere limit of functions with vanishing square
error is equal to the specified L² limit almost everywhere. -/
theorem nativeEuler_ae_eq_of_square_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ℕ → Ω → ℝ) (g v : Ω → ℝ)
    (fm : ∀ n, AEMeasurable (f n) P) (vm : AEMeasurable v P)
    (hi : ∀ n, Integrable (fun ω => (f n ω - v ω) ^ 2) P)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (h0 : Tendsto (fun n => ∫ ω, (f n ω - v ω) ^ 2 ∂P) atTop (𝓝 0)) :
    g =ᵐ[P] v := by
  let H (n : ℕ) (ω : Ω) := ENNReal.ofReal ((f n ω-v ω)^2)
  let G (ω : Ω) := ENNReal.ofReal ((g ω-v ω)^2)
  have gm := aemeasurable_of_tendsto_metrizable_ae' fm hc
  have Hm (n : ℕ) : AEMeasurable (H n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (((fm n).sub vm).pow_const 2)
  have Gm : AEMeasurable G P :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((gm.sub vm).pow_const 2)
  have lim : (fun ω => liminf (fun n => H n ω) atTop) =ᵐ[P] G := by
    filter_upwards [hc] with ω hw
    have h : Tendsto (fun n => H n ω) atTop (𝓝 (G ω)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hw.sub tendsto_const_nhds).pow 2)
    exact h.liminf_eq
  have mass (n : ℕ) : (∫⁻ ω, H n ω ∂P) = ENNReal.ofReal (∫ ω, (f n ω-v ω)^2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have last : Tendsto (fun n => ∫⁻ ω, H n ω ∂P) atTop (𝓝 0) := by
    simpa only [mass, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have hz : ∫⁻ ω, G ω ∂P = 0 := by
    apply bot_unique
    calc
      _ = ∫⁻ ω, liminf (fun n => H n ω) atTop ∂P := lintegral_congr_ae lim.symm
      _ ≤ liminf (fun n => ∫⁻ ω, H n ω ∂P) atTop := lintegral_liminf_le' Hm
      _ = 0 := last.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' Gm).1 hz] with ω hω
  have e : (g ω-v ω)^2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
  nlinarith only [e, sq_nonneg (g ω-v ω)]

end C201.AppendixB.Path
