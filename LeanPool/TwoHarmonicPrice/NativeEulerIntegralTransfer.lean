/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeEulerIntegralNoise

/-! # Passing a signed Euler recursion to the native window integral -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

/-- A signed endpoint recurrence passes to the actual drift integral and
the unique L² limit of the native noise sums. The initial lift cancels
before taking second moments. -/
theorem nativeEuler_signed_integral_of_quadratures {Ω d m : Type*} [M : MeasurableSpace Ω]
    [Fintype d] [Fintype m] (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ}
    (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (wd : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → d → ℝ)
    (Z : ℕ → Icc a b → Ω → d → ℝ) (Y : Ω → d → ℝ) (drift : (d → ℝ) → ℝ) (σ : (d → ℝ) → m → ℝ)
    (i : d) (xm : ∀ t, @Measurable Ω (d → ℝ) (F t) _ (X t))
    (zm : ∀ n t, @Measurable Ω (d → ℝ) (F t) _ (Z n t)) (xc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hu : ∀ᵐ ω ∂P, TendstoUniformly (fun n t => Z n t ω) (X · ω) atTop)
    (dc : Continuous drift) (sc : ∀ j, Continuous (fun x => σ x j)) (C Lb Ls : ℝ) (C0 : 0 ≤ C)
    (σb : ∀ x j, ‖σ x j‖ ≤ C)
    (bLip : ∀ x y, (drift x - drift y) ^ 2 ≤ Lb ^ 2 * ∑ i, (x i - y i) ^ 2)
    (sLip : ∀ x y, (∑ j, (σ x j - σ y j) ^ 2) ≤ Ls ^ 2 * ∑ i, (x i - y i) ^ 2) (N : ℕ → ℕ)
    (Np : ∀ n, 0 < N n) (Ni : Tendsto N atTop atTop)
    (nodes :
      ∀ n ω,
        Z n ⟨b, right_mem_Icc.2 ab⟩ ω i - Y ω i =
          nativeUniformDriftSum ab (Z n) drift (N n) ω +
            Real.sqrt 2 * nativeUniformWindowSum ab (Z n) σ W (N n) ω) :
    ∃! v : Lp ℝ 2 P,
      Tendsto (fun n => ∫ ω, (nativeUniformWindowSum ab X σ W (n + 1) ω - v ω) ^ 2 ∂P) atTop
          (𝓝 0) ∧
        ∀ᵐ ω ∂P,
          X ⟨b, right_mem_Icc.2 ab⟩ ω i - Y ω i =
            (∫ s in a..b, drift (X (projIcc a b ab s) ω)) + Real.sqrt 2 * v ω := by
  classical
  have xm' (t : Icc a b) : Measurable (X t) := (xm t).mono (wd.pastLe t) le_rfl
  have wm' (t : Icc a b) (j : m) : Measurable (W t · j) :=
    (wd.eval t j).mono (wd.pastLe t) le_rfl
  have cm (t : Icc a b) (j : m) : @Measurable Ω ℝ (F t) _ (fun ω => σ (X t ω) j) := by
    let : MeasurableSpace Ω := F t
    exact (sc j).measurable.comp (xm t)
  obtain ⟨v, vL2, v_unique⟩ :=
    native_uniform_window_L2_integral P ab F W wd X σ xm' (fun j => (sc j).measurable) cm xc
      sc C C0 σb
  let U n := nativeUniformWindowSum ab (Z n) σ W (N n)
  let V n := nativeUniformWindowSum ab X σ W (N n)
  let V' n := nativeUniformWindowSum ab X σ W n
  let g (ω : Ω) :=
    (X ⟨b, right_mem_Icc.2 ab⟩ ω i - Y ω i - (∫ s in a..b, drift (X (projIcc a b ab s) ω))) /
      Real.sqrt 2
  have Vfull : Tendsto (fun n => ∫ ω, (V' n ω - v ω) ^ 2 ∂P) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 vL2
  have Vlim : Tendsto (fun n => ∫ ω, (V n ω - v ω) ^ 2 ∂P) atTop (𝓝 0) := Vfull.comp Ni
  have Vm (n : ℕ) : Measurable (V n) :=
    nativeEuler_window_sum_measurable ab (N n) W wm' X σ
      (fun t j => (cm t j).mono (wd.pastLe t) le_rfl)
  have Um (n : ℕ) : Measurable (U n) :=
    nativeEuler_window_sum_measurable ab (N n) W wm' (Z n) σ
      (fun t j => (sc j).measurable.comp ((zm n t).mono (wd.pastLe t) le_rfl))
  have Vi (n : ℕ) : Integrable (fun ω => (V n ω) ^ 2) P :=
    (native_uniform_window_isometry P ab (Np n) F W wd
        (fun k j ω => σ (X (nativeUniformWindowTime ab (N n) k) ω) j) C C0 (fun k j => cm _ j)
        (fun k j ω => σb _ j)).1
  obtain ⟨UV_i, UV_lim⟩ :=
    nativeEuler_window_noise_error P ab F W wd X Z σ (fun j => (sc j).measurable) xm zm C Ls
      C0 σb sLip N Np hu
  have Vv_i (n : ℕ) : Integrable (fun ω => (V n ω - v ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq
          ((Vm n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable v))).1
      (((memLp_two_iff_integrable_sq (Vm n).aestronglyMeasurable).2 (Vi n)).sub (Lp.memLp v))
  have bd (n : ℕ) : Integrable (fun ω => 2 * (U n ω - V n ω) ^ 2 + 2 * (V n ω - v ω) ^ 2) P :=
    ((UV_i n).const_mul 2).add ((Vv_i n).const_mul 2)
  have dom (n : ℕ) (ω : Ω) :
    (U n ω - v ω) ^ 2 ≤ 2 * (U n ω - V n ω) ^ 2 + 2 * (V n ω - v ω) ^ 2 := by
    nlinarith only [sq_nonneg ((U n ω - V n ω) - (V n ω - v ω))]
  have Uv_i (n : ℕ) : Integrable (fun ω => (U n ω - v ω) ^ 2) P := by
    apply (bd n).mono' (((Um n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable v)).pow 2)
    exact
      Eventually.of_forall fun ω => by
        change ‖(U n ω - v ω) ^ 2‖ ≤ 2 * (U n ω - V n ω) ^ 2 + 2 * (V n ω - v ω) ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact dom n ω
  have Ulim : Tendsto (fun n => ∫ ω, (U n ω - v ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have ht :
      Tendsto (fun n => 2 * (∫ ω, (U n ω - V n ω) ^ 2 ∂P) + 2 * (∫ ω, (V n ω - v ω) ^ 2 ∂P))
        atTop (𝓝 0) :=
      by simpa only [mul_zero, zero_add] using (UV_lim.const_mul 2).add (Vlim.const_mul 2)
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ ht
    intro n
    have hh := integral_mono (Uv_i n) (bd n) (dom n)
    calc
      _ ≤ ∫ ω, 2 * (U n ω - V n ω) ^ 2 + 2 * (V n ω - v ω) ^ 2 ∂P := hh
      _ = _ := by
        rw [integral_add ((UV_i n).const_mul 2) ((Vv_i n).const_mul 2)]
        simp only [integral_const_mul, U, V]
  have sqrt0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have g_ae : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [xc, hu] with ω ho hω
    have driftlim := nativeEuler_drift_quadrature ab X Z drift dc bLip N Np Ni ω ho hω
    have front :=
      ((continuous_apply i).tendsto _).comp (hω.tendsto_at ⟨b, right_mem_Icc.2 ab⟩)
    have h :=
      ((front.sub (tendsto_const_nhds (x := Y ω i))).sub driftlim).div_const (Real.sqrt 2)
    apply h.congr
    intro n
    change
      (Z n ⟨b, right_mem_Icc.2 ab⟩ ω i - Y ω i -
            nativeUniformDriftSum ab (Z n) drift (N n) ω) /
          Real.sqrt 2 =
        U n ω
    rw [nodes, add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ sqrt0
  have ae :=
    nativeEuler_ae_eq_of_square_error P U g v (fun n => (Um n).aemeasurable)
      (Lp.aestronglyMeasurable v).aemeasurable Uv_i g_ae Ulim
  refine ⟨v, ⟨vL2, ?_⟩, fun q hq => v_unique q hq.1⟩
  filter_upwards [ae] with ω hw
  dsimp only [g] at hw
  have eq := (div_eq_iff sqrt0).1 hw
  linarith only [eq]

end C201.AppendixB.Path
