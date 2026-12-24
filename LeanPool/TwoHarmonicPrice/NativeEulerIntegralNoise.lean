/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeEulerIntegralQuadrature

/-! # Mean-square transfer of same-driver native noise sums -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

/-- Measurability of the actual rectangular-factor sum on a given original grid. -/
theorem nativeEuler_window_sum_measurable {Ω S m : Type*} [M : MeasurableSpace Ω] [Fintype m]
    {a b : ℝ} (ab : a ≤ b) (n : ℕ) (W : Icc a b → Ω → m → ℝ)
    (wm : ∀ t j, Measurable (W t · j)) (X : Icc a b → Ω → S) (σ : S → m → ℝ)
    (cm : ∀ t j, Measurable (fun ω => σ (X t ω) j)) :
    Measurable (nativeUniformWindowSum ab X σ W n) := by
  unfold nativeUniformWindowSum
  exact
    measurable_fun_sum _ fun k _ =>
      measurable_fun_sum _ fun j _ => (cm _ j).mul ((wm _ j).sub (wm _ j))

/-- Under bounded Lipschitz row coefficients, uniform almost-sure convergence
of the state suffices for convergence of the difference of the sampled
noise integrals in L². All increments retain their exact common grid. -/
theorem nativeEuler_window_noise_error {Ω d m : Type*} [M : MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → d → ℝ)
    (Z : ℕ → Icc a b → Ω → d → ℝ) (σ : (d → ℝ) → m → ℝ)
    (σm : ∀ j, Measurable (fun x => σ x j)) (xm : ∀ t, @Measurable Ω (d → ℝ) (F t) _ (X t))
    (zm : ∀ n t, @Measurable Ω (d → ℝ) (F t) _ (Z n t)) (C L : ℝ) (C0 : 0 ≤ C)
    (Cb : ∀ x j, ‖σ x j‖ ≤ C)
    (sl : ∀ x y, (∑ j, (σ x j - σ y j) ^ 2) ≤ L ^ 2 * ∑ i, (x i - y i) ^ 2) (N : ℕ → ℕ)
    (Np : ∀ n, 0 < N n) (Hu : ∀ᵐ ω ∂P, TendstoUniformly (fun n t => Z n t ω) (X · ω) atTop) :
    let U n := nativeUniformWindowSum ab (Z n) σ W (N n)
    let V n := nativeUniformWindowSum ab X σ W (N n)
    (∀ n, Integrable (fun ω => (U n ω - V n ω) ^ 2) P) ∧
      Tendsto (fun n => ∫ ω, (U n ω - V n ω) ^ 2 ∂P) atTop (𝓝 0) := by
  classical
  let τ (n : ℕ) := nativeUniformWindowTime ab (N n)
  let U n := nativeUniformWindowSum ab (Z n) σ W (N n)
  let V n := nativeUniformWindowSum ab X σ W (N n)
  let h n := (b - a) / (N n : ℝ)
  let A (n k : ℕ) (j : m) (ω : Ω) := σ (Z n (τ n k) ω) j - σ (X (τ n k) ω) j
  let E (n : ℕ) (ω : Ω) := ∑ k ∈ range (N n), h n * ∑ j, (A n k j ω) ^ 2
  have h0 (n : ℕ) : 0 ≤ h n := by dsimp only [h]; positivity
  have htot (n : ℕ) : (N n : ℝ) * h n = b - a := by
    have nz : (N n : ℝ) ≠ 0 := by exact_mod_cast (Np n).ne'
    dsimp only [h]
    field_simp
  have am (n k : ℕ) (j : m) : @Measurable Ω ℝ (F (τ n k)) _ (A n k j) := by
    let : MeasurableSpace Ω := F (τ n k)
    exact ((σm j).comp (zm n (τ n k))).sub ((σm j).comp (xm (τ n k)))
  have cap (n k : ℕ) (j : m) (ω : Ω) : ‖A n k j ω‖ ≤ 2 * C := by
    apply (norm_sub_le (σ (Z n (τ n k) ω) j) (σ (X (τ n k) ω) j)).trans
    rw [two_mul]
    exact add_le_add (Cb (Z n (τ n k) ω) j) (Cb (X (τ n k) ω) j)
  have sqcap (n k : ℕ) (j : m) (ω : Ω) : (A n k j ω) ^ 2 ≤ (2 * C) ^ 2 := by
    have p := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * C)).2 (cap n k j ω)
    simpa only [Real.norm_eq_abs, sq_abs] using p
  have em (n : ℕ) : Measurable (E n) :=
    measurable_fun_sum _ fun k _ =>
      measurable_const.mul
        (measurable_fun_sum _ fun j _ => ((am n k j).mono (D.pastLe _) le_rfl).pow_const 2)
  have en (n : ℕ) (ω : Ω) : 0 ≤ E n ω :=
    sum_nonneg fun _ _ => mul_nonneg (h0 n) (sum_nonneg fun _ _ => sq_nonneg _)
  have sum_bound (n : ℕ) (ω : Ω) {B : ℝ} (bd : ∀ k, ∑ j, (A n k j ω) ^ 2 ≤ B) :
    E n ω ≤ (b - a) * B := by
    calc
      _ ≤ ∑ _k ∈ range (N n), h n * B :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bd k) (h0 n)
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, htot]
  let capE := (b - a) * ((Fintype.card m : ℝ) * (2 * C) ^ 2)
  have Eb (n : ℕ) (ω : Ω) : ‖E n ω‖ ≤ capE := by
    rw [Real.norm_of_nonneg (en n ω)]
    apply sum_bound
    intro k
    calc
      _ ≤ ∑ _j : m, (2 * C) ^ 2 := sum_le_sum fun j _ => sqcap n k j ω
      _ = _ := by simp
  have ae0 : ∀ᵐ ω ∂P, Tendsto (fun n => E n ω) atTop (𝓝 0) := by
    filter_upwards [Hu] with ω hu
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let B := (b - a) * L ^ 2 * (Fintype.card d : ℝ)
    have B0 : 0 ≤ B := by dsimp only [B]; positivity
    let r := Real.sqrt (ε / (B + 1))
    have rp : 0 < r := Real.sqrt_pos.2 (div_pos ep (by positivity))
    have rSq : r ^ 2 = ε / (B + 1) := Real.sq_sqrt (by positivity)
    filter_upwards [(Metric.tendstoUniformly_iff.mp hu) r rp] with n hn
    have bound : E n ω ≤ B * r ^ 2 := by
      calc
        _ ≤ (b - a) * (L ^ 2 * ((Fintype.card d : ℝ) * r ^ 2)) := by
          apply sum_bound
          intro k
          apply (sl _ _).trans
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
          calc
            _ ≤ ∑ _i : d, r ^ 2 := by
              apply sum_le_sum
              intro i _
              have dh := (dist_pi_le_iff rp.le).1 (hn (τ n k)).le i
              rw [dist_comm, Real.dist_eq] at dh
              simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) rp.le).2 dh
            _ = _ := by simp
        _ = _ := by dsimp only [B]; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (en n ω)]
    apply bound.trans_lt
    rw [rSq, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [ep]
  have int0 : Tendsto (fun n => ∫ ω, E n ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := P) (fun _ => capE)
        (fun n => (em n).aestronglyMeasurable) (integrable_const capE)
        (fun n => Eventually.of_forall (Eb n)) ae0
  have iso (n : ℕ) :=
    native_uniform_window_isometry P ab (Np n) F W D (A n) (2 * C) (by positivity) (am n)
      (cap n)
  have own (n : ℕ) (ω : Ω) :
    nativeAdaptedCurrent (A n) (fun k j ω => W (τ n (k + 1)) ω j - W (τ n k) ω j) (N n) ω =
      U n ω - V n ω := by
    simp only [nativeAdaptedCurrent, nativeAdaptedCell, U, V, nativeUniformWindowSum, A,
      sub_mul, sum_sub_distrib, τ]
  have eSum (n : ℕ) :
    (∑ k ∈ range (N n), h n * ∫ ω, ∑ j, (A n k j ω) ^ 2 ∂P) = ∫ ω, E n ω ∂P := by
    have ai (k : ℕ) (j : m) : Integrable (fun ω => (A n k j ω) ^ 2) P :=
      (integrable_const ((2 * C) ^ 2)).mono'
        (((am n k j).mono (D.pastLe _) le_rfl).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sqcap n k j ω)
    unfold E
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro k _
      rw [integral_const_mul]
    · intro k _
      exact (integrable_finsetSum _ fun j _ => ai k j).const_mul _
  refine ⟨fun n => ?_, int0.congr fun n => ?_⟩
  · change Integrable (fun ω => (U n ω - V n ω) ^ 2) P
    simp only [← own n]
    exact (iso n).1
  · change (∫ ω, E n ω ∂P) = ∫ ω, (U n ω - V n ω) ^ 2 ∂P
    rw [← eSum n]
    simp only [← own n]
    exact (iso n).2.symm

end C201.AppendixB.Path
