/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Step1

/-!
# Lemma `weighted-heat-Poincare`

* `step1`: Step 1, `(16δ)⁻¹ ∫ Wφρ ≤ √(Ct) ∫ρ√Γ(f) + (√C + C₀) ∫ φρ/W` (limit `ℓ → ∞` of
  `step1_cut`, monotone convergence).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

lemma cutoff_mono_ell {X : Type*} [MetricSpace X] (o : X) {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ)
    (h : ℓ ≤ ℓ') (z : X) : cutoff o ℓ ℓ z ≤ cutoff o ℓ' ℓ' z := by
  unfold cutoff
  have hℓ' : 0 < ℓ' := by linarith
  have h1 : infDist z (ball o ℓ') ≤ infDist z (ball o ℓ) :=
    infDist_le_infDist_of_subset (ball_subset_ball h) ⟨o, mem_ball_self hℓ⟩
  have h2 : infDist z (ball o ℓ') / ℓ' ≤ infDist z (ball o ℓ) / ℓ :=
    calc infDist z (ball o ℓ') / ℓ' ≤ infDist z (ball o ℓ) / ℓ' :=
          div_le_div_of_nonneg_right h1 hℓ'.le
      _ ≤ infDist z (ball o ℓ) / ℓ := div_le_div_of_nonneg_left infDist_nonneg hℓ h
  exact max_le_max (by linarith) le_rfl

namespace WKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : WKernel X)

/-- **Step 1** of Lemma `weighted-heat-Poincare` (paper (weighted-Poincare-before)), with
`c = 1/(16δ)`, `W = 1 + d(x,·)/√t`, `φ = |f - a|`, `ρ = p_t(x,·)`, for bounded measurable
`f ∈ 𝓕_loc(X)` and `Λt ≤ 1`. -/
theorem step1 {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {x : X} {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) (a : ℝ) :
    ENNReal.ofReal (1 / (16 * δ)) * ∫⁻ z, ENNReal.ofReal (
        (1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z) ∂G.μ ≤
      ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t) *
          ∫⁻ z, ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) ∂G.μ +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) + (1 / (8 * δ) + (5 * A + 1) / δ)) *
          ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) ∂G.μ := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hW1 : ∀ z, 1 ≤ 1 + dist x z / Real.sqrt t := fun z => by
    have := div_nonneg (dist_nonneg (x := x) (y := z)) hs.le; linarith
  have hWm : Measurable fun z => 1 + dist x z / Real.sqrt t :=
    measurable_const.add ((continuous_const.dist continuous_id).measurable.div_const _)
  have hφm : Measurable fun z => |f z - a| := (hfm.sub_const a).abs
  set R := ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t) *
          ∫⁻ z, ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) ∂G.μ +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) + (1 / (8 * δ) + (5 * A + 1) / δ)) *
          ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) ∂G.μ
    with hR
  set Φ := ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z) ∂G.μ with hΦ
  -- `Φ < ∞`
  have hΦfin : Φ ≠ ⊤ := by
    have hpi := G.integrable t ht x
    have h1 : Φ ≤ ∫⁻ z, ENNReal.ofReal ((Mf + |a|) * G.p t x z) ∂G.μ := by
      refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
      have : |f z - a| ≤ Mf + |a| := (abs_sub _ _).trans (by linarith [hMf z])
      exact mul_le_mul_of_nonneg_right this (G.pos t ht x z).le
    have nonnegative : ∀ z, 0 ≤ (Mf + |a|) * G.p t x z := fun z =>
      mul_nonneg (by linarith [hMf z, abs_nonneg (f z), abs_nonneg a]) (G.pos t ht x z).le
    rw [← ofReal_integral_eq_lintegral_ofReal (hpi.const_mul _)
      (Eventually.of_forall nonnegative)] at h1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  -- the cut-off integrands
  set fn : ℕ → X → ℝ≥0∞ := fun n z => ENNReal.ofReal (cutoff x ((n : ℝ) + 1) ((n : ℝ) + 1) z *
    (1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z) with hfn
  have hcut : ∀ n : ℕ, ENNReal.ofReal (1 / (16 * δ)) * ∫⁻ z, fn n z ∂G.μ ≤
      R + ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t / ((n : ℝ) + 1)) * Φ :=
    fun n => G.step1_cut hA hΛ hδ hθ hθ4 hθA hLY ht hΛt hfm hfF hMf a (by positivity)
  have hmeas : ∀ n, AEMeasurable (fn n) G.μ := fun n =>
    (ENNReal.measurable_ofReal.comp ((((cutoff_continuous (by positivity)).measurable.mul
      hWm).mul hφm).mul (G.p_cont ht x).measurable)).aemeasurable
  have hmono : ∀ z, Monotone fun n => fn n z := by
    intro z n m hnm
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      linarith
    have hc := cutoff_mono_ell x (by positivity : (0 : ℝ) < (n : ℝ) + 1) hnm' z
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by linarith [hW1 z])) (abs_nonneg _)) (G.pos t ht x z).le
  have htend : ∀ z, Tendsto (fun n => fn n z) atTop
      (𝓝 (ENNReal.ofReal ((1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z))) := by
    intro z
    obtain ⟨N, hN⟩ := exists_nat_gt (dist z x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hz : z ∈ ball x ((n : ℝ) + 1) := by rw [mem_ball]; linarith
    change _ = ENNReal.ofReal (cutoff x ((n : ℝ) + 1) ((n : ℝ) + 1) z *
      (1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z)
    rw [cutoff_one hz, one_mul]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hmeas (ae_of_all _ hmono)
    (ae_of_all _ htend)
  have h0 : Tendsto (fun n : ℕ => Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
      (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t)
    rw [mul_zero] at this
    exact this.congr fun n => mul_one_div _ _
  have he : Tendsto (fun n : ℕ => R + ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) *
      Real.sqrt t / ((n : ℝ) + 1)) * Φ) atTop (𝓝 (R + 0)) := by
    have h1 := ENNReal.tendsto_ofReal h0
    rw [ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hΦfin)
    rw [zero_mul] at h2
    exact tendsto_const_nhds.add h2
  have := le_of_tendsto_of_tendsto'
    (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)) he hcut
  rwa [add_zero] at this

/-- `C₁ = √C + C₀` in Step 1. -/
noncomputable def C1w (A δ θ : ℝ) : ℝ :=
  Real.sqrt (BKernel.Csc A δ θ) + (1 / (8 * δ) + (5 * A + 1) / δ)

/-- `R_* = 2C₁/c + 1` with `c = 1/(16δ)`, so that `C₁/(1+R_*)² ≤ c/2`. -/
noncomputable def Rw (A δ θ : ℝ) : ℝ := 2 * C1w A δ θ / (1 / (16 * δ)) + 1

variable [BorelSpace X]

/-- **Lemma `weighted-heat-Poincare`.** For `Λt ≤ 1`, `B = B(x, R_*√t)`, `W = 1 + d(x,·)/√t`,
`ρ = p_t(x,·)` and bounded measurable `f ∈ 𝓕_loc(X)`:
`∫ W |f - f_B| ρ dμ ≤ C √t ∫ ρ √Γ(f) dμ`, with an explicit `C` depending only on `A, δ, θ`
(the right-hand side is `ofReal(2/c)(ofReal(C₁√t) + ofReal(C₁) K) ∫ρ√Γ(f)`, where `K` is the
constant of Step 3 and contains the factor `√t`). -/
theorem weighted_poincare {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {x : X} {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) (hfB : G.Floc (ball x (Rw A δ θ * Real.sqrt t)) f) {Mf : ℝ}
    (hMf : ∀ z, |f z| ≤ Mf) :
    ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) *
          ENNReal.ofReal |f z - ⨍ y in ball x (Rw A δ θ * Real.sqrt t), f y ∂G.μ| *
          ENNReal.ofReal (G.p t x z) ∂G.μ ≤
      ENNReal.ofReal (2 / (1 / (16 * δ))) * (ENNReal.ofReal (C1w A δ θ * Real.sqrt t) +
        ENNReal.ofReal (C1w A δ θ) * (ENNReal.ofReal ((2 ^ (A / δ) * Real.exp (1 / δ + δ)) /
          (θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * Rw A δ θ ^ 2 / 2) /
            (4 * Real.sqrt (vg A δ θ (1 + Rw A δ θ) (1 + Rw A δ θ))))) *
        ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * (Rw A δ θ * Real.sqrt t)) *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ * Rw A δ θ) (3 * Rw A δ θ)) *
          ENNReal.ofReal (vg A δ θ 2 (4 * Rw A δ θ))))) *
      ∫⁻ z, ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hc : 0 < 1 / (16 * δ) := div_pos one_pos (by linarith)
  have hCs := Csc_nonneg (A := A) hA hδ hθ (by linarith)
  have hC0 : 0 ≤ 1 / (8 * δ) + (5 * A + 1) / δ := by
    have := div_pos one_pos (by linarith : (0:ℝ) < 8 * δ)
    have := div_pos (by linarith : (0:ℝ) < 5 * A + 1) hδ
    linarith
  have hC1 : 0 ≤ C1w A δ θ := by unfold C1w; have := Real.sqrt_nonneg (BKernel.Csc A δ θ); linarith
  have hR : 1 ≤ Rw A δ θ := by
    unfold Rw; have := div_nonneg (mul_nonneg two_pos.le hC1) hc.le; linarith
  have hRc : C1w A δ θ / (1 + Rw A δ θ) ^ 2 ≤ 1 / (16 * δ) / 2 := by
    have hR1 : 0 < 1 + Rw A δ θ := by linarith
    have e : 1 / (16 * δ) * (2 * C1w A δ θ / (1 / (16 * δ))) = 2 * C1w A δ θ := by
      field_simp
    have hRd : 1 + Rw A δ θ = 2 * C1w A δ θ / (1 / (16 * δ)) + 2 := by unfold Rw; ring
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have h1 : 1 + Rw A δ θ ≤ (1 + Rw A δ θ) ^ 2 := by nlinarith
    have h2 : 2 * C1w A δ θ ≤ 1 / (16 * δ) * (1 + Rw A δ θ) := by
      rw [hRd, mul_add, e]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
  set Rr := Rw A δ θ with hRr
  set a := ⨍ y in ball x (Rr * Real.sqrt t), f y ∂G.μ with ha
  have hW0 : ∀ z, 0 ≤ 1 + dist x z / Real.sqrt t := fun z => by
    have := div_nonneg (dist_nonneg (x := x) (y := z)) hs.le; linarith
  have hfBi : IntegrableOn f (ball x (Rr * Real.sqrt t)) G.μ :=
    (integrableOn_const (C := Mf) (G.measure_ball_lt_top x _).ne).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hMf z)
  have eL : ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) * ENNReal.ofReal |f z - a| *
        ENNReal.ofReal (G.p t x z) ∂G.μ =
      ∫⁻ z, ENNReal.ofReal ((1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z) ∂G.μ :=
    lintegral_congr fun z => by
      rw [ENNReal.ofReal_mul (mul_nonneg (hW0 z) (abs_nonneg _)), ENNReal.ofReal_mul (hW0 z)]
  have eI : ∫⁻ z, ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ =
      ∫⁻ z, ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) ∂G.μ :=
    lintegral_congr fun z => (ENNReal.ofReal_mul (G.pos t ht x z).le).symm
  have eJ : ∫⁻ z, ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) *
        ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t)) ∂G.μ =
      ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) ∂G.μ :=
    lintegral_congr fun z => by
      rw [div_eq_mul_one_div (|f z - a| * G.p t x z),
        ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (G.pos t ht x z).le),
        ENNReal.ofReal_mul (abs_nonneg _)]
  have s1 := G.step1 (x := x) hA hΛ hδ hθ hθ4 hθA hLY ht hΛt hfm hfF hMf a
  have hstep1 : ENNReal.ofReal (1 / (16 * δ)) * ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) *
        ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) ∂G.μ ≤
      ENNReal.ofReal (C1w A δ θ * Real.sqrt t) *
          ∫⁻ z, ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ +
        ENNReal.ofReal (C1w A δ θ) * ∫⁻ z, ENNReal.ofReal |f z - a| *
          ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t)) ∂G.μ := by
    rw [eL, eI, eJ]
    refine s1.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl)
    exact mul_le_mul_of_nonneg_right (by unfold C1w; linarith) hs.le
  have hfinite : ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) * ENNReal.ofReal |f z - a| *
        ENNReal.ofReal (G.p t x z) ∂G.μ ≠ ⊤ := by
    rw [eL]
    have hmom := (G.toGradientKernel.moment hA hΛ hδ hLY ht x).2.1
    have hg : Integrable (fun z => (Mf + |a|) * (G.p t x z + 1 / Real.sqrt t *
        (dist x z * G.p t x z))) G.μ :=
      ((G.integrable t ht x).add (hmom.const_mul _)).const_mul _
    have hint : Integrable (fun z => (1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z) G.μ := by
      refine hg.mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact ((((measurable_const.add ((continuous_const.dist continuous_id).measurable.div_const
          _)).mul (hfm.sub_const a).abs).mul (G.p_cont ht x).measurable)).aestronglyMeasurable
      · have hp := (G.pos t ht x z).le
        have hφ : |f z - a| ≤ Mf + |a| := (abs_sub _ _).trans (by linarith [hMf z])
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hW0 z) (abs_nonneg _)) hp)]
        have e : (Mf + |a|) * (G.p t x z + 1 / Real.sqrt t * (dist x z * G.p t x z)) =
            (1 + dist x z / Real.sqrt t) * (Mf + |a|) * G.p t x z := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ (hW0 z)) hp
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z =>
      mul_nonneg (mul_nonneg (hW0 z) (abs_nonneg _)) (G.pos t ht x z).le)]
    exact ENNReal.ofReal_ne_top
  exact G.toBKernel.weighted_poincare_of_step1 hA hΛ hδ hθ hθ4 hθA hLY ht hΛt hR hc hC1 hRc hfm
    hfB hfBi hstep1 hfinite

end WKernel

end LiYau
