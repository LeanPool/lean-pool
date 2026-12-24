/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUniformWindowGridLaw
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The visible second moment on the actual weak diffusion window -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace C201.AppendixB.Path

/-- The stationary mean of the squared visible diffusion row.
When `σ` is the visible row of the mobility factor, this is the mean visible mobility. -/
def nativeStationaryRowMobility {S ι : Type*} [MeasurableSpace S] [Fintype ι] (π : Measure S)
    (σ : S → ι → ℝ) : ℝ :=
  ∫ x, ∑ j, (σ x j) ^ 2 ∂π

theorem nativeStationaryRowMobility_nonneg {S ι : Type*} [MeasurableSpace S] [Fintype ι]
    (π : Measure S) (σ : S → ι → ℝ) : 0 ≤ nativeStationaryRowMobility π σ :=
  integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Stationarity evaluates the actual finite-grid isometry at every positive mesh size. -/
theorem native_stationary_uniform_grid_secondMoment {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    (π : Measure S) {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → ι → ℝ) (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S)
    (σ : S → ι → ℝ) (hπ : ∀ t, HasLaw (X t) π P) (σm : ∀ j, Measurable (fun x => σ x j))
    (Cm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => σ (X t ω) j)) (C : ℝ) (Cp : 0 ≤ C)
    (Cb : ∀ x j, ‖σ x j‖ ≤ C) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => (nativeUniformWindowSum ab X σ W n ω) ^ 2) P ∧
      (∫ ω, (nativeUniformWindowSum ab X σ W n ω) ^ 2 ∂P) =
        nativeStationaryRowMobility π σ * (b - a) := by
  classical
  let t := nativeUniformWindowTime ab n
  have hf : Measurable (fun x : S => ∑ j, (σ x j) ^ 2) :=
    Finset.measurable_fun_sum _ fun j _ => (σm j).pow_const 2
  have sameLaw (k : ℕ) :
    (∫ ω, ∑ j, (σ (X (t k) ω) j) ^ 2 ∂P) = nativeStationaryRowMobility π σ :=
    (hπ (t k)).integral_comp hf.aestronglyMeasurable
  have isom :=
    native_uniform_window_isometry P ab hn F W D (fun k j ω => σ (X (t k) ω) j) C Cp
      (fun k j => Cm (t k) j) (fun _ j ω => Cb _ j)
  simp only [nativeUniformWindowSum, nativeAdaptedCurrent, nativeAdaptedCell] at isom ⊢
  refine ⟨isom.1, isom.2.trans ?_⟩
  simp_rw [sameLaw]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hn', mul_comm]

private theorem nativeWindowLp_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : Lp ℝ 2 P) : ‖v‖ ^ 2 = ∫ ω, (v ω) ^ 2 ∂P := by
  simpa only [L2.inner_def, Real.inner_apply, pow_two] using
    (real_inner_self_eq_norm_sq v).symm

/-- The same-law limit preserves the expected square computed at the finite meshes. -/
theorem native_stationary_uniform_limit_secondMoment {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    (π : Measure S) {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → ι → ℝ) (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S)
    (σ : S → ι → ℝ) (hπ : ∀ t, HasLaw (X t) π P) (σm : ∀ j, Measurable (fun x => σ x j))
    (Cm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => σ (X t ω) j)) (C : ℝ) (Cp : 0 ≤ C)
    (Cb : ∀ x j, ‖σ x j‖ ≤ C) (v : Lp ℝ 2 P)
    (hv :
      Tendsto (fun n => ∫ ω, (nativeUniformWindowSum ab X σ W (n + 1) ω - v ω) ^ 2 ∂P) atTop
        (𝓝 0)) :
    (∫ ω, (v ω) ^ 2 ∂P) = nativeStationaryRowMobility π σ * (b - a) := by
  classical
  let U n := nativeUniformWindowSum ab X σ W (n + 1)
  have grid (n : ℕ) :
    Integrable (fun ω => (U n ω) ^ 2) P ∧
      (∫ ω, (U n ω) ^ 2 ∂P) = nativeStationaryRowMobility π σ * (b - a) :=
    native_stationary_uniform_grid_secondMoment P π ab F W D X σ hπ σm Cm C Cp Cb
      (Nat.succ_pos n)
  have Um (n : ℕ) : AEStronglyMeasurable (U n) P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro k _
    apply Finset.measurable_fun_sum
    intro j _
    let t := nativeUniformWindowTime ab (n + 1)
    have ha := (Cm (t k) j).mono (D.pastLe (t k)) le_rfl
    have hw0 := (D.eval (t k) j).mono (D.pastLe (t k)) le_rfl
    have hw1 := (D.eval (t (k + 1)) j).mono (D.pastLe (t (k + 1))) le_rfl
    exact ha.mul (hw1.sub hw0)
  let Mlp (n : ℕ) : MemLp (U n) 2 P := (memLp_two_iff_integrable_sq (Um n)).2 (grid n).1
  let u (n : ℕ) : Lp ℝ 2 P := (Mlp n).toLp (U n)
  have converges : Tendsto u atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hv
    have h' : Tendsto (fun n => Real.sqrt (∫ ω, (U n ω - v ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    refine h'.congr fun n => ?_
    have compare : ‖u n - v‖ ^ 2 = ∫ ω, (U n ω - v ω) ^ 2 ∂P := by
      rw [nativeWindowLp_normSq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (u n) v, (Mlp n).coeFn_toLp] with ω hsub htoLp
      rw [hsub]
      change ((u n) ω - v ω) ^ 2 = _
      rw [htoLp]
    rw [← compare, Real.sqrt_sq (norm_nonneg _)]
  have normSq (n : ℕ) : ‖u n‖ ^ 2 = nativeStationaryRowMobility π σ * (b - a) := by
    rw [nativeWindowLp_normSq, ← (grid n).2]
    exact
      integral_congr_ae ((Mlp n).coeFn_toLp.mono fun _ hx => congrArg (fun x : ℝ => x ^ 2) hx)
  rw [← nativeWindowLp_normSq]
  have constantLimit :
    Tendsto (fun _ : ℕ => nativeStationaryRowMobility π σ * (b - a)) atTop
      (𝓝 (nativeStationaryRowMobility π σ * (b - a))) :=
    tendsto_const_nhds
  exact tendsto_nhds_unique (converges.norm.pow 2) (constantLimit.congr fun n => (normSq n).symm)

/-- The unique native stochastic integral, before the physical factor `√2`, has second
moment equal to the stationary mean mobility times the physical duration. -/
theorem native_stationary_uniform_integral_secondMoment {Ω S ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [Fintype ι] (P : Measure Ω)
    [IsFiniteMeasure P] (π : Measure S) {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ)
    (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S) (σ : S → ι → ℝ)
    (hπ : ∀ t, HasLaw (X t) π P) (XF : ∀ t, @Measurable Ω S (F t) _ (X t))
    (σm : ∀ j, Measurable (fun x => σ x j)) (Xc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (σc : ∀ j, Continuous (fun x => σ x j)) (C : ℝ) (Cp : 0 ≤ C) (Cb : ∀ x j, ‖σ x j‖ ≤ C) :
    ∃! v : Lp ℝ 2 P,
      Tendsto (fun n => ∫ ω, (nativeUniformWindowSum ab X σ W (n + 1) ω - v ω) ^ 2 ∂P) atTop
          (𝓝 0) ∧
        (∫ ω, (v ω) ^ 2 ∂P) = nativeStationaryRowMobility π σ * (b - a) := by
  classical
  have Xm (t : Icc a b) : Measurable (X t) := (XF t).mono (D.pastLe t) le_rfl
  have Cm (t : Icc a b) (j : ι) : @Measurable Ω ℝ (F t) _ (fun ω => σ (X t ω) j) :=
    (σm j).comp (XF t)
  obtain ⟨v, hv, unique⟩ :=
    native_uniform_window_L2_integral P ab F W D X σ Xm σm Cm Xc σc C Cp Cb
  exact
    ⟨v,
      ⟨hv,
        native_stationary_uniform_limit_secondMoment P π ab F W D X σ hπ σm Cm C Cp Cb v hv⟩,
      fun z hz => unique z hz.1⟩

/-- Actual integrated drift on the physical interval, using the closed-window state. -/
def nativeWindowDriftIntegral {Ω S : Type*} {a b : ℝ} (ab : a ≤ b) (X : Icc a b → Ω → S)
    (β : S → ℝ) (ω : Ω) : ℝ :=
  ∫ t in a..b, β (X (projIcc a b ab t) ω)

theorem nativeWindowDriftIntegral_measurable {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {a b : ℝ} (ab : a ≤ b) (X : Icc a b → Ω → S) (β : S → ℝ)
    (Xm : Measurable (fun z : Icc a b × Ω => X z.1 z.2)) (βm : Measurable β) :
    Measurable (nativeWindowDriftIntegral ab X β) := by
  have clamp : Measurable (projIcc a b ab) := (continuous_projIcc (h := ab)).measurable
  have hm : Measurable (fun p : Ω × ℝ => β (X (projIcc a b ab p.2) p.1)) :=
    (βm.comp Xm).comp ((clamp.comp measurable_snd).prodMk measurable_fst)
  unfold nativeWindowDriftIntegral
  simp_rw [intervalIntegral.integral_of_le ab]
  exact
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable

theorem nativeWindowDriftIntegral_norm_le {Ω S : Type*} {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (β : S → ℝ) (B : ℝ) (Bb : ∀ x, ‖β x‖ ≤ B) (ω : Ω) :
    ‖nativeWindowDriftIntegral ab X β ω‖ ≤ B * (b - a) := by
  unfold nativeWindowDriftIntegral
  rw [← abs_of_nonneg (sub_nonneg.mpr ab)]
  exact
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => Bb (X (projIcc a b ab t) ω)

private theorem nativeWindowLp_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : Lp ℝ 2 P) : Integrable (fun ω => (v ω) ^ 2) P :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)

/-- Converting the native integral to the physical weak-SDE noise multiplies its
second moment by two. -/
theorem nativeWindowNoise_secondMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : Lp ℝ 2 P) : (∫ ω, (Real.sqrt 2 * v ω) ^ 2 ∂P) = 2 * ∫ ω, (v ω) ^ 2 ∂P := by
  simp_rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [integral_const_mul]

/-- The second-moment estimate uses just the bounded measurable drift
and the variance of the native L² reading. -/
theorem native_weak_increment_secondMoment_of_noise_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h m B : ℝ} (hp : 0 ≤ h) (mp : 0 ≤ m)
    (Bp : 0 ≤ B) (A : Ω → ℝ) (Am : Measurable A) (AB : ∀ ω, ‖A ω‖ ≤ B * h) (v : Lp ℝ 2 P)
    (hvsq : (∫ ω, (v ω) ^ 2 ∂P) = m * h) (Z : Ω → ℝ)
    (increment : ∀ᵐ ω ∂P, Z ω = A ω + Real.sqrt 2 * v ω) :
    Integrable (fun ω => (Z ω) ^ 2) P ∧
      (∫ ω, (Z ω) ^ 2 ∂P) ≤
        2 * m * h + 2 * B * Real.sqrt (2 * m) * h * Real.sqrt h + B ^ 2 * h ^ 2 := by
  have Bhp : 0 ≤ B * h := mul_nonneg Bp hp
  have Asq (ω : Ω) : (A ω) ^ 2 ≤ (B * h) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (sq_le_sq₀ (norm_nonneg _) Bhp).2 (AB ω)
  have Ai : Integrable (fun ω => (A ω) ^ 2) P := by
    apply (integrable_const ((B * h) ^ 2)).mono' (Am.pow_const 2).aestronglyMeasurable
    exact
      Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (A ω))] using Asq ω
  let ALp : MemLp A 2 P := (memLp_two_iff_integrable_sq Am.aestronglyMeasurable).2 Ai
  let u := ALp.toLp A
  let z : Lp ℝ 2 P := u + Real.sqrt 2 • v
  have readback : ∀ᵐ ω ∂P, z ω = Z ω := by
    filter_upwards [Lp.coeFn_add u (Real.sqrt 2 • v), Lp.coeFn_smul (Real.sqrt 2) v,
      ALp.coeFn_toLp, increment] with ω hadd hsmul hA hZ
    rw [hadd]
    change u ω + (Real.sqrt 2 • v) ω = _
    rw [hsmul, hA, hZ]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hu : ‖u‖ ≤ B * h := by
    apply (sq_le_sq₀ (norm_nonneg _) Bhp).1
    rw [nativeWindowLp_normSq,
      integral_congr_ae (ALp.coeFn_toLp.mono fun _ hx => congrArg (fun x : ℝ => x ^ 2) hx)]
    calc
      _ ≤ ∫ _ : Ω, (B * h) ^ 2 ∂P := integral_mono Ai (integrable_const _) Asq
      _ = _ := by simp
  have hvSq : ‖v‖ ^ 2 = m * h := (nativeWindowLp_normSq v).trans hvsq
  have hnoise : ‖Real.sqrt 2 • v‖ = Real.sqrt (2 * m) * Real.sqrt h := by
    have hRhs : 0 ≤ Real.sqrt (2 * m) * Real.sqrt h :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply (sq_eq_sq₀ (norm_nonneg _) hRhs).1
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, hvSq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity : 0 ≤ 2 * m),
      Real.sq_sqrt hp]
    ring
  have bound : ‖z‖ ≤ B * h + Real.sqrt (2 * m) * Real.sqrt h := by
    exact (norm_add_le _ _).trans (add_le_add hu hnoise.le)
  have sqReadback : (fun ω => (z ω) ^ 2) =ᵐ[P] fun ω => (Z ω) ^ 2 :=
    readback.mono fun _ hx => congrArg (fun x : ℝ => x ^ 2) hx
  refine ⟨(integrable_congr sqReadback).1 (nativeWindowLp_sq_integrable z), ?_⟩
  rw [← integral_congr_ae sqReadback, ← nativeWindowLp_normSq]
  calc
    _ ≤ (B * h + Real.sqrt (2 * m) * Real.sqrt h) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg z).trans bound)).2 bound
    _ = _ := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * m), Real.sq_sqrt hp]
      ring

/-- Bounded actual drift plus the native stochastic integral gives the small-time
upper bound for the actual lifted increment on this probability space. -/
theorem native_stationary_weak_increment_secondMoment {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (π : Measure S) {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → ι → ℝ) (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S)
    (σ : S → ι → ℝ) (hπ : ∀ t, HasLaw (X t) π P) (σm : ∀ j, Measurable (fun x => σ x j))
    (XF : ∀ t, @Measurable Ω S (F t) _ (X t)) (C : ℝ) (Cp : 0 ≤ C) (Cb : ∀ x j, ‖σ x j‖ ≤ C)
    (β : S → ℝ) (Xm : Measurable (fun z : Icc a b × Ω => X z.1 z.2)) (βm : Measurable β)
    (B : ℝ) (Bp : 0 ≤ B) (Bb : ∀ x, ‖β x‖ ≤ B) (v : Lp ℝ 2 P)
    (hv :
      Tendsto (fun n => ∫ ω, (nativeUniformWindowSum ab X σ W (n + 1) ω - v ω) ^ 2 ∂P) atTop
        (𝓝 0))
    (Z : Ω → ℝ)
    (increment : ∀ᵐ ω ∂P, Z ω = nativeWindowDriftIntegral ab X β ω + Real.sqrt 2 * v ω) :
    let h := b - a
    let m := nativeStationaryRowMobility π σ
    Integrable (fun ω => (Z ω) ^ 2) P ∧
      (∫ ω, (Z ω) ^ 2 ∂P) ≤
        2 * m * h + 2 * B * Real.sqrt (2 * m) * h * Real.sqrt h + B ^ 2 * h ^ 2 := by
  classical
  have Cm (t : Icc a b) (j : ι) : @Measurable Ω ℝ (F t) _ (fun ω => σ (X t ω) j) :=
    (σm j).comp (XF t)
  exact
    native_weak_increment_secondMoment_of_noise_variance P (sub_nonneg.mpr ab)
      (nativeStationaryRowMobility_nonneg π σ) Bp (nativeWindowDriftIntegral ab X β)
      (nativeWindowDriftIntegral_measurable ab X β Xm βm)
      (nativeWindowDriftIntegral_norm_le ab X β B Bb) v
      (native_stationary_uniform_limit_secondMoment P π ab F W D X σ hπ σm Cm C Cp Cb v hv) Z
      increment

end C201.AppendixB.Path
