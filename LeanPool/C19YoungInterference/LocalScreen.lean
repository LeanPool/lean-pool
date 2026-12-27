/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Window
public import LeanPool.C19YoungInterference.Radial
public import LeanPool.C19YoungInterference.PeriodicSampling

/-! # Ordered weak-launch, resolution and far-distance limits -/

@[expose] public section

namespace YoungInterference.LocalScreen

noncomputable section
open Native Amplitude Refinement Window Screen MeasureTheory Filter
open scoped Topology

/-- Each screen shot uses the same physical time interval, sampled on successively
finer native grids. These samples are interpreted in shared length and time units. -/
def step (h L : ℝ) (m : ℕ) : ℝ := h * spacing L m

theorem time_extent (h L : ℝ) (m : ℕ) :
    time (step h L m) (meshSize m) = h * L := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  unfold time step spacing meshSize
  rw [Nat.cast_pow]
  field_simp

/-- One-site time-window detector on the specified refinement grid. -/
def screenDetector (h L omega : ℝ) (m : ℕ) (x : Torus (meshSize m)) :
    LocalDetector (meshSize m) (Fin (meshSize m)) :=
  detector (meshSize m) (meshSize m) x omega (step h L m)

theorem weak_record {N : ℕ} {I : Type*} [Fintype I] (D : LocalDetector N I)
    (h : ℝ) (u v : Scalar N) :
    Tendsto (fun a => D.nativeRecord h a u v / (a : ℂ)) (𝓝[≠] 0)
      (𝓝 (D.tangentRecord h u v)) := by
  have hE : Tendsto (fun a : ℝ => (a : ℂ) ^ 10 * D.residualRecord h a u v)
      (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => (a : ℂ) ^ 10 * D.residualRecord h a u v) :=
      (Complex.continuous_ofReal.pow 10).mul (D.residualRecord_continuous h u v)
    have hz : Tendsto (fun a : ℝ => (a : ℂ) ^ 10 * D.residualRecord h a u v)
        (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
    exact hz.mono_left nhdsWithin_le_nhds
  have he := tendsto_const_nhds.add hE
    (f := fun _ : ℝ => D.tangentRecord h u v)
  simp only [add_zero] at he
  apply he.congr'
  have hne : ∀ᶠ a : ℝ in 𝓝[≠] 0, a ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hne] with a ha
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [D.nativeRecord_exact]
  field_simp [hc]

/-- Detector convergence for a physically fixed reference shot. The
reference must satisfy the independently checked fourth-order centered
residual and its actual samples at the detector. -/
theorem fixed_window_record (h L omega C D : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hCFL : 96 * h ^ 2 ≤ 3)
    (x : ∀ m, Torus (meshSize m)) (f : ∀ m, ℕ → Scalar (meshSize m))
    (g : ℝ → ℂ) (hg : Continuous g) (hlip : ∀ t s, ‖g t - g s‖ ≤ D * |t - s|)
    (hres : ∀ m n, n + 2 ≤ meshSize m → ∀ y, |positionResidual h (f m) n y| ≤ C * (spacing L m) ^ 4)
    (href : ∀ m (j : Fin (meshSize m)),
      (f m j.val (x m) : ℂ) = g (time (step h L m) j.val)) :
    Tendsto (fun m => (screenDetector h L omega m (x m)).tangentRecord h (f m 0) (f m 1))
      atTop (𝓝 (∫ t in 0..h * L, toneIntegrand omega g t)) := by
  let err := fun m : ℕ => (2 * C * L ^ 4) / ((m + 1 : ℕ) : ℝ)
  have hE (m : ℕ) : 0 ≤ err m := by dsimp [err]; positivity
  have hsample (m : ℕ) (j : Fin (meshSize m)) :
      |tangentScalar h (f m 0) (f m 1) j.val (x m) - f m j.val (x m)| ≤ err m := by
    cases hj : j.val with
    | zero => simpa [tangentScalar, tangent, transverse] using hE m
    | succ n =>
      have hcount : n + 1 ≤ meshSize m := by
        have hn := j.isLt
        rw [hj] at hn
        omega
      have ht : (n : ℝ) + 1 ≤ 1 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have he : (meshSize m : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by simp [meshSize]
        rw [one_mul, ← he, ← Nat.cast_one, ← Nat.cast_add]
        exact_mod_cast hcount
      let F := continueAfter h (meshSize m) (f m)
      have hlast : F (n + 1) = f m (n + 1) := continueAfter_prefix _ _ _ _ hcount
      have he := fixed_scale_bound h L C 1 hL hC hCFL m n ht F
        (continueAfter_residual h (meshSize m) (f m) (C * (spacing L m) ^ 4)
          (by positivity) (hres m)) (x m)
      have hzero : F 0 = f m 0 := rfl
      have hone : F 1 = f m 1 := rfl
      rw [hzero, hone, hlast] at he
      simpa [err] using he
  have hbound (m : ℕ) :
      ‖(screenDetector h L omega m (x m)).tangentRecord h (f m 0) (f m 1) -
        (∫ t in 0..h * L, toneIntegrand omega g t)‖ ≤ h * L * (err m + D * step h L m) := by
    have he := window_error (meshSize m) (meshSize m) (x m) omega (step h L m) D (err m)
      (by unfold step spacing; positivity) hD (hE m)
      (tangentScalar h (f m 0) (f m 1)) (f m) g hg hlip (href m) (hsample m)
    rw [time_extent] at he
    change _ ≤ time (step h L m) (meshSize m) * _ at he
    rw [time_extent] at he
    exact he
  have hinfty : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_add, Nat.cast_one]
    exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinfty
  have hEzero : Tendsto err atTop (𝓝 0) := by
    simpa [err, div_eq_mul_inv] using hz.const_mul (2 * C * L ^ 4)
  have hszero : Tendsto (step h L) atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ => (h * L) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using (hz.pow 2).const_mul (h * L)
    apply ht.congr'
    filter_upwards with m
    simp [step, spacing, div_eq_mul_inv, inv_pow, mul_assoc]
  have hall : Tendsto (fun m => h * L * (err m + D * step h L m)) atTop (𝓝 0) := by
    simpa using (hEzero.add (hszero.const_mul D)).const_mul (h * L)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound hall)

/-- Power after dividing out launch amplitude and inverse screen distance. -/
def observedPower {N : ℕ} {I : Type*} [Fintype I] (D : LocalDetector N I)
    (h a invR : ℝ) (u v : Scalar N) : ℝ :=
  Complex.normSq ((D.nativeRecord h a u v / (a : ℂ)) / (invR : ℂ))

theorem ordered_screen_power (h L omega C D speed d s invR sign : ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D) (hCFL : 96 * h ^ 2 ≤ 3)
    (hi : 0 < invR) (hs : |s| ≤ 1) (hz : |d * invR / 2| < 1)
    (x : ∀ m, Torus (meshSize m)) (f : ∀ m, ℕ → Scalar (meshSize m)) (g : ℝ → ℂ)
    (hint : Integrable (toneIntegrand omega g))
    (hres : ∀ m n, n + 2 ≤ meshSize m → ∀ y, |positionResidual h (f m) n y| ≤ C * (spacing L m) ^ 4)
    (htrace : let r₀ := radius (-(d * invR / 2)) s / invR
      let r₁ := radius (d * invR / 2) s / invR
      let trace := pairTrace speed r₀ r₁ sign g
      Continuous trace ∧ (∀ t u, ‖trace t - trace u‖ ≤ D * |t - u|) ∧
      Function.support (toneIntegrand omega trace) ⊆ Set.Ioc 0 (h * L) ∧
      ∀ m (j : Fin (meshSize m)), (f m j.val (x m) : ℂ) = trace (time (step h L m) j.val)) :
    (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (x m)) h a invR
      (f m 0) (f m 1)) (𝓝[≠] 0)
      (𝓝 (Complex.normSq ((screenDetector h L omega m (x m)).tangentRecord h
        (f m 0) (f m 1) / (invR : ℂ))))) ∧
    Tendsto (fun m => Complex.normSq ((screenDetector h L omega m (x m)).tangentRecord h
      (f m 0) (f m 1) / (invR : ℂ))) atTop
      (𝓝 (Complex.normSq (tone omega g) * Screen.intensity d s (omega / speed) invR sign)) := by
  constructor
  · intro m
    have ht := (weak_record (screenDetector h L omega m (x m)) h (f m 0) (f m 1)).div_const
      (invR : ℂ)
    exact (Complex.continuous_normSq.tendsto _).comp ht
  · dsimp only at htrace
    obtain ⟨hc, hl, hsupport, href⟩ := htrace
    have hd := fixed_window_record h L omega C D hh hL hC hD hCFL x f _ hc hl hres href
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsupport] at hd
    have he := ((Complex.continuous_normSq.tendsto _).comp (hd.div_const (invR : ℂ)))
    rw [show Complex.normSq ((∫ t, toneIntegrand omega
        (pairTrace speed (radius (-(d * invR / 2)) s / invR) (radius (d * invR / 2) s / invR)
          sign g) t) / (invR : ℂ)) =
        Complex.normSq (tone omega g) * Screen.intensity d s (omega / speed) invR sign from
      localTracePower omega speed d s invR sign g hi hs hz hint] at he
    exact he


/-- The sampled wave equation supplies the residual in the finite-screen
theorem, independently of the measured fringe phase. -/
theorem ordered_sampled_screen_power (h L omega Mx Mt D d s invR sign : ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hx0 : 0 ≤ Mx) (ht0 : 0 ≤ Mt)
    (hD : 0 ≤ D) (hCFL : 96 * h ^ 2 ≤ 3)
    (hi : 0 < invR) (hs : |s| ≤ 1) (hz : |d * invR / 2| < 1)
    (x : ∀ m, Torus (meshSize m)) (f : ∀ m, ℕ → Scalar (meshSize m)) (g : ℝ → ℂ)
    (H : ∀ m, ℕ → Torus (meshSize m) → C19Core.CoarseGraining.Hessian)
    (space : ∀ m n, n + 2 ≤ meshSize m → ∀ y v,
      Sampling.LineSample (f m (n + 1) (shift y (LeanDirac.c19Reverse v))) (f m (n + 1) y)
        (f m (n + 1) (shift y v)) (C19Core.CoarseGraining.directionalCurvature (H m n y) v)
        Mx (spacing L m))
    (temporal : ∀ m n, n + 2 ≤ meshSize m → ∀ y, Sampling.LineSample (f m n y) (f m (n + 1) y)
      (f m (n + 2) y)
      (12 * C19Core.CoarseGraining.trace (H m n y)) Mt (step h L m))
    (hint : Integrable (toneIntegrand omega g))
    (htrace : let r₀ := radius (-(d * invR / 2)) s / invR
      let r₁ := radius (d * invR / 2) s / invR
      let trace := pairTrace (Real.sqrt 12) r₀ r₁ sign g
      Continuous trace ∧ (∀ t u, ‖trace t - trace u‖ ≤ D * |t - u|) ∧
      Function.support (toneIntegrand omega trace) ⊆ Set.Ioc 0 (h * L) ∧
      ∀ m (j : Fin (meshSize m)), (f m j.val (x m) : ℂ) = trace (time (step h L m) j.val)) :
    (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (x m)) h a invR
      (f m 0) (f m 1)) (𝓝[≠] 0)
      (𝓝 (Complex.normSq ((screenDetector h L omega m (x m)).tangentRecord h
        (f m 0) (f m 1) / (invR : ℂ))))) ∧
    Tendsto (fun m => Complex.normSq ((screenDetector h L omega m (x m)).tangentRecord h
      (f m 0) (f m 1) / (invR : ℂ))) atTop
      (𝓝 (Complex.normSq (tone omega g) * Screen.intensity d s (omega / Real.sqrt 12) invR
        sign)) := by
  have hr (m n : ℕ) (hn : n + 2 ≤ meshSize m) (y : Torus (meshSize m)) :=
    Sampling.sampled_residual h (spacing L m) Mx Mt hx0 ht0 (f m) (H m) n
      (space m n hn) (temporal m n hn) y
  exact ordered_screen_power h L omega ((Mt / 12) * h ^ 4 + 2 * h ^ 2 * Mx) D (Real.sqrt 12)
    d s invR sign hh hL (by positivity) hD hCFL hi hs hz x f g hint hr htrace

/-- One periodic reference supplies every mesh's launch data and bounded
residual. The detector hypothesis is checked separately as an observation
at a fixed event in that reference. -/
theorem ordered_periodic_screen_power (h L omega Mx Mt D d s invR sign : ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hx0 : 0 ≤ Mx) (ht0 : 0 ≤ Mt)
    (hD : 0 ≤ D) (hCFL : 96 * h ^ 2 ≤ 3)
    (hi : 0 < invR) (hs : |s| ≤ 1) (hz : |d * invR / 2| < 1)
    (x : ∀ m, Torus (meshSize m)) (F : PeriodicSampling.Reference L (h * L) Mx Mt)
    (g : ℝ → ℂ) (hint : Integrable (toneIntegrand omega g))
    (htrace : let r₀ := radius (-(d * invR / 2)) s / invR
      let r₁ := radius (d * invR / 2) s / invR
      let trace := pairTrace (Real.sqrt 12) r₀ r₁ sign g
      Continuous trace ∧ (∀ t u, ‖trace t - trace u‖ ≤ D * |t - u|) ∧
      Function.support (toneIntegrand omega trace) ⊆ Set.Ioc 0 (h * L) ∧
      ∀ m (j : Fin (meshSize m)), (F.field (time (step h L m) j.val)
        (PeriodicSampling.position L (x m)) : ℂ) = trace (time (step h L m) j.val)) :
    let f := fun m => PeriodicSampling.sample (N := meshSize m) h L F.field
    (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (x m)) h a invR
      (f m 0) (f m 1)) (𝓝[≠] 0)
      (𝓝 (Complex.normSq ((screenDetector h L omega m (x m)).tangentRecord h
        (f m 0) (f m 1) / (invR : ℂ))))) ∧
    Tendsto (fun m => Complex.normSq ((screenDetector h L omega m (x m)).tangentRecord h
      (f m 0) (f m 1) / (invR : ℂ))) atTop
      (𝓝 (Complex.normSq (tone omega g) * Screen.intensity d s (omega / Real.sqrt 12) invR
        sign)) := by
  dsimp only
  let f := fun m => PeriodicSampling.sample (N := meshSize m) h L F.field
  have hmesh (m : ℕ) : L / (meshSize m : ℝ) = spacing L m := by simp [meshSize, spacing]
  have hr (m n : ℕ) (hn : n + 2 ≤ meshSize m) (y : Torus (meshSize m)) :
      |positionResidual h (f m) n y| ≤ ((Mt / 12) * h ^ 4 + 2 * h ^ 2 * Mx) *
        (spacing L m) ^ 4 := by
    let _ : NeZero (meshSize m) := ⟨by unfold meshSize; positivity⟩
    have ht : 0 ≤ h * (L / (meshSize m : ℝ)) := by positivity
    have he := mul_le_mul_of_nonneg_right
      (show ((n + 2 : ℕ) : ℝ) ≤ (meshSize m : ℝ) by exact_mod_cast hn) ht
    have hflight : ((n + 2 : ℕ) : ℝ) * (h * (L / (meshSize m : ℝ))) ≤ h * L := by
      rw [hmesh, ← time_extent h L m]
      rw [hmesh] at he
      exact he
    simpa only [hmesh] using PeriodicSampling.sample_bound h L (h
      * L) Mx Mt hx0 ht0 F n y ht hflight
  apply ordered_screen_power h L omega ((Mt / 12) * h ^ 4 + 2 * h ^ 2 * Mx) D (Real.sqrt 12)
    d s invR sign hh hL (by positivity) hD hCFL hi hs hz x f g hint hr
  dsimp only at htrace ⊢
  obtain ⟨hc, hl, hsupp, heq⟩ := htrace
  refine ⟨hc, hl, hsupp, fun m j => ?_⟩
  simpa only [f, PeriodicSampling.sample, hmesh, time, step] using heq m j

end
end YoungInterference.LocalScreen
