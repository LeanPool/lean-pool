/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeEulerPolygonalPathLaws

/-! # The native Gaussian histories and the exact original signed Euler limit -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace C201.AppendixB.Path

/-- The finite sampled Gaussian history for the actual filtered window driver.
The true Gaussian increments are supplied on this driver. The existing window
witness itself records independence and moments, and omits the distribution. -/
theorem nativeUniformWindowSampledEulerHistory_hasLaw {Ω d m : Type*} [MeasurableSpace Ω]
    [Fintype m] (P : ProbabilityMeasure Ω) {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (wd : NativeWindowDriverWitness (P : Measure Ω) F W)
    (gauss :
      ∀ s t,
        s ≤ t →
          HasLaw (fun ω j ↦ W t ω j - W s ω j)
            (Measure.pi fun _ : m ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
            (P : Measure Ω))
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (Y : Ω → d → ℝ) (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y)
    (βm : Measurable β) (vm : Measurable v) (σm : ∀ i j, Measurable (fun x ↦ σ x i j)) (n : ℕ)
    (hn : 0 < n) :
    HasLaw
      (nativeSampledEulerHistory sign β v σ (nativeUniformPhysicalDate a b n)
        (fun s ↦ W (projIcc a b ab s)) Y n)
      (nativeGaussianEulerHistoryLaw sign β v σ (Real.toNNReal ((b - a) / (n : ℝ)))
        ((P : Measure Ω).map Y) n)
      (P : Measure Ω) := by
  let T := nativeUniformPhysicalDate a b n
  let time (k : ℕ) := projIcc a b ab (T k)
  let F' (k : ℕ) := F (time k)
  let W' (s : ℝ) := W (projIcc a b ab s)
  let h := Real.toNNReal ((b - a) / (n : ℝ))
  have hT : Monotone T := nativePolygonalUniformPhysicalDate_monotone a b ab n
  have htime : Monotone time := (monotone_projIcc ab).comp hT
  have h0 : time 0 = ⟨a, left_mem_Icc.2 ab⟩ := by
    have hh : T 0 = a := by simp [T, nativeUniformPhysicalDate]
    change projIcc a b ab (T 0) = _
    rw [hh, projIcc_left]
  have htval {k : ℕ} (hk : k ≤ n) : (time k : ℝ) = T k := by
    simpa only [time, nativeUniformWindowTime, Nat.min_eq_left hk] using
      native_uniform_window_time_val ab hn hk
  have st (k : ℕ) : T (k + 1) - T k = (h : ℝ) := by
    change nativeUniformPhysicalDate a b n (k + 1) - nativeUniformPhysicalDate a b n k = _
    rw [native_uniform_physical_lag,
      Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr ab) (by positivity))]
  have hY' : @Measurable Ω (d → ℝ) (F' 0) _ Y :=
    (show F' 0 = F ⟨a, left_mem_Icc.2 ab⟩ from congrArg F h0).symm ▸ Ym
  have hWe (k : ℕ) (j : m) : @Measurable Ω ℝ (F' k) _ (fun ω ↦ W' (T k) ω j) :=
    wd.eval (time k) j
  have hW' (k : ℕ) : @Measurable Ω (m → ℝ) (F' k) _ (W' (T k)) := by
    let : MeasurableSpace Ω := F' k
    exact Measurable.of_eval (hWe k)
  refine
    nativeSampledEulerHistory_hasLaw sign β v σ T W' Y h (P : Measure Ω) n F'
      (wd.pastMono.comp htime) (fun k _ ↦ wd.pastLe (time k)) βm vm σm hY' (fun k _ ↦ hW' k)
      (fun k _ ↦ st k) (fun k _ ↦ wd.fresh (time k) (time (k + 1)) (htime (Nat.le_succ k))) ?_
  intro k hk
  have hLaw := gauss (time k) (time (k + 1)) (htime (Nat.le_succ k))
  have e : ((time (k + 1) : ℝ) - (time k : ℝ)) = (b - a) / (n : ℝ) := by
    rw [htval (Nat.succ_le_of_lt hk), htval hk.le]
    exact native_uniform_physical_lag a b n k
  simpa only [e] using hLaw

/-- The Gaussian history laws of the given signed driver, under one common
deterministic polygonal map, converge weakly to the actual pinned continuous
Euler limit on the normalized clock. The initial lift has no moment condition. -/
theorem nativePeriodicSignedEulerPolygonalLaw_tendsto {Ω d m : Type*} [MeasurableSpace Ω]
    [Fintype d] [Fintype m] (P : ProbabilityMeasure Ω) {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (wd : NativeWindowDriverWitness (P : Measure Ω) F W)
    (gauss :
      ∀ s t,
        s ≤ t →
          HasLaw (fun ω j ↦ W t ω j - W s ω j)
            (Measure.pi fun _ : m ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
            (P : Measure Ω))
    (Wcont : ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Continuous (fun t ↦ W t ω j))
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (Y : Ω → d → ℝ) (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y)
    (period : d → ℝ) (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x ↦ β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x ↦ v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    let A (n : ℕ) (t : Icc a b) :=
      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
        (fun s ↦ W (projIcc a b ab s)) Y n t
    let X := nativeEulerPathLimit A
    ∃ μ : (j : ℕ) → ProbabilityMeasure (Fin (nativeEulerLimitGrid j + 1) → d → ℝ),
      (∀ j,
          (μ j : Measure _) =
            nativeGaussianEulerHistoryLaw sign β v σ
              (Real.toNNReal ((b - a) / (nativeEulerLimitGrid j : ℝ))) ((P : Measure Ω).map Y)
              (nativeEulerLimitGrid j)) ∧
        AEMeasurable (nativePolygonalLimitPath ab X) (P : Measure Ω) ∧
          Tendsto (fun j ↦ (μ j).map (nativePolygonalInterpolation (nativeEulerLimitGrid j)))
            atTop (𝓝 (P.map (nativePolygonalLimitPath ab X))) := by
  classical
  obtain ⟨X, hX, _, _, hc, hu, _⟩ :=
    native_periodic_signed_euler_continuous_adapted_limit (P : Measure Ω) ab F W wd Wcont sign
      β v σ Y Ym period pp βc vc sc βp vp sp
  have βm : Measurable β := Measurable.of_eval fun i ↦ (βc i).continuous.measurable
  have vm : Measurable v := Measurable.of_eval fun i ↦ (vc i).continuous.measurable
  have σm (i : d) (j : m) : Measurable (fun x ↦ σ x i j) := (sc i j).continuous.measurable
  let N := nativeEulerLimitGrid
  let T (j : ℕ) := nativeUniformPhysicalDate a b (N j)
  let W' (s : ℝ) := W (projIcc a b ab s)
  let H (j : ℕ) := nativeSampledEulerHistory sign β v σ (T j) W' Y (N j)
  have hlaw (j : ℕ) :
    HasLaw (H j)
      (nativeGaussianEulerHistoryLaw sign β v σ (Real.toNNReal ((b - a) / (N j : ℝ)))
        ((P : Measure Ω).map Y) (N j))
      (P : Measure Ω) :=
    nativeUniformWindowSampledEulerHistory_hasLaw P ab F W wd gauss sign β v σ Y Ym βm vm σm
      (N j) (by dsimp [N, nativeEulerLimitGrid]; positivity)
  let μ (j : ℕ) : ProbabilityMeasure (Fin (N j + 1) → d → ℝ) :=
    ⟨(P : Measure Ω).map (H j), inferInstance⟩
  have hm (j : ℕ) : HasLaw (H j) (μ j : Measure _) (P : Measure Ω) :=
    ⟨(hlaw j).aemeasurable, rfl⟩
  have hout := nativeSampledEulerPolygonalLaw_tendsto P ab sign β v σ W Y X hc hu μ hm
  refine ⟨μ, fun j ↦ (hlaw j).map_eq, ?_⟩
  simpa only [← hX] using hout

end C201.AppendixB.Path
