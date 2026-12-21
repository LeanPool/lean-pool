/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSampledEulerHistory
public import LeanPool.TwoHarmonicPrice.NativeOriginalBrownianCell

/-! # The original Brownian drivers give the sampled Gaussian Euler law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace C201.AppendixB.Path

private theorem originalBrownian_fresh_productIncrement {Ω d I : Type*} [MeasurableSpace Ω]
    [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → d → ℝ) (W : ℝ → Ω → I → ℝ)
    (hY : Measurable Y) (hW : ∀ (r : ℝ≥0) i, Measurable (fun ω ↦ W r ω i))
    (hInitial : IndepFun Y (fun ω i (r : ℝ≥0) ↦ W r ω i) P)
    (hPaths : iIndepFun (fun i ω (r : ℝ≥0) ↦ W r ω i) P)
    (hBrown : ∀ i, IsPreBrownianReal (fun (r : ℝ≥0) ω ↦ W r ω i) P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Indep (nativeDriverPastSigma Y (fun i (r : ℝ≥0) ω ↦ W r ω i) s)
        ((inferInstance : MeasurableSpace (I → ℝ)).comap (fun ω i ↦ W t ω i - W s ω i)) P ∧
      HasLaw (fun ω i ↦ W t ω i - W s ω i) (Measure.pi fun _ : I ↦ gaussianReal 0 (t - s))
        P := by
  let V (i : I) (r : ℝ≥0) (ω : Ω) := W r ω i
  have hScFresh (i : I) := (native_scalar_brownian_cell P (V i) (hBrown i) hst).1
  have hAll :=
    native_driver_enlarged_fresh P Y V s t hY (fun i r ↦ hW r i) hInitial hPaths hScFresh
  have hScLaw (i : I) : HasLaw (fun ω ↦ V i t ω - V i s ω) (gaussianReal 0 (t - s)) P := by
    simpa only [add_tsub_cancel_of_le hst] using ((hBrown i).shift s).hasLaw_eval (t - s)
  refine ⟨hAll.1, ⟨AEMeasurable.of_eval (fun i ↦ (hScLaw i).aemeasurable), ?_⟩⟩
  calc
    _ = Measure.pi (fun i ↦ P.map (fun ω ↦ V i t ω - V i s ω)) :=
      hAll.2.map_fun_eq_pi_map (fun i ↦ (hScLaw i).aemeasurable)
    _ = _ := by simp_rw [fun i ↦ (hScLaw i).map_eq]

/-- The original independent Brownian coordinate paths and original initial
variable give the actual native Gaussian Euler node history on a+k·h. -/
theorem nativeOriginalBrownianSampledEulerHistory_hasLaw {Ω d I : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype I] (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → Matrix d I ℝ) (W : ℝ → Ω → I → ℝ) (Y : Ω → d → ℝ) (a h : ℝ≥0)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (hβ : Measurable β) (hv : Measurable v)
    (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) (hY : Measurable Y)
    (hW : ∀ (r : ℝ≥0) i, Measurable (fun ω ↦ W r ω i))
    (hInitial : IndepFun Y (fun ω i (r : ℝ≥0) ↦ W r ω i) P)
    (hPaths : iIndepFun (fun i ω (r : ℝ≥0) ↦ W r ω i) P)
    (hBrown : ∀ i, IsPreBrownianReal (fun (r : ℝ≥0) ω ↦ W r ω i) P) :
    let T : ℕ → ℝ := fun k ↦ ((a + (k : ℝ≥0) * h : ℝ≥0) : ℝ)
    HasLaw (nativeSampledEulerHistory sign β v σ T W Y n)
      (nativeGaussianEulerHistoryLaw sign β v σ h (P.map Y) n) P := by
  let S (k : ℕ) : ℝ≥0 := a + (k : ℝ≥0) * h
  let T (k : ℕ) : ℝ := S k
  let V (i : I) (r : ℝ≥0) (ω : Ω) := W r ω i
  let F (k : ℕ) := nativeDriverPastSigma Y V (S k)
  have hSmono : Monotone S := by
    intro i j hij
    exact
      add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (show 0 ≤ h from bot_le)) a
  have hSstep (k : ℕ) : S (k + 1) = S k + h := by
    simp only [S, Nat.cast_succ, add_mul, one_mul, add_assoc]
  have hLag (k : ℕ) : S (k + 1) - S k = h := by rw [hSstep, add_tsub_cancel_left]
  have hT (k : ℕ) : T (k + 1) - T k = (h : ℝ) := by
    change (S (k + 1) : ℝ) - (S k : ℝ) = _
    rw [hSstep, NNReal.coe_add, add_sub_cancel_left]
  have hFmono : Monotone F := (native_driver_past_mono Y V).comp hSmono
  have hFle (k : ℕ) : F k ≤ mΩ :=
    (hY.prodMk
        (Measurable.of_eval fun i ↦
          Measurable.of_eval fun r : Set.Iic (S k) ↦ hW r.val i)).comap_le
  have hWF (k : ℕ) : @Measurable Ω (I → ℝ) (F k) _ (W (T k)) := by
    let : MeasurableSpace Ω := F k
    exact Measurable.of_eval fun i ↦ native_driver_past_eval_measurable Y V i le_rfl
  have hCell (k : ℕ) :=
    originalBrownian_fresh_productIncrement P Y W hY hW hInitial hPaths hBrown
      (hSmono (Nat.le_succ k))
  change HasLaw (nativeSampledEulerHistory sign β v σ T W Y n) _ P
  exact
    nativeSampledEulerHistory_hasLaw sign β v σ T W Y h P n F hFmono (fun k _ ↦ hFle k) hβ hv
      hσ (native_driver_past_initial_measurable Y V (S 0)) (fun k _ ↦ hWF k) (fun k _ ↦ hT k)
      (fun k _ ↦ (hCell k).1) (fun k _ ↦ by simpa only [hLag k] using (hCell k).2)

/-- The actual sampled forward and reversed-drift Euler histories built
from the original Brownian paths have the finite physical entropy bound. -/
theorem nativeOriginalBrownianSampledEulerHistory_klDiv_le_energy {Ω d I : Type*}
    [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype I] (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → Matrix d I ℝ) (W : ℝ → Ω → I → ℝ) (Y : Ω → d → ℝ) (a h : ℝ≥0)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (hβ : Measurable β) (hv : Measurable v)
    (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) (hY : Measurable Y)
    (hW : ∀ (r : ℝ≥0) i, Measurable (fun ω ↦ W r ω i))
    (hInitial : IndepFun Y (fun ω i (r : ℝ≥0) ↦ W r ω i) P)
    (hPaths : iIndepFun (fun i ω (r : ℝ≥0) ↦ W r ω i) P)
    (hBrown : ∀ i, IsPreBrownianReal (fun (r : ℝ≥0) ω ↦ W r ω i) P) (hh : 0 < h)
    (hM : ∀ x, (σ x * (σ x).transpose).PosDef) :
    let T : ℕ → ℝ := fun k ↦ ((a + (k : ℝ≥0) * h : ℝ≥0) : ℝ)
    InformationTheory.klDiv (P.map (nativeSampledEulerHistory .forward β v σ T W Y n))
        (P.map (nativeSampledEulerHistory .reversed β v σ T W Y n)) ≤
      ∫⁻ ω,
        ∑ k : Fin n,
          nativeGaussianEulerEnergyCharge v σ h
            (nativeSignedLiftEulerNode .forward β v σ T W Y k ω) ∂P := by
  apply
    nativeSampledEulerHistory_klDiv_le_energy_of_hasLaw (h := h) _ _ _ _ _ _ P n hβ hv hσ hh
      hM
  · exact
      nativeOriginalBrownianSampledEulerHistory_hasLaw .forward β v σ W Y a h P n hβ hv hσ hY
        hW hInitial hPaths hBrown
  · exact
      nativeOriginalBrownianSampledEulerHistory_hasLaw .reversed β v σ W Y a h P n hβ hv hσ hY
        hW hInitial hPaths hBrown

end C201.AppendixB.Path
