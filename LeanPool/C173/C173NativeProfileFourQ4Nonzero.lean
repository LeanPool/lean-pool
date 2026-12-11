/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourClockCross
public import LeanPool.C173.C173NativeProfileFourQ4ForceContraction
public import LeanPool.C173.C173NativeProfileFourKernelWeightedPositive
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact nonzero four-probe pairing on the original harmonic path -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace C173.Call47

open Pathwise RootDensity Hierarchy RookPath Call40 C173.SpringBridge
open Call38 (PairGraph Site pairStiffness)

private def nativeBrightProfileCast {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Site → Site → ℝ} {T : ℝ} (h : K = K') (R : GibbsQuarticPath P K 0 0 T) :
    GibbsQuarticPath P K' 0 0 T := h ▸ R

private theorem nativeBrightProfileCast_spec {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Site → Site → ℝ} {T : ℝ} {H : ℝ≥0} (h : K = K') (R : GibbsQuarticPath P K 0 0 T)
    (hR : R.InitialNoiseIndependent) :
    (nativeBrightProfileCast h R).InitialNoiseIndependent ∧
      homogeneousObservedLaw (H := H) (nativeBrightProfileCast h R) = homogeneousObservedLaw
        (H := H) R := by
  subst K'
  exact ⟨hR, rfl⟩

private theorem measured_four_occurrences (f : Fin 4 → ℝ) :
    Call29.occurrenceProduct f (List.finRange 4) = ∏ i, f i := by
  have h (l : List (Fin 4)) : Call29.occurrenceProduct f l = (l.map f).prod := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [Call29.occurrenceProduct, List.map_cons, List.prod_cons, ih]
  rw [h, ← List.ofFn_eq_map, List.prod_ofFn]

/-- For any interior separated triplets, the four-probe product is
centered in L² on the exact frozen Rook harmonic observation, and
its signed q4 pairing is the physical E8 contraction at factor
243T²/1024. The twenty-four actual Gaussian assignments are all seated. -/
theorem nativeProfile_actual_q4_four_probe_pairing {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hRi : R.InitialNoiseIndependent) (hSi : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (hInterior : ∀ i, 0 < (a i : ℝ) ∧ (c i : ℝ) < H) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    MemLp W 2 ν ∧ (∫ y, W y ∂ν) = 0 ∧
      (∫ y, W y * nativePathFourth (H := H) R S y ∂ν) =
        (243 * T ^ 2/1024) * ∫ x : Fin 4 → ℝ, nativeProfileFourTimeKernel α κ x *
          ∏ i, brightBridgeCovariance α T (a i) (b i) (c i) (x i) := by
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let τ := tupleTimeMeasure H (fun _ : Fin 4 ↦ VertexKind.force)
  let : IsFiniteMeasure τ := Call44.tuple_time_finite _ _
  let G := StaticEq30.pairSimpleGraph .rook
  have hKG : (pairStiffness .rook α κ : Site → Site → ℝ) = harmonicGraphMatrix G α κ :=
    StaticEq30.pairStiffness_eq_harmonicGraphMatrix .rook α κ
  let R₀ := nativeBrightProfileCast hKG R
  obtain ⟨hInit, hLaw⟩ := nativeBrightProfileCast_spec (H := H) hKG R hRi
  change homogeneousObservedLaw (H := H) R₀ = ν at hLaw
  obtain ⟨hLp, hCenter⟩ := nativeProfile_four_bridge_observed_memLp_centered G (by decide)
    hα hκ hT R₀ hInit hH a b c hab hbc hsep
  rw [hLaw] at hLp hCenter
  refine ⟨hLp, hCenter, ?_⟩
  let J (t : Fin 4 → Horizon (H : ℝ)) := nativeProfileFourTimeKernel α κ (fun i ↦ (t i : ℝ))
  let B (i : Fin 4) (s : ℝ) := brightBridgeCovariance α T (a i) (b i) (c i) s
  have hJ : Continuous J := (nativeProfile_four_time_kernel_continuous α κ).comp
    (continuous_pi (fun i ↦ continuous_subtype_val.comp (continuous_apply i)))
  obtain ⟨M, hM⟩ := ((isCompact_univ : IsCompact (univ : Set (Fin 4 → Horizon (H :
    ℝ)))).image hJ.norm).bddAbove
  have hB (i : Fin 4) : Continuous (B i) := bright_bridge_covariance_continuous α T _ _ _
  have hZ (i : Fin 4) (t : ℝ) (ht : t ∉ Set.Icc 0 (H : ℝ)) : B i t = 0 := by
    by_cases h0 : t < 0
    · exact bright_bridge_covariance_before α T (hab i) (hbc i) (le_trans h0.le (hInterior i).1.le)
    · have hh : (H : ℝ) < t := lt_of_not_ge (fun h₁ ↦ ht ⟨le_of_not_gt h0, h₁⟩)
      exact bright_bridge_covariance_after α T (hab i) (hbc i) (le_trans (hInterior i).2.le hh.le)
  have hSwap := nativeProfile_four_bridge_actual_joint_Fubini (τ := τ)
    G (by decide) hα hκ hT R₀ hInit hH a b c (fun (i : Fin 4) t ↦ t i)
    (fun i ↦ measurable_pi_apply i) (List.finRange 4) J hJ.measurable M
    (fun t ↦ hM ⟨t, mem_univ t, rfl⟩)
  rw [hLaw] at hSwap
  simp_rw [measured_four_occurrences] at hSwap
  have hSwap' : (∫ y, (∫ t, W y * (∏ i, y (t i)) * J t ∂τ) ∂ν) =
      ∫ t, J t * (∫ y, W y * (∏ i, y (t i)) ∂ν) ∂τ := by
    calc
      _ = ∫ y, (∫ t, J t * (W y * ∏ i, y (t i)) ∂τ) ∂ν := by
        apply integral_congr_ae
        filter_upwards with y
        exact integral_congr_ae (Eventually.of_forall (fun t ↦ mul_comm _ _))
      _ = ∫ t, (∫ y, J t * (W y * ∏ i, y (t i)) ∂ν) ∂τ := hSwap
      _ = _ := integral_congr_ae (Eventually.of_forall (fun t ↦ integral_const_mul (J t)
        (fun y : Call34.BrightPath H ↦ W y * ∏ i, y (t i))))
  have hBorn (t : Fin 4 → Horizon (H : ℝ)) :
      (∫ y, W y * (∏ i, y (t i)) ∂ν) =
        nativeProfileFourCrossInjection (fun i j ↦ B i (t j)) (List.finRange 4)
          (List.finRange 4) := by
    rw [← hLaw]
    exact nativeProfile_four_bridge_measured_product_exact G (by decide) hα hκ hT
      R₀ hInit hH a b c hab hbc hsep t
  rw [nativeProfile_actual_q4_four_probe_force_contraction hα hκ hT R S hRi hSi hH a b c hab
    hbc hsep hInterior]
  change (81 * T ^ 2/8192) * (∫ y, (∫ t, W y * (∏ i, y (t i)) * J t ∂τ) ∂ν) = _
  rw [hSwap']
  simp_rw [hBorn]
  rw [nativeProfile_four_clock_cross_contraction α κ H B hB hZ]
  ring

/-- A genuine product of four actual observed finite-date probes gives
a certified nonzero pairing with the original frozen q4. The probes
and model are exactly those of the original shifted observation law.
This is the q4 limb of (F10), not the nuisance nonspan conclusion. -/
theorem nativeProfile_actual_q4_four_probe_nonzero {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hRi : R.InitialNoiseIndependent) (hSi : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    let ν := homogeneousObservedLaw (H := H) R
    ∃ (a b c : Fin 4 → Horizon (H : ℝ)),
      (∀ i, 0 < (a i : ℝ) ∧ (a i : ℝ) < b i ∧ (b i : ℝ) < c i ∧ (c i : ℝ) < H) ∧
      (∀ i j, i < j → (c i : ℝ) < a j) ∧
      let W := nativeProfileFourBridgeProbe α a b c
      MemLp W 2 ν ∧ (∫ y, W y ∂ν) = 0 ∧ (∫ y, W y * nativePathFourth (H := H) R S y ∂ν) ≠ 0 := by
  obtain ⟨b, r, hr, hi, hsep, hnon⟩ := nativeProfile_four_kernel_bridge_integral_nonzero hα hκ hT
    (NNReal.coe_pos.mpr hH)
  let a' (i : Fin 4) : Horizon (H : ℝ) := ⟨b i-r, ⟨(hi i).1.le, by linarith [(hi i).2]⟩⟩
  let b' (i : Fin 4) : Horizon (H : ℝ) := ⟨b i, ⟨by linarith [(hi i).1], by linarith [(hi i).2]⟩⟩
  let c' (i : Fin 4) : Horizon (H : ℝ) := ⟨b i + r, ⟨by linarith [(hi i).1], (hi i).2.le⟩⟩
  have hab (i) : (a' i : ℝ) < b' i := sub_lt_self _ hr
  have hbc (i) : (b' i : ℝ) < c' i := lt_add_of_pos_right _ hr
  obtain ⟨hLp, h0, hEq⟩ := nativeProfile_actual_q4_four_probe_pairing hα hκ.le hT R S hRi
    hSi hH a' b' c'
    (fun i ↦ (hab i).le) (fun i ↦ (hbc i).le) (fun i j hij ↦ (hsep i j hij).le) hi
  refine ⟨a', b', c', fun i ↦ ⟨(hi i).1, hab i, hbc i, (hi i).2⟩, hsep, hLp, h0, ?_⟩
  rw [hEq]
  exact mul_ne_zero (by positivity) hnon

end C173.Call47
