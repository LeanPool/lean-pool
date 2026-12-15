/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.SiteBound
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Product-law estimates for the exceptional mass in pl:5038–5047. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem typA_lintegral_pair (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {f g : RSample → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, f (sampleOf false z) * g (sampleOf true z) ∂pairLaw F) =
      (∫⁻ ω, f ω ∂sampleLaw F) * ∫⁻ ω, g ω ∂sampleLaw F := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let p := measurePreserving_sampleOf F
  calc
    _ = ∫⁻ w : RSample × RSample, f w.1 * g w.2 ∂(pairLaw F).map
          (fun z => (sampleOf false z, sampleOf true z)) :=
      (lintegral_map (hf.comp measurable_fst |>.mul (hg.comp measurable_snd)) p.measurable).symm
    _ = _ := by rw [p.map_eq, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

/-- A bad event covered by two marginal events and one pair event. Marginal errors use weighted
integrals and the pair event uses a uniform deterministic bound on the weights. -/
theorem typA_pairMass_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] {ι : Type*}
    (O O' : Finset ι) (w w' : ι → RSample → ℝ≥0∞)
    (A A' : ι → Set RSample) (B H : ι → ι → Set PairSample) (K p : ℝ≥0∞)
    (hw : ∀ i ∈ O, Measurable (w i)) (hw' : ∀ j ∈ O', Measurable (w' j))
    (hA : ∀ i ∈ O, MeasurableSet (A i)) (hA' : ∀ j ∈ O', MeasurableSet (A' j))
    (hB : ∀ i ∈ O, ∀ j ∈ O', pairLaw F (B i j) ≤ p)
    (hK : ∀ i ∈ O, ∀ j ∈ O', ∀ᵐ z ∂pairLaw F,
      w i (sampleOf false z) * w' j (sampleOf true z) ≤ K)
    (hcover : ∀ i ∈ O, ∀ j ∈ O', ∀ᵐ z ∂pairLaw F,
      w i (sampleOf false z) ≠ 0 → w' j (sampleOf true z) ≠ 0 →
      z ∈ H i j → sampleOf false z ∈ A i ∨ sampleOf true z ∈ A' j ∨ z ∈ B i j) :
    pairMass F O O' w w' (fun i j => (H i j).indicator 1) ≤
      (∑ i ∈ O, ∫⁻ x in A i, w i x ∂sampleLaw F) *
        (∑ j ∈ O', ∫⁻ y, w' j y ∂sampleLaw F) +
      (∑ i ∈ O, ∫⁻ x, w i x ∂sampleLaw F) *
        (∑ j ∈ O', ∫⁻ y in A' j, w' j y ∂sampleLaw F) +
      (O.card : ℝ≥0∞) * O'.card * (K * p) := by
  classical
  let v (i : ι) := (A i).indicator (w i)
  let v' (j : ι) := (A' j).indicator (w' j)
  let bad (i j : ι) (z : PairSample) := (B i j).indicator (fun _ => K) z
  have hm i (hi : i ∈ O) j (hj : j ∈ O') :
      (∫⁻ z, w i (sampleOf false z) * w' j (sampleOf true z) *
        (H i j).indicator 1 z ∂pairLaw F) ≤
      ((∫⁻ x in A i, w i x ∂sampleLaw F) * (∫⁻ y, w' j y ∂sampleLaw F) +
        (∫⁻ x, w i x ∂sampleLaw F) * (∫⁻ y in A' j, w' j y ∂sampleLaw F)) + K * p := by
    let l (z : PairSample) := v i (sampleOf false z) * w' j (sampleOf true z)
    let r (z : PairSample) := w i (sampleOf false z) * v' j (sampleOf true z)
    have hv : Measurable (v i) := (hw i hi).indicator (hA i hi)
    have hv' : Measurable (v' j) := (hw' j hj).indicator (hA' j hj)
    have hl : Measurable l := (hv.comp (measurable_sampleOf false)).mul
      ((hw' j hj).comp (measurable_sampleOf true))
    have hr : Measurable r := ((hw i hi).comp (measurable_sampleOf false)).mul
      (hv'.comp (measurable_sampleOf true))
    calc
      _ ≤ ∫⁻ z, l z + r z + bad i j z ∂pairLaw F := by
        apply lintegral_mono_ae
        filter_upwards [hK i hi j hj, hcover i hi j hj] with z hKz hz
        by_cases h : z ∈ H i j
        · rw [indicator_of_mem h, Pi.one_apply, mul_one]
          by_cases h₀ : w i (sampleOf false z) = 0
          · simp only [h₀, zero_mul, zero_le]
          by_cases h₁ : w' j (sampleOf true z) = 0
          · simp only [h₁, mul_zero, zero_le]
          rcases hz h₀ h₁ h with hlz | hrz | hbz
          · simp only [l, v, indicator_of_mem hlz]
            exact (le_self_add ..).trans (le_self_add ..)
          · simp only [r, v', indicator_of_mem hrz]
            exact (le_add_self ..).trans (le_self_add ..)
          · dsimp only [bad]
            rw [indicator_of_mem hbz]
            exact hKz.trans (le_add_self ..)
        · simp only [indicator_of_notMem h, mul_zero, zero_le]
      _ ≤ _ := by
        rw [lintegral_add_left (show Measurable (fun z => l z + r z) from hl.add hr),
          lintegral_add_left hl]
        change (∫⁻ z, v i (sampleOf false z) * w' j (sampleOf true z) ∂pairLaw F) +
          (∫⁻ z, w i (sampleOf false z) * v' j (sampleOf true z) ∂pairLaw F) +
          (∫⁻ z, bad i j z ∂pairLaw F) ≤ _
        rw [typA_lintegral_pair F hv (hw' j hj), typA_lintegral_pair F (hw i hi) hv']
        dsimp only [v, v', bad]
        rw [lintegral_indicator (hA i hi), lintegral_indicator (hA' j hj)]
        apply add_le_add_right
        refine (lintegral_indicator_const_le _ _).trans ?_
        gcongr
        exact hB i hi j hj
  unfold pairMass
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hm i hi j hj).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul, mul_assoc]
  apply le_of_eq
  congr 1
  ac_rfl

/-- A common power for the two marginal weighted losses and the simultaneous pair loss. -/
theorem typA_mass_budget (n c₁ c₂ ε P₀ a C₁ C₂ C₃ K : ℝ)
    (hn : 1 ≤ n) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K) :
    let c := min (min c₁ c₂ - ε) (P₀ - a)
    ENNReal.ofReal (C₁ * n ^ (-c₁)) * ENNReal.ofReal (K * n ^ ε) +
        ENNReal.ofReal (K * n ^ ε) * ENNReal.ofReal (C₂ * n ^ (-c₂)) +
        ENNReal.ofReal (C₃ * n ^ a) * ENNReal.ofReal (n ^ (-P₀)) ≤
      ENNReal.ofReal ((K * (C₁ + C₂) + C₃) * n ^ (-c)) := by
  intro c
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hc₁ : -c₁ + ε ≤ -c := by
    have H := (min_le_left (min c₁ c₂ - ε) (P₀ - a)).trans
      (sub_le_sub_right (min_le_left c₁ c₂) ε)
    dsimp [c]
    linarith only [H]
  have hc₂ : ε + -c₂ ≤ -c := by
    have H := (min_le_left (min c₁ c₂ - ε) (P₀ - a)).trans
      (sub_le_sub_right (min_le_right c₁ c₂) ε)
    dsimp [c]
    linarith only [H]
  have hc₃ : a + -P₀ ≤ -c := by
    have H := min_le_right (min c₁ c₂ - ε) (P₀ - a)
    dsimp [c]
    linarith only [H]
  rw [← ENNReal.ofReal_mul (show 0 ≤ C₁ * n ^ (-c₁) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ K * n ^ ε by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ C₃ * n ^ a by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C₁ * K * n ^ (-c₁ + ε) + K * C₂ * n ^ (ε + -c₂) + C₃ * n ^ (a + -P₀) := by
      simp only [Real.rpow_add hn₀]
      ring
    _ ≤ C₁ * K * n ^ (-c) + K * C₂ * n ^ (-c) + C₃ * n ^ (-c) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hc₁) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hc₂) (by positivity)))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hc₃) hC₃)
    _ = _ := by ring

/-- The first-moment bound for nonnegative real weights is also the bound for their extended
nonnegative integrals. -/
theorem typA_lintegral_sum_of_integral_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Finset ι) (w : ι → Ω → ℝ) (C : ℝ)
    (hi : ∀ i ∈ S, Integrable (w i) P) (h₀ : ∀ i ∈ S, ∀ x, 0 ≤ w i x)
    (hC : ∑ i ∈ S, ∫ x, w i x ∂P ≤ C) :
    ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (w i x) ∂P ≤ ENNReal.ofReal C := by
  calc
    _ = ∑ i ∈ S, ENNReal.ofReal (∫ x, w i x ∂P) := by
      exact Finset.sum_congr rfl fun i hi' =>
        (ofReal_integral_eq_lintegral_ofReal (hi i hi') (ae_of_all _ (h₀ i hi'))).symm
    _ = ENNReal.ofReal (∑ i ∈ S, ∫ x, w i x ∂P) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi' => integral_nonneg (h₀ i hi')]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hC

/-- The two good-mark events may be intersected, adding their weighted losses. -/
theorem typA_weighted_inter {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Finset ι) (w : ι → Ω → ℝ≥0∞) (G H : ι → Set Ω) :
    ∑ i ∈ S, ∫⁻ x in (G i ∩ H i)ᶜ, w i x ∂P ≤
      (∑ i ∈ S, ∫⁻ x in (G i)ᶜ, w i x ∂P) + (∑ i ∈ S, ∫⁻ x in (H i)ᶜ, w i x ∂P) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [compl_inter]
  exact lintegral_union_le (w i) _ _

/-- The deterministic site bound is small enough to convert polynomial probability losses
to weighted losses. It is uniform in the problem and site. -/
theorem typA_pairWeight_power_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (B₀ a : ℝ) (hB₀ : 0 ≤ B₀) (ha : 0 < a) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ (h₀ : ℝ) (pr : LayerProblem)
      (e : Bool) (o : Site) (ω : RSample),
      (∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
        IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) .A ω W) →
      pairWeight μ t k h₀ B₀ pr e o ω ≤ ENNReal.ofReal (((k : ℝ) ^ 20) ^ a) := by
  obtain ⟨kd, hd⟩ := one_add_lagWindow_sq_div_le F hU P hP μ hμ
  obtain ⟨kp, hp⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le (2 * B₀) ha (show 0 < (1 / 9 : ℝ) by norm_num))
  refine ⟨max 1 (max kd kp), ?_⟩
  intro k hk t ht h₀ pr e o ω hu
  let L := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let d := respShift μ k t
  let b := lagWindow μ t B₀ (k ^ 20) L
  let p := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  have hk₁ : 1 ≤ k := (le_max_left ..).trans hk
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have hb : 0 ≤ b := by
    unfold b lagWindow
    rw [Nat.cast_pow]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _) (FPPLattice.Provider.scaleR_spec μ hL
    t).1.le
  have hD := hd k ((le_max_left ..).trans ((le_max_right ..).trans hk)) t
    (ht.trans (by norm_num)) B₀ hB₀
  have hE := hp k ((le_max_right ..).trans ((le_max_right ..).trans hk))
  have hl : siteLambda μ t L d (k ^ 20) p b ω o ≤ 1 + 4 * b ^ 2 / d := by
    classical
    simpa only [Finset.sum_singleton, Prod.eta] using
      sum_siteLambda_le μ t L d (k ^ 20) p b hb ω hu o.1 {o.2}
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 1 + 4 * b ^ 2 / d := hl
    _ ≤ 9 * Real.log n ^ (2 * B₀) := hD
    _ ≤ n ^ a := by linarith only [hE]

/-- The probability loss may be multiplied by both site factors and both deterministic
weight bounds before the final power comparison. -/
theorem typA_pairMass_power_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] {ι : Type*}
    (O O' : Finset ι) (w w' : ι → RSample → ℝ≥0∞)
    (A A' : ι → Set RSample) (B H : ι → ι → Set PairSample)
    (n : ℝ) (hn : 1 ≤ n) (M a ε P₀ c₁ c₂ C₁ C₂ Cb K : ℝ)
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCb : 0 ≤ Cb) (hK : 0 ≤ K)
    (hO : (O.card : ℝ) ≤ M * n ^ a) (hO' : (O'.card : ℝ) ≤ M * n ^ a)
    (hw : ∀ i ∈ O, Measurable (w i)) (hw' : ∀ j ∈ O', Measurable (w' j))
    (hA : ∀ i ∈ O, MeasurableSet (A i)) (hA' : ∀ j ∈ O', MeasurableSet (A' j))
    (hB : ∀ i ∈ O, ∀ j ∈ O', pairLaw F (B i j) ≤ ENNReal.ofReal (Cb * n ^ (-P₀)))
    (hw₁ : ∑ i ∈ O, ∫⁻ x, w i x ∂sampleLaw F ≤ ENNReal.ofReal (K * n ^ ε))
    (hw₂ : ∑ j ∈ O', ∫⁻ x, w' j x ∂sampleLaw F ≤ ENNReal.ofReal (K * n ^ ε))
    (hA₁ : ∑ i ∈ O, ∫⁻ x in A i, w i x ∂sampleLaw F ≤ ENNReal.ofReal (C₁ * n ^ (-c₁)))
    (hA₂ : ∑ j ∈ O', ∫⁻ x in A' j, w' j x ∂sampleLaw F ≤ ENNReal.ofReal (C₂ * n ^ (-c₂)))
    (hK₁ : ∀ i ∈ O, ∀ j ∈ O', ∀ᵐ z ∂pairLaw F,
      w i (sampleOf false z) * w' j (sampleOf true z) ≤ ENNReal.ofReal (n ^ (2 : ℝ)))
    (hcover : ∀ i ∈ O, ∀ j ∈ O', ∀ᵐ z ∂pairLaw F,
      w i (sampleOf false z) ≠ 0 → w' j (sampleOf true z) ≠ 0 →
      z ∈ H i j → sampleOf false z ∈ A i ∨ sampleOf true z ∈ A' j ∨ z ∈ B i j) :
    let c := min (min c₁ c₂ - ε) (P₀ - (2 * a + 2))
    pairMass F O O' w w' (fun i j => (H i j).indicator 1) ≤
      ENNReal.ofReal ((K * (C₁ + C₂) + M ^ 2 * Cb) * n ^ (-c)) := by
  dsimp only
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hcard : (O.card : ℝ≥0∞) ≤ ENNReal.ofReal (M * n ^ a) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hO
  have hcard' : (O'.card : ℝ≥0∞) ≤ ENNReal.ofReal (M * n ^ a) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hO'
  refine (typA_pairMass_le F O O' w w' A A' B H _ _ hw hw' hA hA' hB hK₁ hcover).trans ?_
  have hP : (O.card : ℝ≥0∞) * O'.card *
      (ENNReal.ofReal (n ^ (2 : ℝ)) * ENNReal.ofReal (Cb * n ^ (-P₀))) ≤
      ENNReal.ofReal (M ^ 2 * Cb * n ^ (2 * a + 2)) * ENNReal.ofReal (n ^ (-P₀)) := by
    calc
      _ ≤ ENNReal.ofReal (M * n ^ a) * ENNReal.ofReal (M * n ^ a) *
          (ENNReal.ofReal (n ^ (2 : ℝ)) * ENNReal.ofReal (Cb * n ^ (-P₀))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (show 0 ≤ M * n ^ a by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hn₀.le _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show 2 * a + 2 = a + a + 2 by ring, Real.rpow_add hn₀ (a + a) 2,
          Real.rpow_add hn₀ a a]
        ring
  exact (add_le_add (add_le_add (mul_le_mul' hA₁ hw₂) (mul_le_mul' hw₁ hA₂)) hP).trans
    (typA_mass_budget n c₁ c₂ ε P₀ (2 * a + 2) C₁ C₂ (M ^ 2 * Cb) K
      hn hC₁ hC₂ (by positivity) hK)

/-- The probability of a measurable event in either original sample is unchanged by lifting
it to the pair law. -/
theorem typA_measure_sample_preimage (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (e : Bool) (S : Set RSample) (hS : MeasurableSet S) :
    pairLaw F (sampleOf e ⁻¹' S) = sampleLaw F S := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let p := measurePreserving_sampleOf F
  cases e
  · exact (measurePreserving_fst.comp p).measure_preimage hS.nullMeasurableSet
  · exact (measurePreserving_snd.comp p).measure_preimage hS.nullMeasurableSet

end FPPCurvature
