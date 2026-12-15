/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173RootContrastMultiplier

/-! # Strong square-root contrast transfer with the exact half factor -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173

noncomputable section

private theorem root_contrast_sq_bound (a b t q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let m := rootContrastMultiplier a b
    (t*(Real.sqrt a-Real.sqrt b)-q/2)^2 ≤ 3 *
      ((if a < 1/2 ∧ b < 1/2 then t^2 else 0) +
        4*(t*(a-b)-q)^2 + ((m-1/2)*q)^2) := by
  dsimp only
  let x := Real.sqrt a
  let y := Real.sqrt b
  let m := rootContrastMultiplier a b
  let s := x+y
  let V := t*(x-y)
  let U := t*(a-b)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hxy : 0 ≤ s := add_nonneg hx hy
  have hxa : x^2 = a := Real.sq_sqrt ha
  have hyb : y^2 = b := Real.sq_sqrt hb
  have hu : U = s*V := by dsimp [U, s, V]; rw [← hxa, ← hyb]; ring
  have hm : 0 ≤ m := (rootContrastMultiplier_bounds _ _).1
  have hm₂ : m ≤ 2 := (rootContrastMultiplier_bounds _ _).2.1
  have hms : m*s ≤ 1 := by
    have hpos : 0 < max s (1/2) := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_right _ _)
    change (max s (1/2))⁻¹ * s ≤ 1
    rw [inv_mul_eq_div]
    exact (div_le_one hpos).2 (le_max_left _ _)
  have hRes : (V-m*U)^2 ≤ (if a < 1/2 ∧ b < 1/2 then t^2 else 0) := by
    split
    next h =>
      have hV : (x-y)^2 ≤ 1 := Call26.root_difference_sq_le_one_on_bad x y (1/2)
        hx hy (by norm_num) (by rw [hxa]; exact h.1) (by rw [hyb]; exact h.2)
      have hδ : 0 ≤ 1-m*s := sub_nonneg.mpr hms
      have hδ₁ : 1-m*s ≤ 1 := sub_le_self _ (mul_nonneg hm hxy)
      calc
        _ = (1-m*s)^2 * (t^2*(x-y)^2) := by rw [hu]; dsimp [V]; ring
        _ ≤ 1 * (t^2*1) := mul_le_mul
          (by simpa using pow_le_pow_left₀ hδ hδ₁ 2)
          (mul_le_mul_of_nonneg_left hV (sq_nonneg _)) (by positivity) zero_le_one
        _ = _ := by ring
    next h =>
      have hg : (1/2 : ℝ) ≤ a ∨ (1/2 : ℝ) ≤ b := by
        by_cases ha' : a < 1/2
        · exact Or.inr (le_of_not_gt fun hb' ↦ h ⟨ha', hb'⟩)
        · exact Or.inl (le_of_not_gt ha')
      have hS : (1/2 : ℝ) ≤ s := Call26.root_sum_ge_on_good x y (1/2) (1/2)
        hx hy (by norm_num) (by rwa [hxa, hyb])
      have hs : m*s = 1 := by
        change (max s (1/2))⁻¹ * s = 1
        rw [max_eq_left hS, inv_mul_cancel₀ ((by norm_num : (0:ℝ) < 1/2).trans_le hS).ne']
      have : V-m*U = 0 := by rw [hu, ← mul_assoc, hs, one_mul, sub_self]
      rw [this, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hMul : (m*(U-q))^2 ≤ 4*(U-q)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_left₀ hm hm₂ 2]) (sq_nonneg _)
  change (V-q/2)^2 ≤ _
  have hMix : (V-q/2)^2 ≤ 3 * ((V-m*U)^2 + (m*(U-q))^2 + ((m-1/2)*q)^2) := by
    nlinarith only [sq_nonneg ((V-m*U)-m*(U-q)),
      sq_nonneg ((V-m*U)-(m-1/2)*q), sq_nonneg (m*(U-q)-(m-1/2)*q)]
  exact hMix.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hRes hMul) le_rfl) (by norm_num))

variable {Ω I : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {l : Filter I} [l.IsCountablyGenerated]

/-- For square-integrable real errors the `L²` seminorm is the square root
of their actual squared integral. -/
theorem eLpNorm_two_eq_sqrt_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 Q) :
    eLpNorm f 2 Q = ENNReal.ofReal (Real.sqrt (∫ w, (f w)^2 ∂Q)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

variable [IsFiniteMeasure Q]

/-- Strong `L²` transfer for nonnegative likelihoods, with the limiting
contrast multiplied by one half. Only an exceptional-set tail is required;
no reciprocal-density moment enters the estimate. -/
theorem root_contrast_sq_integral_tendsto {f g : I → Ω → ℝ} {t : I → ℝ} {q : Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hn : ∀ i, ∀ᵐ w ∂Q, 0 ≤ f i w ∧ 0 ≤ g i w) (hq : MemLp q 2 Q)
    (hf₁ : TendstoInMeasure Q f l (fun _ ↦ 1)) (hg₁ : TendstoInMeasure Q g l (fun _ ↦ 1))
    (hD : ∀ i, MemLp (fun w ↦ t i * (f i w - g i w) - q w) 2 Q)
    (hlim : Tendsto (fun i ↦ ∫ w, (t i * (f i w - g i w) - q w) ^ 2 ∂Q) l (𝓝 0))
    (htail : Tendsto (fun i ↦ (t i) ^ 2 * (Q {w | f i w < 1/2 ∧ g i w < 1/2}).toReal) l (𝓝 0)) :
    (∀ i, MemLp (fun w ↦ t i*(Real.sqrt (f i w)-Real.sqrt (g i w))-q w/2) 2 Q) ∧
      Tendsto (fun i ↦ ∫ w, (t i*(Real.sqrt (f i w)-Real.sqrt (g i w))-q w/2)^2 ∂Q) l (𝓝 0) := by
  let m := fun i w ↦ rootContrastMultiplier (f i w) (g i w)
  let bad := fun i ↦ {w | f i w < 1/2 ∧ g i w < 1/2}
  have hm (i : I) : Measurable (m i) :=
    continuous_rootContrastMultiplier.measurable.comp ((hf i).prodMk (hg i))
  have hbad (i : I) : MeasurableSet (bad i) :=
    (measurableSet_lt (hf i) measurable_const).inter (measurableSet_lt (hg i) measurable_const)
  have hqTail := Call26.bounded_multiplier_sq_integral_tendsto hq (fun i ↦ (hm i).aemeasurable)
    (fun i ↦ Eventually.of_forall (fun w ↦ (rootContrastMultiplier_bounds (f i w) (g i w)).2.2))
    (rootContrastMultiplier_tendstoInMeasure hf₁ hg₁)
  have hBound (i : I) :
      MemLp (fun w ↦ t i*(Real.sqrt (f i w)-Real.sqrt (g i w))-q w/2) 2 Q ∧
        (∫ w, (t i*(Real.sqrt (f i w)-Real.sqrt (g i w))-q w/2)^2 ∂Q) ≤
          3 * ((t i)^2 * (Q (bad i)).toReal +
            4*(∫ w, (t i*(f i w-g i w)-q w)^2 ∂Q) + ∫ w, ((m i w-1/2)*q w)^2 ∂Q) := by
    let E := (bad i).indicator fun _ ↦ (t i)^2
    let F := fun w ↦ 4*(t i*(f i w-g i w)-q w)^2
    let G := fun w ↦ ((m i w-1/2)*q w)^2
    have hE : Integrable E Q := (integrable_const _).indicator (hbad i)
    have hF : Integrable F Q := (hD i).integrable_sq.const_mul 4
    have hG : Integrable G Q := by
      refine (hq.integrable_sq.const_mul (2^2)).mono' ?_ ?_
      · exact ((((hm i).aemeasurable.sub aemeasurable_const).mul
          hq.aemeasurable).pow_const 2).aestronglyMeasurable
      · filter_upwards with w
        have hA := (rootContrastMultiplier_bounds (f i w) (g i w)).2.2
        simp only [G, Real.norm_eq_abs]
        rw [abs_of_nonneg (sq_nonneg _), mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (m i w-1/2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hA 2
    let R := fun w ↦ t i*(Real.sqrt (f i w)-Real.sqrt (g i w))-q w/2
    have hi : (∫ w, 3*(E w+F w+G w) ∂Q) =
        3 * ((t i)^2 * (Q (bad i)).toReal +
          4*(∫ w, (t i*(f i w-g i w)-q w)^2 ∂Q) + ∫ w, ((m i w-1/2)*q w)^2 ∂Q) := by
      have hEF : Integrable (fun w ↦ E w+F w) Q := hE.add hF
      rw [integral_const_mul, integral_add hEF hG, integral_add hE hF]
      simp only [E, F, G, integral_indicator_const _ (hbad i), integral_const_mul,
        smul_eq_mul, measureReal_def]
      ring
    have hbnd : ∀ᵐ w ∂Q, R w ^ 2 ≤ 3*(E w+F w+G w) := by
      filter_upwards [hn i] with w hw
      have h := root_contrast_sq_bound (f i w) (g i w) (t i) (q w) hw.1 hw.2
      by_cases hMem : f i w < 1/2 ∧ g i w < 1/2
      · simpa only [R, E, F, G, indicator, bad, mem_ofPred_eq, hMem, ite_true] using h
      · simpa only [R, E, F, G, indicator, bad, mem_ofPred_eq, hMem, ite_false] using h
    have hRm : AEMeasurable R Q :=
      (((Real.continuous_sqrt.measurable.comp (hf i)).sub
        (Real.continuous_sqrt.measurable.comp (hg i))).const_mul (t i)).aemeasurable.sub
        (hq.aemeasurable.div_const 2)
    have hInt : Integrable (fun w ↦ 3*(E w+F w+G w)) Q := ((hE.add hF).add hG).const_mul 3
    refine ⟨(memLp_two_iff_integrable_sq hRm.aestronglyMeasurable).2 ?_, ?_⟩
    · exact hInt.mono' (hRm.pow_const 2).aestronglyMeasurable (by
        filter_upwards [hbnd] with w hw
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (R w))] using hw)
    · rw [← hi]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hInt hbnd
  have hup := (tendsto_const_nhds (x := (3:ℝ))).mul
    ((htail.add ((tendsto_const_nhds (x := (4:ℝ))).mul hlim)).add hqTail)
  refine ⟨fun i ↦ (hBound i).1, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using hup) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun i ↦ (hBound i).2)

end
end C173
