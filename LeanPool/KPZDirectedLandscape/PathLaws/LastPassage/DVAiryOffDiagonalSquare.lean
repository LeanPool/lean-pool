/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelProjection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryIntegratedDiagonal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelWindowBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelWronskian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # DV airy off diagonal square -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
/-- The window estimate of Dauvergne–Virág, Corollary 5.6, equations (44)–(45),
gives a uniform square bound on the bounded corner of the cross region. -/
theorem physical_airy_corner_square_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a x y : ℝ, 1 ≤ a →
      -a ≤ x → x ≤ -a / 2 → -2 * a ≤ y → y ≤ -a →
      physicalAirySpectralKernel 0 x y ^ 2 ≤ C * a := by
  obtain ⟨B, hB, hwindow⟩ := physical_airy_kernel_window_bounds
  refine ⟨2 * B ^ 2, by positivity, ?_⟩
  intro a x y ha hx hx' hy hy'
  have ha2 : 1 ≤ 2 * a := by linarith
  have hL : 0 ≤ 2 * a := by linarith
  have hxI : x ∈ Icc (-(2 * a)) (-(2 * a) + 2 * a) := by
    constructor <;> linarith
  have hyI : y ∈ Icc (-(2 * a)) (-(2 * a) + 2 * a) := by
    constructor <;> linarith
  have h := (hwindow (2 * a) (2 * a) ha2 hL).1 x hxI y hyI
  have hs : (Real.sqrt (2 * a)) ^ 2 = 2 * a := Real.sq_sqrt hL
  have hn : 0 ≤ B * Real.sqrt (2 * a) := mul_nonneg hB.le (Real.sqrt_nonneg _)
  have hsq := sq_le_sq₀ (abs_nonneg (physicalAirySpectralKernel 0 x y)) hn |>.2 h
  rw [sq_abs, mul_pow, hs] at hsq
  nlinarith

private theorem physical_airy_square_section (x : ℝ) :
    Integrable (fun y => physicalAirySpectralKernel 0 x y ^ 2) volume ∧
    (∫ y, physicalAirySpectralKernel 0 x y ^ 2) = physicalAirySpectralKernel 0 x x := by
  let K := physicalAirySpectralKernel 0
  let F : ℝ × ℝ → ℝ := fun p => K p.1 p.2 ^ 2
  have hsym (y : ℝ) : K x y = K y x := by
    simp only [K, physicalAirySpectralKernel, lt_self_iff_false, ite_false,
      zero_mul, Real.exp_zero, one_mul]
    congr 1
    funext u
    ring
  have h := physical_airy_kernel_projection x x
  change Integrable (fun y => K x y * K y x) volume ∧
    (∫ y, K x y * K y x) = K x x at h
  simp_rw [← hsym] at h
  simpa only [F, pow_two, K] using h

/-- The equal-time kernel in Dauvergne–Virág, Definition 2.3, equation (3), is
projected here to obtain the exact squared-kernel decomposition. -/
theorem physical_airy_off_diagonal_square (a : ℝ) :
    let B := Ici (-a)
    let K := physicalAirySpectralKernel 0
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (B ×ˢ B) (volume.prod volume) ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (B ×ˢ Bᶜ) (volume.prod volume) ∧
    (∫ x in B, K x x) - (∫ p in B ×ˢ B, K p.1 p.2 ^ 2 ∂(volume.prod volume)) =
      ∫ p in B ×ˢ Bᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume) := by
  dsimp only
  let B : Set ℝ := Ici (-a)
  let K := physicalAirySpectralKernel 0
  let F : ℝ × ℝ → ℝ := fun p => K p.1 p.2 ^ 2
  have hsec (x : ℝ) : Integrable (fun y => F (x, y)) volume ∧
      (∫ y, F (x, y)) = K x x := by
    simpa only [F, K] using physical_airy_square_section x
  have hmeas : AEStronglyMeasurable F ((volume.restrict B).prod volume) := by
    exact ((measurable_physicalAiry_entry measurable_const measurable_fst measurable_snd).pow_const
      2).aestronglyMeasurable
  have hprod : Integrable F ((volume.restrict B).prod volume) := by
    -- The integral of the section norm is the integrable diagonal trace.
    apply (integrable_prod_iff hmeas).2
    refine ⟨Filter.Eventually.of_forall fun x => (hsec x).1, ?_⟩
    have heq : (fun x => ∫ y, ‖F (x, y)‖) = fun x => K x x := by
      funext x
      calc
        _ = ∫ y, F (x, y) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by
            simp only [Real.norm_eq_abs, F, abs_of_nonneg (sq_nonneg (K x y))]
        _ = K x x := (hsec x).2
    rw [heq]
    exact (physical_airy_integral_diagonal_eq a).1
  have hfull : IntegrableOn F (B ×ˢ univ) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hprod
  have hBB : IntegrableOn F (B ×ˢ B) (volume.prod volume) :=
    hfull.mono_set (prod_mono_right (subset_univ _))
  have hBc : IntegrableOn F (B ×ˢ Bᶜ) (volume.prod volume) :=
    hfull.mono_set (prod_mono_right (subset_univ _))
  refine ⟨hBB, hBc, ?_⟩
  -- Split each full-line section at the actual closed-ray boundary and use Fubini.
  have hsplit (x : ℝ) : (∫ y in B, F (x, y)) + (∫ y in Bᶜ, F (x, y)) = K x x := by
    rw [integral_add_compl measurableSet_Ici (hsec x).1, (hsec x).2]
  have hp1 : Integrable F ((volume.restrict B).prod (volume.restrict B)) := by
    rwa [Measure.prod_restrict]
  have hp2 : Integrable F ((volume.restrict B).prod (volume.restrict Bᶜ)) := by
    rwa [Measure.prod_restrict]
  have h1 := integral_prod F hp1
  have h2 := integral_prod F hp2
  rw [Measure.prod_restrict] at h1 h2
  change (∫ x in B, K x x) - (∫ p in B ×ˢ B, F p ∂(volume.prod volume)) =
    ∫ p in B ×ˢ Bᶜ, F p ∂(volume.prod volume)
  rw [h1, h2]
  have hs : (∫ x in B, K x x) =
      (∫ x in B, ∫ y in B, F (x, y)) + (∫ x in B, ∫ y in Bᶜ, F (x, y)) := by
    rw [← integral_add hp1.integral_prod_left hp2.integral_prod_left]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hsplit x).symm)
  linarith

private theorem cross_fubini (a : ℝ) :
    let F := fun x y : ℝ => physicalAirySpectralKernel 0 x y ^ 2
    IntegrableOn (fun x => ∫ y in Iio (-a), F x y) (Ici (-a)) ∧
    (∫ p in Ici (-a) ×ˢ (Ici (-a))ᶜ, F p.1 p.2 ∂(volume.prod volume)) =
      ∫ x in Ici (-a), ∫ y in Iio (-a), F x y := by
  have h := (physical_airy_off_diagonal_square a).2.1
  rw [compl_Ici, IntegrableOn, ← Measure.prod_restrict] at h
  exact ⟨h.integral_prod_left, by
    rw [compl_Ici, ← Measure.prod_restrict]
    exact integral_prod _ h⟩

private theorem cross_section (a x : ℝ) :
    Integrable (fun y => physicalAirySpectralKernel 0 x y ^ 2) ∧
    (∫ y in Iio (-a), physicalAirySpectralKernel 0 x y ^ 2) ≤
      physicalAirySpectralKernel 0 x x := by
  have h := physical_airy_square_section x
  exact ⟨h.1, h.2 ▸ setIntegral_le_integral h.1
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)⟩

private theorem integral_split_Ioc {f : ℝ → ℝ} {l m r : ℝ}
    (hl : l ≤ m) (hr : m ≤ r) (hf : IntegrableOn f (Ioc l r)) :
    (∫ x in Ioc l r, f x) = (∫ x in Ioc l m, f x) + ∫ x in Ioc m r, f x := by
  have hd : Disjoint (Ioc l m) (Ioc m r) := Set.disjoint_left.mpr fun _ hx hy =>
    hy.1.not_ge hx.2
  rw [← Ioc_union_Ioc_eq_Ioc hl hr,
    setIntegral_union hd measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hr))
      (hf.mono_set (Ioc_subset_Ioc_left hl))]
private theorem integral_split_ray {f : ℝ → ℝ} {l m : ℝ} (hl : l ≤ m)
    (hf : IntegrableOn f (Ioi l)) :
    (∫ x in Ioi l, f x) = (∫ x in Ioc l m, f x) + ∫ x in Ioi m, f x := by
  rw [← Ioc_union_Ioi_eq_Ioi hl]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => hy.not_ge hx.2)
    measurableSet_Ioi (hf.mono_set fun _ hx => hx.1) (hf.mono_set (Ioi_subset_Ioi hl))

private theorem negative_power_tail {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => (-y) ^ (-(3 / 2) : ℝ)) (Iio (-c)) ∧
    (∫ y in Iio (-c), (-y) ^ (-(3 / 2) : ℝ)) = 2 * (Real.sqrt c)⁻¹ := by
  have hpow : (-(3 / 2) : ℝ) < -1 := by norm_num
  have h := integrableOn_Ioi_rpow_of_lt hpow hc
  have hneg := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
    (Homeomorph.neg ℝ).measurableEmbedding).2 h
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, neg_preimage, neg_Ioi] using hneg
  · have hv := integral_Ioi_rpow_of_lt hpow hc
    calc
      _ = ∫ y in Iic (-c), (-y) ^ (-(3 / 2) : ℝ) := integral_Iic_eq_integral_Iio.symm
      _ = ∫ z in Ioi c, z ^ (-(3 / 2) : ℝ) := by
        simpa only [neg_neg] using integral_comp_neg_Iic (-c) (fun z => z ^ (-(3 / 2) : ℝ))
      _ = _ := by
        rw [hv, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
        ring

private theorem inverse_square_tail {b c : ℝ} (h : c < b) :
    IntegrableOn (fun y : ℝ => 1 / (b - y) ^ 2) (Iio c) ∧
    (∫ y in Iio c, 1 / (b - y) ^ 2) = 1 / (b - c) := by
  have hi : IntegrableOn (fun z : ℝ => 1 / (b + z) ^ 2) (Ioi (-c)) := by
    have hg := integrableOn_add_rpow_Ioi_of_lt (m := b) (c := -c)
      (a := (-2 : ℝ)) (by norm_num) (by linarith)
    rw [show (fun z : ℝ => 1 / (b + z) ^ 2) = (fun z => (z + b) ^ (-2 : ℝ)) by
      funext z; norm_num [add_comm b, Real.rpow_neg_ofNat, zpow_neg, one_div]]
    exact hg
  refine ⟨by simpa only [sub_eq_add_neg] using hi.comp_neg_Iio, ?_⟩
  have hd (z : ℝ) (hz : z ∈ Ici (-c)) :
      HasDerivAt (fun z => -(1 / (b + z))) (1 / (b + z) ^ 2) z := by
    have hne : b + z ≠ 0 := by linarith [hz.out]
    convert (((hasDerivAt_const z (1 : ℝ)).div
      ((hasDerivAt_id z).const_add b) hne).neg) using 1
    · rfl
    · simp [id, neg_div]
  have ht : Tendsto (fun z => -(1 / (b + z))) atTop (𝓝 0) := by
    have htop : Tendsto (fun z : ℝ => b + z) atTop atTop := by
      simpa only [add_comm, id_eq] using tendsto_atTop_add_const_right atTop b tendsto_id
    simpa only [one_div, neg_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp htop).neg
  rw [← integral_Iic_eq_integral_Iio]
  change (∫ y in Iic c, (fun z : ℝ => 1 / (b + z) ^ 2) (-y)) = _
  rw [integral_comp_neg_Iic c (fun z => 1 / (b + z) ^ 2),
    integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  simp only [sub_eq_add_neg, neg_neg, zero_add]

private theorem wronskian_square_le {x y U V : ℝ} (hxy : y < x)
    (hU : physicalAiryProfile x ^ 2 * deriv physicalAiryProfile y ^ 2 ≤ U)
    (hV : deriv physicalAiryProfile x ^ 2 * physicalAiryProfile y ^ 2 ≤ V) :
    physicalAirySpectralKernel 0 x y ^ 2 ≤ 2 * (U + V) / (x - y) ^ 2 := by
  rw [(physical_airy_kernel_wronskian x y hxy.ne').2, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← mul_pow] at hU hV
  nlinarith only [hU, hV, sq_nonneg (physicalAiryProfile x * deriv physicalAiryProfile y +
    deriv physicalAiryProfile x * physicalAiryProfile y)]

private theorem negative_wronskian_square :
    ∃ D : ℝ, 0 < D ∧ ∀ p q : ℝ, 1 ≤ p → p < q →
      physicalAirySpectralKernel 0 (-p) (-q) ^ 2 ≤
        D * ((Real.sqrt p)⁻¹ * Real.sqrt q) / (q - p) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := physicalAiryProfile_negative_argument_squared_bounds
  refine ⟨4 * C ^ 2, by positivity, ?_⟩
  intro p q hp hpq
  have hq : 1 ≤ q := hp.trans hpq.le
  have hp0 : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
  have hq0 : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hs := Real.sqrt_le_sqrt hpq.le
  have bounds (r : ℝ) (hr : 1 ≤ r) :
      physicalAiryProfile (-r) ^ 2 ≤ C * (Real.sqrt r)⁻¹ ∧
      deriv physicalAiryProfile (-r) ^ 2 ≤ C * Real.sqrt r := by
    have hr0 : 0 ≤ r := by linarith
    simpa only [Real.rpow_neg hr0, ← Real.sqrt_eq_rpow] using hb r hr
  obtain ⟨hpA, hpD⟩ := bounds p hp
  obtain ⟨hqA, hqD⟩ := bounds q hq
  have hU := mul_le_mul hpA hqD (sq_nonneg _) (by positivity)
  have hV := mul_le_mul hpD hqA (sq_nonneg _) (by positivity)
  have hr : Real.sqrt p * (Real.sqrt q)⁻¹ ≤ (Real.sqrt p)⁻¹ * Real.sqrt q := by
    calc
      Real.sqrt p * (Real.sqrt q)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hq0]; exact hs
      _ ≤ _ := by rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hp0, one_mul]; exact hs
  have hw := wronskian_square_le (neg_lt_neg hpq) hU hV
  rw [show -p - -q = q - p by ring] at hw
  refine hw.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg C)]

private theorem positive_wronskian_square :
    ∃ D : ℝ, 0 < D ∧ ∀ x q : ℝ, -1 ≤ x → 2 ≤ q → -q < x →
      physicalAirySpectralKernel 0 x (-q) ^ 2 ≤
        D * Real.exp (-2 * x) * q ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, hb⟩ := physicalAiryProfile_negative_argument_squared_bounds
  obtain ⟨A, hA, hAb⟩ := physicalAiryProfile_exp_bound.2.2
  obtain ⟨B, hB, hBb⟩ := physicalAiryProfile_deriv_exp_bound.2.2
  refine ⟨8 * C * (A ^ 2 + B ^ 2 + 1), by positivity, ?_⟩
  intro x q hx hq hxy
  have he (v E : ℝ) (hE : 0 ≤ E) (h : |v| ≤ E * Real.exp (-x)) :
      v ^ 2 ≤ E ^ 2 * Real.exp (-2 * x) := by
    have hh := (sq_le_sq₀ (abs_nonneg v) (mul_nonneg hE (Real.exp_pos _).le)).2 h
    simpa only [sq_abs, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      show (2 : ℝ) * -x = -2 * x by ring] using hh
  have hq0 : 0 < q := by linarith
  obtain ⟨hqA, hqD⟩ := hb q (by linarith)
  have hqA' : physicalAiryProfile (-q) ^ 2 ≤ C * Real.sqrt q := by
    rw [Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow] at hqA
    have hs : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt (show 1 ≤ q by linarith)
    exact hqA.trans (mul_le_mul_of_nonneg_left
      ((inv_le_one_of_one_le₀ hs).trans hs) hC.le)
  rw [← Real.sqrt_eq_rpow] at hqD
  have hw := wronskian_square_le hxy
    (mul_le_mul (he _ _ hA (hAb x)) hqD (sq_nonneg _) (by positivity))
    (mul_le_mul (he _ _ hB (hBb x)) hqA' (sq_nonneg _) (by positivity))
  have hpow : q ^ (-(3 / 2) : ℝ) * q ^ 2 = Real.sqrt q := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq0, Real.sqrt_eq_rpow]
    norm_num
  apply hw.trans
  apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hxy))).2
  have hgap : q ^ 2 ≤ 4 * (x - -q) ^ 2 := by
    have hd : q ≤ 2 * (x - -q) := by linarith
    nlinarith only [sq_le_sq₀ hq0.le (show 0 ≤ 2 * (x - -q) by linarith) |>.2 hd]
  have hm := mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ 2 * C * (A ^ 2 + B ^ 2) * Real.exp (-2 * x) * q ^ (-(3 / 2) : ℝ) by positivity)
  rw [mul_assoc (2 * C * (A ^ 2 + B ^ 2) * Real.exp (-2 * x)), hpow] at hm
  nlinarith only [hm, show 0 ≤ 8 * C * Real.exp (-2 * x) * q ^ (-(3 / 2) : ℝ) *
    (x - -q) ^ 2 by positivity]

private theorem negative_far_square {D p q : ℝ} (hD : 0 ≤ D) (hp : 1 ≤ p)
    (hpq : p < q) (hgap : 2 * p ≤ q)
    (h : physicalAirySpectralKernel 0 (-p) (-q) ^ 2 ≤
      D * ((Real.sqrt p)⁻¹ * Real.sqrt q) / (q - p) ^ 2) :
    physicalAirySpectralKernel 0 (-p) (-q) ^ 2 ≤
      (4 * D * (Real.sqrt p)⁻¹) * q ^ (-(3 / 2) : ℝ) := by
  have hq : 0 < q := by linarith
  have hpw : q ^ (-(3 / 2) : ℝ) * q ^ 2 = Real.sqrt q := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq, Real.sqrt_eq_rpow]
    norm_num
  have hs : q ^ 2 ≤ 4 * (q - p) ^ 2 := by
    have hh := (sq_le_sq₀ hq.le (show 0 ≤ 2 * (q - p) by linarith)).2
      (show q ≤ 2 * (q - p) by linarith)
    nlinarith only [hh]
  refine h.trans ((div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hpq))).2 ?_)
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ D * (Real.sqrt p)⁻¹ * q ^ (-(3 / 2) : ℝ) by positivity)
  rw [mul_assoc (D * (Real.sqrt p)⁻¹), hpw] at hm
  nlinarith only [hm]

private theorem corner_square {D a p q : ℝ} (hD : 0 ≤ D) (ha : 2 ≤ a)
    (hp : a / 2 ≤ p) (hq : q ≤ 2 * a)
    (h : physicalAirySpectralKernel 0 (-p) (-q) ^ 2 ≤
      D * ((Real.sqrt p)⁻¹ * Real.sqrt q) / (q - p) ^ 2) :
    physicalAirySpectralKernel 0 (-p) (-q) ^ 2 ≤ 2 * D * (1 / (q - p) ^ 2) := by
  have hp0 : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt q ≤ 2 * Real.sqrt p := by
    calc
      _ ≤ Real.sqrt (4 * p) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]; norm_num
  have hr : (Real.sqrt p)⁻¹ * Real.sqrt q ≤ 2 := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hp0]
    exact hs
  have hb := mul_le_mul_of_nonneg_left hr hD
  rw [← mul_div_assoc, mul_one]
  exact h.trans (div_le_div_of_nonneg_right (by simpa only [mul_comm D 2] using hb) (sq_nonneg _))

private theorem integral_split_Iio {f : ℝ → ℝ} {l r : ℝ} (h : l ≤ r)
    (hf : IntegrableOn f (Iio r)) :
    (∫ y in Iio r, f y) = (∫ y in Iio l, f y) + ∫ y in Ico l r, f y := by
  rw [← Iio_union_Ico_eq_Iio h]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ hy hz => hy.not_ge hz.1)
    measurableSet_Ico (hf.mono_set (Iio_subset_Iio h)) (hf.mono_set fun _ hy => hy.2)
private theorem integral_split_Ico {f : ℝ → ℝ} {l m r : ℝ}
    (hl : l ≤ m) (hr : m ≤ r) (hf : IntegrableOn f (Ico l r)) :
    (∫ y in Ico l r, f y) = (∫ y in Ico l m, f y) + ∫ y in Ico m r, f y := by
  rw [← Ico_union_Ico_eq_Ico hl hr]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ hy hz => hy.2.not_ge hz.1)
    measurableSet_Ico (hf.mono_set (Ico_subset_Ico_right hr))
    (hf.mono_set (Ico_subset_Ico_left hl))

private theorem corner_integral_bound {a B D : ℝ} (ha : 2 ≤ a) (hD : 0 ≤ D)
    (hcap : ∀ x ∈ Ioc (-a) (-a / 2), ∀ y ∈ Ico (-2 * a) (-a),
      physicalAirySpectralKernel 0 x y ^ 2 ≤ B * a)
    (hgap : ∀ x ∈ Ioc (-a) (-a / 2), ∀ y ∈ Ico (-2 * a) (-a),
      physicalAirySpectralKernel 0 x y ^ 2 ≤ D * (1 / (x - y) ^ 2)) :
    IntegrableOn (fun x => ∫ y in Ico (-2 * a) (-a),
        physicalAirySpectralKernel 0 x y ^ 2) (Ioc (-a) (-a / 2)) ∧
    (∫ x in Ioc (-a) (-a / 2), ∫ y in Ico (-2 * a) (-a),
      physicalAirySpectralKernel 0 x y ^ 2) ≤ B + D + 2 * D * Real.log a := by
  -- Restrict the integrable cross kernel to the corner before applying Fubini.
  have h := (physical_airy_off_diagonal_square a).2.1.mono_set
    (show Ioc (-a) (-a / 2) ×ˢ Ico (-2 * a) (-a) ⊆ Ici (-a) ×ˢ (Ici (-a))ᶜ from
      prod_mono (fun _ hx => hx.1.le) (fun _ hy => not_le.mpr hy.2))
  rw [IntegrableOn, ← Measure.prod_restrict] at h
  have hi := h.integral_prod_left
  refine ⟨hi, ?_⟩
  let t := (Real.sqrt a)⁻¹
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 (by linarith)
  have ht : 0 < t := inv_pos.2 hs
  have ht1 : t ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (show 1 ≤ a by linarith))
  have hcut : -a + t ≤ -a / 2 := by linarith
  have hlow : -a ≤ -a + t := by linarith
  have hmass : t * Real.sqrt a = 1 := inv_mul_cancel₀ hs.ne'
  have hmass' : a * t = Real.sqrt a := by
    calc
      a * t = (t * Real.sqrt a) * Real.sqrt a := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt (by linarith)]
        ring
      _ = _ := by rw [hmass, one_mul]
  -- With u = x + a and v = -a - y, split the inner integral at v = t when u ≤ t.
  have hnear (x : ℝ) (hx : x ∈ Ioc (-a) (-a + t)) :
      (∫ y in Ico (-2 * a) (-a), physicalAirySpectralKernel 0 x y ^ 2) ≤
        (B + D) * Real.sqrt a := by
    have hx' := Ioc_subset_Ioc_right hcut hx
    have hleft : -2 * a ≤ -a - t := by linarith
    have hright : -a - t ≤ -a := by linarith
    rw [integral_split_Ico hleft hright (cross_section a x).1.integrableOn]
    have hc : (∫ y in Ico (-a - t) (-a), physicalAirySpectralKernel 0 x y ^ 2) ≤
        (B * a) * t := by
      calc
        _ ≤ ∫ _y in Ico (-a - t) (-a), B * a :=
          setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _)
            (fun y hy => hcap x hx' y ⟨hleft.trans hy.1, hy.2⟩)
            (integrableOn_const (by simp [Real.volume_Ico]))
        _ = _ := by rw [setIntegral_const, Measure.real, Real.volume_Ico,
                          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
                    ring
    have htail := inverse_square_tail (b := -a) (c := -a - t) (by linarith)
    have hd : (∫ y in Ico (-2 * a) (-a - t), physicalAirySpectralKernel 0 x y ^ 2) ≤
        D * Real.sqrt a := by
      have hm : IntegrableOn _ (Iio (-a - t)) := htail.1.const_mul D
      have hsub : Ico (-2 * a) (-a - t) ⊆ Iio (-a - t) := fun _ hy => hy.2
      calc
        _ ≤ ∫ y in Ico (-2 * a) (-a - t), D * (1 / (-a - y) ^ 2) := by
          refine setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) (fun y hy => ?_)
            (hm.mono_set hsub)
          have hby : 0 < -a - y := by linarith [hy.2]
          exact (hgap x hx' y ⟨hy.1, hy.2.trans_le hright⟩).trans
            (mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (sq_pos_of_pos hby)
                ((sq_le_sq₀ hby.le (by linarith [hx.1])).2 (by linarith [hx.1]))) hD)
        _ ≤ ∫ y in Iio (-a - t), D * (1 / (-a - y) ^ 2) :=
          setIntegral_mono_set hm (Filter.Eventually.of_forall fun _ => by positivity)
            (Filter.Eventually.of_forall hsub)
        _ = _ := by
          rw [integral_const_mul, htail.2, show -a - (-a - t) = t by ring]
          simp only [one_div, t, inv_inv]
    nlinarith only [hc, hd, congrArg (fun r => B * r) hmass']
  -- Above the threshold integrate the gap bound over the entire inner ray.
  have hfar (x : ℝ) (hx : x ∈ Ioc (-a + t) (-a / 2)) :
      (∫ y in Ico (-2 * a) (-a), physicalAirySpectralKernel 0 x y ^ 2) ≤
        D * (x + a)⁻¹ := by
    have htail := inverse_square_tail (b := x) (c := -a) (by linarith [hx.1])
    have hm : IntegrableOn _ (Iio (-a)) := htail.1.const_mul D
    have hsub : Ico (-2 * a) (-a) ⊆ Iio (-a) := fun _ hy => hy.2
    calc
      _ ≤ ∫ y in Ico (-2 * a) (-a), D * (1 / (x - y) ^ 2) :=
        setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _)
          (hgap x ⟨lt_of_le_of_lt hlow hx.1, hx.2⟩) (hm.mono_set hsub)
      _ ≤ ∫ y in Iio (-a), D * (1 / (x - y) ^ 2) :=
        setIntegral_mono_set hm (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall hsub)
      _ = _ := by rw [integral_const_mul, htail.2]; simp only [sub_neg_eq_add, one_div]
  rw [integral_split_Ioc hlow hcut hi]
  have hn := setIntegral_mono_of_nonneg
    (f := fun x => ∫ y in Ico (-2 * a) (-a), physicalAirySpectralKernel 0 x y ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hnear
    (integrableOn_const (by simp [Real.volume_Ioc]) :
      IntegrableOn (fun _ : ℝ => (B + D) * Real.sqrt a) (Ioc (-a) (-a + t)))
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, add_sub_cancel_left] at hn
  have hInv : IntervalIntegrable (fun x : ℝ => (x + a)⁻¹) volume (-a + t) (-a / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcut]
    exact (continuous_id.add continuous_const).continuousOn.inv₀ (fun x hx => by
      change x + a ≠ 0
      linarith [hx.1])
  have hf := setIntegral_mono_of_nonneg
    (f := fun x => ∫ y in Ico (-2 * a) (-a), physicalAirySpectralKernel 0 x y ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hfar (hInv.1.const_mul D)
  have hlogEq : (∫ x in Ioc (-a + t) (-a / 2), (x + a)⁻¹) =
      Real.log ((-a / 2 + a) / (-a + t + a)) := by
    rw [← intervalIntegral.integral_of_le hcut,
      intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith)]
  rw [integral_const_mul, hlogEq] at hf
  have hsa : Real.sqrt a ≤ a := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ a by linarith),
      show 1 ≤ Real.sqrt a by simpa using Real.sqrt_le_sqrt (show 1 ≤ a by linarith)]
  have hratio : (-a / 2 + a) / (-a + t + a) ≤ a * a := by
    rw [show -a + t + a = t by ring, div_eq_mul_inv, show t⁻¹ = Real.sqrt a by simp [t]]
    nlinarith only [mul_le_mul_of_nonneg_left hsa (show 0 ≤ -a / 2 + a by linarith),
      sq_nonneg a]
  have hlog := Real.log_le_log (show 0 < (-a / 2 + a) / (-a + t + a) by
    exact div_pos (by linarith) (by linarith)) hratio
  rw [Real.log_mul (by linarith : a ≠ 0) (by linarith : a ≠ 0)] at hlog
  nlinarith only [hn, hf, mul_le_mul_of_nonneg_left hlog hD,
    congrArg (fun r => (B + D) * r) hmass]

private theorem negative_outer_mass {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (-x))⁻¹) (Ioc (-a) (-1)) ∧
    (∫ x in Ioc (-a) (-1), (Real.sqrt (-x))⁻¹) ≤ 2 * Real.sqrt a := by
  have hl : -a ≤ (-1 : ℝ) := by linarith
  have hi : IntervalIntegrable (fun x : ℝ => (Real.sqrt (-x))⁻¹) volume (-a) (-1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl]
    exact (Real.continuous_sqrt.comp continuous_neg).continuousOn.inv₀
      (fun x hx => (Real.sqrt_pos.2 (by linarith [hx.2])).ne')
  refine ⟨hi.1, ?_⟩
  rw [← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_neg (fun x : ℝ => (Real.sqrt x)⁻¹)]
  simp only [neg_neg]
  have he : (∫ x in (1 : ℝ)..a, (Real.sqrt x)⁻¹) =
      ∫ x in (1 : ℝ)..a, x ^ (-(1 / 2) : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show 1 ≤ a by linarith)]
    intro x hx
    change (Real.sqrt x)⁻¹ = x ^ (-(1 / 2) : ℝ)
    rw [Real.rpow_neg (by linarith [hx.1]), Real.sqrt_eq_rpow]
  rw [he, integral_rpow (by norm_num)]
  norm_num [← Real.sqrt_eq_rpow]
  linarith

private theorem cross_large_bound {B D E : ℝ} (hD : 0 < D) (hE : 0 < E)
    (hcap : ∀ a x y : ℝ, 1 ≤ a → -a ≤ x → x ≤ -a / 2 → -2 * a ≤ y → y ≤ -a →
      physicalAirySpectralKernel 0 x y ^ 2 ≤ B * a)
    (hn : ∀ p q : ℝ, 1 ≤ p → p < q → physicalAirySpectralKernel 0 (-p) (-q) ^ 2 ≤
      D * ((Real.sqrt p)⁻¹ * Real.sqrt q) / (q - p) ^ 2)
    (hp : ∀ x q : ℝ, -1 ≤ x → 2 ≤ q → -q < x →
      physicalAirySpectralKernel 0 x (-q) ^ 2 ≤ E * Real.exp (-2 * x) * q ^ (-(3 / 2) : ℝ))
    {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun p : ℝ × ℝ => physicalAirySpectralKernel 0 p.1 p.2 ^ 2)
      (Ici (-a) ×ˢ (Ici (-a))ᶜ) (volume.prod volume) ∧
    (∫ p in Ici (-a) ×ˢ (Ici (-a))ᶜ, physicalAirySpectralKernel 0 p.1 p.2 ^ 2
      ∂(volume.prod volume)) ≤ 4 * D * Real.log a + (B + 18 * D + E * Real.exp 2) := by
  refine ⟨(physical_airy_off_diagonal_square a).2.1, ?_⟩
  let F := fun x y : ℝ => physicalAirySpectralKernel 0 x y ^ 2
  let G := fun x => ∫ y in Iio (-a), F x y
  let H := fun x => ∫ y in Ico (-2 * a) (-a), F x y
  let M := fun x : ℝ => (8 * D * (Real.sqrt a)⁻¹) * (Real.sqrt (-x))⁻¹
  have ha1 : 1 ≤ a := by linarith
  have he : -a / 2 ≤ (-1 : ℝ) := by linarith
  have hl : -a ≤ -a / 2 := by linarith
  have hiG : IntegrableOn G (Ici (-a)) := (cross_fubini a).1
  have hcorner := corner_integral_bound ha (show 0 ≤ 2 * D by positivity)
    (fun x hx y hy => hcap a x y ha1 hx.1.le hx.2 hy.1 hy.2.le)
    (fun x hx y hy => by
      have hxy : -x < -y := by linarith [hx.1, hy.2]
      simpa only [neg_neg, neg_sub_neg] using
        corner_square hD.le ha (show a / 2 ≤ -x by linarith [hx.2])
          (show -y ≤ 2 * a by linarith [hy.1])
          (hn (-x) (-y) (by linarith [hx.2]) hxy))
  have hiH : IntegrableOn H (Ioc (-a) (-a / 2)) := hcorner.1
  -- In the two far-negative pieces, q ≥ 2p and the same separable majorant applies.
  have ht := negative_power_tail (show 0 < a by linarith)
  have hfar (x c : ℝ) (hx : x ≤ -1) (hc : a ≤ c) (hsep : -2 * x ≤ c) :
      (∫ y in Iio (-c), F x y) ≤ M x := by
    let A := 4 * D * (Real.sqrt (-x))⁻¹
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hsub : Iio (-c) ⊆ Iio (-a) := Iio_subset_Iio (by linarith)
    have hm : IntegrableOn _ (Iio (-a)) := ht.1.const_mul A
    calc
      _ ≤ ∫ y in Iio (-c), A * (-y) ^ (-(3 / 2) : ℝ) := by
        refine setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) (fun y hy => ?_)
          (hm.mono_set hsub)
        have hxy : -x < -y := by linarith [hy.out]
        simpa only [F, A, neg_neg] using negative_far_square hD.le
          (show 1 ≤ -x by linarith) hxy (show 2 * -x ≤ -y by linarith [hy.out])
          (hn (-x) (-y) (by linarith) hxy)
      _ ≤ ∫ y in Iio (-a), A * (-y) ^ (-(3 / 2) : ℝ) :=
        setIntegral_mono_set hm (ae_restrict_iff' measurableSet_Iio |>.2
          (Filter.Eventually.of_forall fun y hy => mul_nonneg hA
            (Real.rpow_nonneg (show 0 ≤ -y by linarith [hy.out]) _)))
          (Filter.Eventually.of_forall hsub)
      _ = M x := by rw [integral_const_mul, ht.2]; dsimp [A, M]; ring
  have hm : IntegrableOn M (Ioc (-a) (-1)) := (negative_outer_mass ha).1.const_mul (8 * D *
    (Real.sqrt a)⁻¹)
  have hfirst : (∫ x in Ioc (-a) (-a / 2), G x) ≤
      (∫ x in Ioc (-a) (-a / 2), H x) + ∫ x in Ioc (-a) (-a / 2), M x := by
    rw [← integral_add hiH (hm.mono_set (Ioc_subset_Ioc_right he))]
    refine setIntegral_mono_on (hiG.mono_set fun _ hx => hx.1.le)
      (hiH.add (hm.mono_set (Ioc_subset_Ioc_right he))) measurableSet_Ioc (fun x hx => ?_)
    dsimp only [G, H]
    have hfx : IntegrableOn (F x) (Iio (-a)) := (cross_section a x).1.integrableOn
    rw [integral_split_Iio (show -2 * a ≤ -a by linarith) hfx]
    have hh := hfar x (2 * a) (hx.2.trans he) (by linarith) (by linarith [hx.1])
    rw [← neg_mul] at hh
    exact (add_le_add hh le_rfl).trans_eq (add_comm _ _)
  have hmiddle : (∫ x in Ioc (-a / 2) (-1), G x) ≤
      ∫ x in Ioc (-a / 2) (-1), M x :=
    setIntegral_mono_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (fun x hx => hfar x a hx.2 le_rfl (by linarith [hx.1]))
      (hm.mono_set (Ioc_subset_Ioc_left hl))
  have hneg : (∫ x in Ioc (-a) (-1), M x) ≤ 16 * D := by
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (negative_outer_mass ha).2
      (show 0 ≤ 8 * D * (Real.sqrt a)⁻¹ by positivity)
    rwa [show 8 * D * (Real.sqrt a)⁻¹ * (2 * Real.sqrt a) = 16 * D by
      field_simp [(Real.sqrt_pos.2 (show 0 < a by linarith)).ne']; ring] at h
  -- On the fixed-line region the outer exponential is integrable.
  have hpos : (∫ x in Ioi (-1), G x) ≤ E * Real.exp 2 := by
    have hpt (x : ℝ) (hx : x ∈ Ioi (-1)) : G x ≤ 2 * E * Real.exp (-2 * x) := by
      calc
        _ ≤ ∫ y in Iio (-a), (E * Real.exp (-2 * x)) * (-y) ^ (-(3 / 2) : ℝ) :=
          setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _)
            (fun y hy => by
              simpa only [F, neg_neg] using
                hp x (-y) hx.out.le (by linarith [hy.out]) (by linarith [hy.out, hx.out]))
            (ht.1.const_mul _)
        _ ≤ _ := by
          rw [integral_const_mul, ht.2]
          have hs : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt ha1
          have hh := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hs)
            (show 0 ≤ 2 * E * Real.exp (-2 * x) by positivity)
          linarith only [hh]
    have h := setIntegral_mono_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      hpt ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) (-1)).const_mul (2 * E))
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)] at h
    norm_num at h
    linarith only [h]
  rw [(cross_fubini a).2, integral_Ici_eq_integral_Ioi]
  change (∫ x in Ioi (-a), G x) ≤ _
  rw [integral_split_ray (show -a ≤ -1 by linarith) (hiG.mono_set Ioi_subset_Ici_self),
    integral_split_Ioc hl he (hiG.mono_set fun _ hx => hx.1.le)]
  rw [integral_split_Ioc hl he hm] at hneg
  linarith only [hcorner.2, hfirst, hmiddle, hneg, hpos]

/-- Dauvergne–Virág Lemma 5.1(ii) cites Soshnikov [32, Theorem 1] for the
logarithmic count-variance bound used in Lemma 5.2. This theorem gives its Lean
kernel derivation: the logarithmic cross-integral estimate follows from the
Airy estimates in Corollary 5.6, equations (44)–(45). -/
theorem physical_airy_off_diagonal_log_bound :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ a : ℝ, 1 ≤ a →
      IntegrableOn (fun p : ℝ × ℝ => physicalAirySpectralKernel 0 p.1 p.2 ^ 2)
        (Ici (-a) ×ˢ (Ici (-a))ᶜ) (volume.prod volume) ∧
      (∫ p in Ici (-a) ×ˢ (Ici (-a))ᶜ, physicalAirySpectralKernel 0 p.1 p.2 ^ 2
        ∂(volume.prod volume)) ≤ c₁ * Real.log a + c₂ := by
  obtain ⟨B, hB, hb⟩ := physical_airy_corner_square_window_bound
  obtain ⟨D, hD, hn⟩ := negative_wronskian_square
  obtain ⟨E, hE, hp⟩ := positive_wronskian_square
  let T := ∫ x in Ici (-2 : ℝ), physicalAirySpectralKernel 0 x x
  refine ⟨4 * D, |T| + (B + 18 * D + E * Real.exp 2), by positivity, by positivity, ?_⟩
  intro a ha
  refine ⟨(physical_airy_off_diagonal_square a).2.1, ?_⟩
  by_cases h : 2 ≤ a
  · have hh := (cross_large_bound hD hE hb hn hp h).2
    linarith only [hh, abs_nonneg T]
  · -- On the bounded range the full projection trace at 2 controls the cross integral.
    rw [(cross_fubini a).2]
    have ht := (physical_airy_integral_diagonal_eq 2).1
    have hnon (x : ℝ) : 0 ≤ physicalAirySpectralKernel 0 x x :=
      (integral_nonneg fun _ => sq_nonneg _).trans (cross_section a x).2
    have hsub : Ici (-a) ⊆ Ici (-2 : ℝ) := Ici_subset_Ici.mpr (by linarith)
    have hh := (setIntegral_mono_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (fun x _ => (cross_section a x).2) (ht.mono_set hsub)).trans
      (setIntegral_mono_set ht (Filter.Eventually.of_forall hnon)
        (Filter.Eventually.of_forall hsub))
    change _ ≤ T at hh
    have hlog := mul_nonneg (show 0 ≤ 4 * D by positivity) (Real.log_nonneg ha)
    linarith only [hh, le_abs_self T, hlog, hB, hD, mul_pos hE (Real.exp_pos 2)]
end
end PathLaws
