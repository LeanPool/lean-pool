/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Je
public import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
public import LeanPool.SolaUnique.Paper.Ratio.Setup.PolarTest
public import LeanPool.SolaUnique.Paper.Ratio.Setup.BandEnergy
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Library.Common.Flux
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Ratio Id: Band Test -/

public section

open Filter MeasureTheory Set
open scoped NNReal

namespace PLaplace.Paper

private theorem gradient_bound {n : ℕ} {η : (Fin n → ℝ) → ℝ}
    {L : ℝ≥0} (hη : LipschitzWith L η) (x : Fin n → ℝ) :
    ‖WithLp.ofLp (smoothGradient η x)‖ ≤ L := by
  refine (pi_norm_le_iff_of_nonneg L.coe_nonneg).2 fun i => ?_
  change ‖fderiv ℝ η x (Pi.single i 1)‖ ≤ L
  calc
    _ ≤ ‖fderiv ℝ η x‖ * ‖Pi.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by simpa [Pi.norm_single] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hη

private theorem gradient_off_support {n : ℕ} {η : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : x ∉ tsupport η) : WithLp.ofLp (smoothGradient η x) = 0 := by
  have hz : fderiv ℝ η x = 0 := by
    by_contra hn
    exact hx (support_fderiv_subset ℝ hn)
  ext i
  change fderiv ℝ η x (Pi.single i 1) = 0
  simp [hz]

private theorem gradient_measurable {n : ℕ} (η : (Fin n → ℝ) → ℝ) :
    Measurable fun x => WithLp.ofLp (smoothGradient η x) := by
  apply Measurable.of_eval
  intro i
  exact measurable_fderiv_apply_const ℝ η (Pi.single i 1)

private theorem cutoff_bound (N : ℝ) (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    |evenCutoffN N hN s| ≤ 1 := by
  have h := (ramp_spec N N hN).1 (-s) (by linarith)
  unfold evenCutoffN evenCutoff
  rw [h, sub_zero, abs_of_nonneg]
  · have hr : 0 ≤ ramp N N hN s := le_min zero_le_one (div_nonneg (le_max_right _ _) hN.le)
    linarith
  · exact sub_nonneg.mpr (min_le_left _ _)

private theorem cutoff_zero (N : ℝ) (hN : 0 < N) {s : ℝ} (hs : 2 * N ≤ s) :
    evenCutoffN N hN s = 0 :=
  (evenCutoff_spec N N hN hN).2.2.1 s (by linarith [le_abs_self s])

private theorem interval_test_coeff (a : unitInterval) {q : ℝ → ℝ}
    (hq : Continuous q) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ 1) :
    let ℓ : ℝ → ℝ := fun t => ∫ s in (a : ℝ)..t, q s
    (∀ t, HasDerivAt ℓ (q t) t) ∧ LipschitzOnWith 1 ℓ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |ℓ t| ≤ 1 := by
  intro ℓ
  have hd : ∀ t, HasDerivAt ℓ (q t) t := fun _ =>
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hlip : LipschitzOnWith 1 ℓ (Icc 0 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun t _ => (hd t).differentiableAt) ?_ (convex_Icc 0 1)
    intro t ht
    have hnorm : ‖deriv ℓ t‖ ≤ 1 := by
      rw [(hd t).deriv, Real.norm_eq_abs]
      exact hbound t ht
    exact_mod_cast hnorm
  refine ⟨hd, hlip, fun t ht => ?_⟩
  have h := hlip.norm_sub_le ht a.property
  have ha : ℓ ↑a = 0 := intervalIntegral.integral_same
  rw [ha, sub_zero, NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (abs_le.mpr ⟨by linarith [ht.1, a.property.2], by linarith [ht.2, a.property.1]⟩)

private theorem split_test {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} (hB : NullMeasurableSet B μ) (k : ℝ) {a d e : X → ℝ}
    (ha : Integrable a μ) (hd : IntegrableOn d B μ) (he : Integrable e μ)
    (hzero : ∫ x, a x - k * B.indicator d x + e x ∂μ = 0) :
    (∫ x, a x ∂μ) - k * (∫ x in B, d x ∂μ) + (∫ x, e x ∂μ) = 0 := by
  have hd' := ((integrable_indicator_iff₀ hB).2 hd).const_mul k
  have had : Integrable (fun x => a x - k * B.indicator d x) μ := ha.sub hd'
  rw [integral_add had he, integral_sub ha hd', integral_const_mul, integral_indicator₀ hB] at hzero
  exact hzero

private theorem integral_of_band_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W : Set X} (hW : NullMeasurableSet W μ) {G f : X → ℝ} {M : ℝ}
    (hG : IntegrableOn G W μ) (h1 : IntegrableOn (fun _ : X => (1 : ℝ)) W μ)
    (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ x ∂μ, |f x| ≤ W.indicator (fun y => M * (1 + G y)) x) :
    Integrable f μ := by
  have hdom : IntegrableOn (fun y => M * (1 + G y)) W μ := (h1.add hG).const_mul M
  exact (hdom.integrable_indicator₀ hW).mono' hf
    (by simpa only [Real.norm_eq_abs] using hbound)

private theorem dot_measurable {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {F D : (Fin n → ℝ) → (Fin n → ℝ)} (hF : AEStronglyMeasurable F μ)
    (hD : AEStronglyMeasurable D μ) : AEStronglyMeasurable (fun x => dot (F x) (D x)) μ :=
  continuous_dot.comp_aestronglyMeasurable (hF.prodMk hD)

private theorem abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Dominate the three differentiated terms by the band energy plus the volume of the
compact support. The middle term is supported on `B` by its indicator. -/
private theorem integrable_test_pieces {n : ℕ} {μ : Measure (Fin n → ℝ)} {B W : Set (Fin n → ℝ)}
    {p Λ M : ℝ} (hp : 2 < p) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    {G η χ ℓ q : (Fin n → ℝ) → ℝ} {Dη DS Dt F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hW : NullMeasurableSet W μ) (hB : NullMeasurableSet B μ)
    (hG : IntegrableOn (fun x => G x ^ p) W μ)
    (h1 : IntegrableOn (fun _ : Fin n → ℝ => (1 : ℝ)) W μ)
    (hηm : AEStronglyMeasurable η μ) (hχm : AEStronglyMeasurable χ μ)
    (hℓm : AEStronglyMeasurable ℓ μ) (hqm : AEStronglyMeasurable q μ)
    (hDηm : AEStronglyMeasurable Dη μ) (hDSm : AEStronglyMeasurable DS μ)
    (hDtm : AEStronglyMeasurable Dt μ) (hFm : AEStronglyMeasurable F μ)
    (hbound : ∀ᵐ x ∂μ, 0 ≤ G x ∧ |η x| ≤ M ∧ |χ x| ≤ 1 ∧ |ℓ x| ≤ 1 ∧ |q x| ≤ 1 ∧
      len (Dη x) ≤ M ∧ len (DS x) ≤ G x ∧ len (Dt x) ≤ G x ∧
      len (F x) ≤ Λ * G x ^ (p - 1))
    (hzero : ∀ᵐ x ∂μ, x ∉ W →
      (χ x = 0 ∨ (η x = 0 ∧ Dη x = 0)) ∧ (x ∉ B ∨ η x = 0)) :
    Integrable (fun x => χ x * ℓ x * dot (F x) (Dη x)) μ ∧
      IntegrableOn (fun x => η x * ℓ x * dot (F x) (DS x)) B μ ∧
      Integrable (fun x => η x * χ x * q x * dot (F x) (Dt x)) μ := by
  have hp0 : 0 ≤ p - 1 := by linarith
  have hpow : ∀ u : ℝ, 0 ≤ u → u ^ (p - 1) ≤ 1 + u ^ p := by
    intro u hu
    by_cases h : u ≤ 1
    · exact (Real.rpow_le_one hu h hp0).trans (le_add_of_nonneg_right (Real.rpow_nonneg hu _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hmul : ∀ u : ℝ, 0 ≤ u → u ^ (p - 1) * u = u ^ p := by
    intro u hu
    rw [← Real.rpow_add_one' hu (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
  have hdom (f : (Fin n → ℝ) → ℝ) (hf : AEStronglyMeasurable f μ)
      (h : ∀ᵐ x ∂μ, (x ∈ W → |f x| ≤ M * Λ * (1 + G x ^ p)) ∧ (x ∉ W → f x = 0)) :
      Integrable f μ := by
    refine integral_of_band_bound (M := M * Λ) hW hG h1 hf ?_
    filter_upwards [h] with x hx
    by_cases hxW : x ∈ W
    · simpa only [indicator_of_mem hxW] using hx.1 hxW
    · simp [indicator_of_notMem hxW, hx.2 hxW]
  refine ⟨hdom _ ((hχm.mul hℓm).mul (dot_measurable hFm hDηm)) ?_,
    (integrable_indicator_iff₀ hB).1 (hdom _
      (((hηm.mul hℓm).mul (dot_measurable hFm hDSm)).indicator₀ hB) ?_),
    hdom _ (((hηm.mul hχm).mul hqm).mul (dot_measurable hFm hDtm)) ?_⟩
  · filter_upwards [hbound, hzero] with x hx hz
    obtain ⟨hGx, _, hχ, hℓ, _, hDη, _, _, hF⟩ := hx
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · have hdot := (abs_dot_le (F x) (Dη x)).trans
        (mul_le_mul hF hDη (len_nonneg _) (mul_nonneg hΛ (Real.rpow_nonneg hGx _)))
      have ht := abs_mul_bound (abs_mul_bound hχ hℓ) hdot
      calc
        _ ≤ M * Λ * G x ^ (p - 1) := by convert ht using 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _ hGx) (mul_nonneg hM hΛ)
    · rcases (hz h).1 with hc | ⟨_, hd⟩
      · simp [hc]
      · simp [hd, dot_zero]
  · filter_upwards [hbound, hzero] with x hx hz
    obtain ⟨hGx, hη, _, hℓ, _, _, hDS, _, hF⟩ := hx
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB]
        have hdot := (abs_dot_le (F x) (DS x)).trans
          (mul_le_mul hF hDS (len_nonneg _) (mul_nonneg hΛ (Real.rpow_nonneg hGx _)))
        have ht := abs_mul_bound (abs_mul_bound hη hℓ) hdot
        calc
          _ ≤ M * Λ * G x ^ p := by rw [← hmul _ hGx]; convert ht using 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg hM hΛ)
      · rw [indicator_of_notMem hxB, abs_zero]
        positivity
    · rcases (hz h).2 with hb | he
      · simp [indicator_of_notMem hb]
      · simp [he]
  · filter_upwards [hbound, hzero] with x hx hz
    obtain ⟨hGx, hη, hχ, _, hq, _, _, hDt, hF⟩ := hx
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · have hdot := (abs_dot_le (F x) (Dt x)).trans
        (mul_le_mul hF hDt (len_nonneg _) (mul_nonneg hΛ (Real.rpow_nonneg hGx _)))
      have ht := abs_mul_bound (abs_mul_bound (abs_mul_bound hη hχ) hq) hdot
      calc
        _ ≤ M * Λ * G x ^ p := by rw [← hmul _ hGx]; convert ht using 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg hM hΛ)
    · rcases (hz h).1 with hc | ⟨he, _⟩
      · simp [hc]
      · simp [he]

private theorem dot_left_smul_add {n : ℕ} (a b z : Fin n → ℝ) (s t : ℝ) :
    dot (s • a + t • b) z = s * dot a z + t * dot b z := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ←
      Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem ratio_gradient_length_bound {n : ℕ} {t S : ℝ} (ht : t ∈ Icc 0 1)
    (hS : 1 ≤ S) (a b : Fin n → ℝ) :
    len (S⁻¹ • ((1 - t) • a - t • b)) ≤ len a + len b := by
  have hZ : len ((1 - t) • a - t • b) ≤ len a + len b := by
    rw [sub_eq_add_neg, ← smul_neg]
    calc
      _ ≤ len ((1 - t) • a) + len (t • (-b)) := len_add_le _ _
      _ ≤ _ := by
        rw [len_smul_of_nonneg (sub_nonneg.mpr ht.2), len_smul_of_nonneg ht.1, len_neg]
        exact add_le_add (by simpa using
          mul_le_mul_of_nonneg_right (sub_le_self 1 ht.1) (len_nonneg a))
          (by simpa using mul_le_mul_of_nonneg_right ht.2 (len_nonneg b))
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  rw [len_smul_of_nonneg (inv_nonneg.mpr hSpos.le)]
  calc
    _ ≤ S⁻¹ * (len a + len b) := mul_le_mul_of_nonneg_left hZ (inv_nonneg.mpr hSpos.le)
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hS)
        (add_nonneg (len_nonneg a) (len_nonneg b))

private theorem combine_ratio_band_tests {n : ℕ} {Q' : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) (cStar : ℝ)
    (N : ℝ) (hN : 1 ≤ N) (t₀ : unitInterval) (η : (Fin n → ℝ) → ℝ) :
    let χ : ℝ → ℝ := evenCutoffN N (zero_lt_one.trans_le hN)
    let S := ratioS v₁ v₂ cStar
    let t := ratioT v₁ v₂ cStar
    let τ := fun x => Set.projIcc 0 1 zero_le_one (t x)
    let B := ratioBand Q' v₁ v₂ cStar N hN
    let Dη := fun x => WithLp.ofLp (smoothGradient η x)
    let DS := fun x => ratioXi H₁ x + ratioZeta H₂ x
    let Dt := fun x => (S x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x
    let Test := fun (F : (Fin n → ℝ) → (Fin n → ℝ)) (ℓ q : (Fin n → ℝ) → ℝ) =>
      let a := fun x => χ (S x) * ℓ x * dot (F x) (Dη x)
      let d := fun x => η x * ℓ x * dot (F x) (DS x)
      let e := fun x => η x * χ (S x) * q x * dot (F x) (Dt x)
      IntegrableOn a (Q' : Set (Fin n → ℝ)) ∧ IntegrableOn d B ∧
        IntegrableOn e (Q' : Set (Fin n → ℝ)) ∧
        (∫ x in (Q' : Set (Fin n → ℝ)), a x) - (1 / N) * (∫ x in B, d x) +
          (∫ x in (Q' : Set (Fin n → ℝ)), e x) = 0
    Test (fun x => b x (ratioXi H₁ x)) (fun x => ratioG p hp t₀ (τ x))
        (fun x => (1 - t x) ^ (p - 1)) →
    Test (fun x => b x (ratioZeta H₂ x)) (fun x => ratioH p hp t₀ (τ x))
        (fun x => -(t x ^ (p - 1))) →
    (IntegrableOn
        (fun x => η x * χ (S x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
        (Q' : Set (Fin n → ℝ)) ∧
      IntegrableOn
        (fun x => χ (S x) * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (Dη x))
        (Q' : Set (Fin n → ℝ)) ∧
      IntegrableOn
        (fun x => η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (DS x)) B ∧
      (∫ x in (Q' : Set (Fin n → ℝ)),
          η x * χ (S x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) +
        (∫ x in (Q' : Set (Fin n → ℝ)),
          χ (S x) * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (Dη x)) =
        (1 / N) * ∫ x in B, η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (DS x)) := by
  classical
  intro χ S t τ B Dη DS Dt Test hg hh
  let μ : Measure (Fin n → ℝ) := volume.restrict (Q' : Set (Fin n → ℝ))
  let Z := ratioZ v₁ v₂ cStar H₁ H₂
  let F₁ := fun x => b x (ratioXi H₁ x)
  let F₂ := fun x => b x (ratioZeta H₂ x)
  let qg : ℝ → ℝ := fun s => (1 - s) ^ (p - 1)
  let qh : ℝ → ℝ := fun s => s ^ (p - 1)
  let a₁ := fun x => χ (S x) * ratioG p hp t₀ (τ x) * dot (F₁ x) (Dη x)
  let a₂ := fun x => χ (S x) * ratioH p hp t₀ (τ x) * dot (F₂ x) (Dη x)
  let d₁ := fun x => η x * ratioG p hp t₀ (τ x) * dot (F₁ x) (DS x)
  let d₂ := fun x => η x * ratioH p hp t₀ (τ x) * dot (F₂ x) (DS x)
  let e₁ := fun x => η x * χ (S x) * qg (t x) * dot (F₁ x) (Dt x)
  let e₂ := fun x => η x * χ (S x) * (-qh (t x)) * dot (F₂ x) (Dt x)
  have ha : (fun x => χ (S x) * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (Dη x))
      = (fun x => a₁ x + a₂ x) := by
    funext x
    dsimp only [ratioFluxJ, a₁, a₂, F₁, F₂, τ, t]
    rw [dot_left_smul_add]
    ring
  have hd : (fun x => η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (DS x))
      = (fun x => d₁ x + d₂ x) := by
    funext x
    dsimp only [ratioFluxJ, d₁, d₂, F₁, F₂, τ, t]
    rw [dot_left_smul_add]
    ring
  have he : (fun x => η x * χ (S x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
      = (fun x => e₁ x + e₂ x) := by
    funext x
    dsimp only [ratioEnergy, e₁, e₂, qg, qh, F₁, F₂, Dt, S, t, Z]
    rw [sub_eq_add_neg, ← neg_smul, dot_left_smul_add, dot_smul, dot_smul]
    ring
  change Integrable (fun x => η x * χ (S x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) μ ∧
    Integrable (fun x => χ (S x) * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (Dη x)) μ ∧
    IntegrableOn (fun x => η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (DS x)) B ∧
    (∫ x, η x * χ (S x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x ∂μ) +
      (∫ x, χ (S x) * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (Dη x) ∂μ) =
      (1 / N) * ∫ x in B, η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (DS x)
  rw [ha, hd, he]
  obtain ⟨ha₁, hd₁, he₁, h₁⟩ :
      Integrable a₁ μ ∧ IntegrableOn d₁ B volume ∧ Integrable e₁ μ ∧
        (∫ x, a₁ x ∂μ) - (1 / N) * (∫ x in B, d₁ x) + (∫ x, e₁ x ∂μ) = 0 := hg
  obtain ⟨ha₂, hd₂, he₂, h₂⟩ :
      Integrable a₂ μ ∧ IntegrableOn d₂ B volume ∧ Integrable e₂ μ ∧
        (∫ x, a₂ x ∂μ) - (1 / N) * (∫ x in B, d₂ x) + (∫ x, e₂ x ∂μ) = 0 := hh
  refine ⟨he₁.add he₂, ha₁.add ha₂, hd₁.add hd₂, ?_⟩
  rw [integral_add he₁ he₂, integral_add ha₁ ha₂, integral_add hd₁ hd₂, mul_add]
  linarith only [h₁, h₂]

private theorem continuous_evenCutoffN (N : ℝ) (hN : 0 < N) : Continuous (evenCutoffN N hN) := by
  unfold evenCutoffN evenCutoff ramp
  fun_prop

/-- Split a vanishing polar test into its three integrals, and replace the profile `l` by a
function `l'` which agrees with it almost everywhere. -/
private theorem split_projected_test {n : ℕ} {μ μB : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)}
    (hB : NullMeasurableSet B μ) (hBr : μ.restrict B = μB) (N : ℝ)
    {c η l l' q : (Fin n → ℝ) → ℝ} {F Dη DS Dt : (Fin n → ℝ) → (Fin n → ℝ)} (hproj : l' =ᵐ[μ] l)
    (ha : Integrable (fun x => c x * l x * dot (F x) (Dη x)) μ)
    (hd : IntegrableOn (fun x => η x * l x * dot (F x) (DS x)) B μ)
    (he : Integrable (fun x => η x * c x * q x * dot (F x) (Dt x)) μ)
    (hz : (∫ x, dot (F x) ((c x * l x) • Dη x -
      ((1 / N) * B.indicator (fun _ => (1 : ℝ)) x * η x * l x) • DS x +
        (η x * c x) • (q x • Dt x)) ∂μ) = 0) :
    Integrable (fun x => c x * l' x * dot (F x) (Dη x)) μ ∧
      Integrable (fun x => η x * l' x * dot (F x) (DS x)) μB ∧
      Integrable (fun x => η x * c x * q x * dot (F x) (Dt x)) μ ∧
      (∫ x, c x * l' x * dot (F x) (Dη x) ∂μ) -
        (1 / N) * (∫ x, η x * l' x * dot (F x) (DS x) ∂μB) +
        (∫ x, η x * c x * q x * dot (F x) (Dt x) ∂μ) = 0 := by
  let a := fun x => c x * l x * dot (F x) (Dη x)
  let d := fun x => η x * l x * dot (F x) (DS x)
  let e := fun x => η x * c x * q x * dot (F x) (Dt x)
  have hzero' : (∫ x, a x - (1 / N) * B.indicator d x + e x ∂μ) = 0 := by
    rw [← hz]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only [a, d, e]
    simp only [dot_add_right, ← dot_sub_right, dot_smul]
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx, mul_one]
      ring
    · simp only [indicator_of_notMem hx, mul_zero, zero_mul]
      ring
  have hsum := split_test hB (1 / N) ha hd he hzero'
  have haeq : (fun x => c x * l' x * dot (F x) (Dη x)) =ᵐ[μ] a :=
    hproj.mono fun x hx => by
      dsimp only [a]
      rw [hx]
  have hdeq : (fun x => η x * l' x * dot (F x) (DS x)) =ᵐ[μ.restrict B] d :=
    (hproj.filter_mono (ae_mono Measure.restrict_le_self)).mono fun x hx => by
      dsimp only [d]
      rw [hx]
  rw [← hBr, integral_congr_ae haeq, integral_congr_ae hdeq]
  exact ⟨ha.congr haeq.symm, hd.congr hdeq.symm, he, hsum⟩

/-- `lem:ratio-id#band-test`: the differentiated tests against
the two fluxes have integrable terms. Adding their identities gives `(eq:ratio-id)`. -/
theorem lem_ratio_id.band_test (p : ℝ) (hp : 2 < p) (ν : ℝ) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ {n : ℕ} (hpn : p < n) (Q : TopologicalSpace.Opens (Fin n → ℝ)) (Λ : ℝ)
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
      (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
      (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
      (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ),
      IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar →
      SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      ∀ m : Radon.LocalSigned Q, IsLocalFluxLimitMeasure Q mSeq m →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) →
      ∀ (N : ℝ) (hN : 1 ≤ N) (t₀ : unitInterval) (η : (Fin n → ℝ) → ℝ),
        (∃ K : NNReal, LipschitzWith K η) → HasCompactSupport η →
        tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
          let χ : ℝ → ℝ := evenCutoffN N (zero_lt_one.trans_le hN)
          let S := ratioS v₁ v₂ cStar
          let t := ratioT v₁ v₂ cStar
          let τ := fun x => Set.projIcc 0 1 zero_le_one (t x)
          let B := ratioBand Q' v₁ v₂ cStar N hN
          let Dη := fun x => WithLp.ofLp (smoothGradient η x)
          let DS := fun x => ratioXi H₁ x + ratioZeta H₂ x
          let Dt := fun x => (S x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x
          let Test := fun (F : (Fin n → ℝ) → (Fin n → ℝ)) (ℓ q : (Fin n → ℝ) → ℝ) =>
            let a := fun x => χ (S x) * ℓ x * dot (F x) (Dη x)
            let d := fun x => η x * ℓ x * dot (F x) (DS x)
            let e := fun x => η x * χ (S x) * q x * dot (F x) (Dt x)
            IntegrableOn a (Q' : Set (Fin n → ℝ)) ∧ IntegrableOn d B ∧
              IntegrableOn e (Q' : Set (Fin n → ℝ)) ∧
              (∫ x in (Q' : Set (Fin n → ℝ)), a x) - (1 / N) * (∫ x in B, d x) +
                (∫ x in (Q' : Set (Fin n → ℝ)), e x) = 0
          Test (fun x => b x (ratioXi H₁ x)) (fun x => ratioG p hp t₀ (τ x))
              (fun x => (1 - t x) ^ (p - 1)) ∧
          Test (fun x => b x (ratioZeta H₂ x)) (fun x => ratioH p hp t₀ (τ x))
              (fun x => -(t x ^ (p - 1))) ∧
          (IntegrableOn
              (fun x => η x * χ (S x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
              (Q' : Set (Fin n → ℝ)) ∧
            IntegrableOn
              (fun x => χ (S x) * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (Dη x))
              (Q' : Set (Fin n → ℝ)) ∧
            IntegrableOn
              (fun x => η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (DS x)) B ∧
            (∫ x in (Q' : Set (Fin n → ℝ)),
                η x * χ (S x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) +
              (∫ x in (Q' : Set (Fin n → ℝ)),
                χ (S x) * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (Dη x)) =
              (1 / N) * ∫ x in B, η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (DS x)) := by
  classical
  intro n hpn Q Λ b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset hb m hm hmPolar
    N hN t₀ η ⟨L, hη⟩ hcompact hsupp χ S t τ B Dη DS Dt Test
  let μ : Measure (Fin n → ℝ) := volume.restrict (Q' : Set (Fin n → ℝ))
  let W := tsupport η ∩ {x | S x < 2 * N}
  let G := ratioGradSum H₁ H₂
  let Z := ratioZ v₁ v₂ cStar H₁ H₂
  let F₁ := fun x => b x (ratioXi H₁ x)
  let F₂ := fun x => b x (ratioZeta H₂ x)
  have hNpos := zero_lt_one.trans_le hN
  have hSub : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) := Measure.restrict_mono hSub le_rfl
  have hstar : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  obtain ⟨hu, hv⟩ := hset.gradients 1 le_rfl hstar
  have hUm := (hu.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hVm := (hv.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hξ := (hu.2.1 Q' hset.compact_closure hset.closure_subset).aestronglyMeasurable
  have hζ := (hv.2.1 Q' hset.compact_closure hset.closure_subset).aestronglyMeasurable
  have hSm : AEMeasurable S μ := hUm.add hVm
  have htm : AEMeasurable t μ := hUm.div hSm
  have hZ : AEStronglyMeasurable Z μ :=
    (aestronglyMeasurable_const.sub htm.aestronglyMeasurable |>.smul hξ).sub
      (htm.aestronglyMeasurable.smul hζ)
  have hDt : AEStronglyMeasurable Dt μ := hSm.inv.aestronglyMeasurable.smul hZ
  have hDS : AEStronglyMeasurable DS μ := hξ.add hζ
  have hGm : AEMeasurable G μ :=
    (continuous_len.measurable.comp_aemeasurable hξ.aemeasurable).add
      (continuous_len.measurable.comp_aemeasurable hζ.aemeasurable)
  have hχm := (continuous_evenCutoffN N hNpos).measurable.comp_aemeasurable hSm
    |>.aestronglyMeasurable
  have hηm : AEStronglyMeasurable η μ := hη.continuous.aestronglyMeasurable
  have hDηm : AEStronglyMeasurable Dη μ := (gradient_measurable η).aestronglyMeasurable
  -- The Sobolev representatives give null measurability on the restricted measure.
  have hW : NullMeasurableSet W μ :=
    hcompact.isClosed.measurableSet.nullMeasurableSet.inter
      (hSm.nullMeasurableSet_preimage measurableSet_Iio)
  have hB : NullMeasurableSet B μ := Q'.isOpen.measurableSet.nullMeasurableSet.inter
    (hSm.nullMeasurableSet_preimage measurableSet_Ioo)
  have hWsub : W ⊆ (Q' : Set (Fin n → ℝ)) := fun _ hx => hsupp hx.1
  have hBsub : B ⊆ (Q' : Set (Fin n → ℝ)) := fun _ hx => hx.1
  have hWr : μ.restrict W = volume.restrict W :=
    (Measure.restrict_restrict₀ hW).trans (congrArg _ (inter_eq_left.mpr hWsub))
  have hBr : μ.restrict B = volume.restrict B :=
    (Measure.restrict_restrict₀ hB).trans (congrArg _ (inter_eq_left.mpr hBsub))
  obtain ⟨C, hC⟩ := lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
    cStar hset _ hcompact hsupp
  have hGW : IntegrableOn (fun x => G x ^ p) W μ := by
    change Integrable _ (μ.restrict W)
    refine ⟨(hGm.pow aemeasurable_const).aestronglyMeasurable.mono_ac
        Measure.restrict_le_self.absolutelyContinuous, ?_⟩
    have hnonneg : 0 ≤ᵐ[μ.restrict W] (fun x => G x ^ p) := ae_of_all _ fun x =>
      Real.rpow_nonneg (add_nonneg (len_nonneg _) (len_nonneg _)) _
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hWr]
    exact (hC N hN).trans_lt ENNReal.ofReal_lt_top
  have h1W : IntegrableOn (fun _ : Fin n → ℝ => (1 : ℝ)) W μ :=
    integrableOn_const (ne_of_lt ((Measure.restrict_le_self (μ := volume) W).trans_lt
      (lt_of_le_of_lt (measure_mono inter_subset_left) hcompact.measure_lt_top)))
  obtain ⟨Mη, hMη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hcompact.norm
  let M := max Mη (n * (L : ℝ))
  have hM : 0 ≤ M := (by positivity : 0 ≤ (n : ℝ) * (L : ℝ)).trans (le_max_right _ _)
  have hηbound (x : Fin n → ℝ) : |η x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hMη (mem_range_self x)).trans (le_max_left _ _)
  have hDηbound (x : Fin n → ℝ) : len (Dη x) ≤ M :=
    (len_le _).trans ((mul_le_mul_of_nonneg_left (gradient_bound hη x) (Nat.cast_nonneg _)).trans
      (le_max_right _ _))
  have hzero : ∀ᵐ x ∂μ, x ∉ W →
      (χ (S x) = 0 ∨ (η x = 0 ∧ Dη x = 0)) ∧ (x ∉ B ∨ η x = 0) := by
    refine ae_of_all _ fun x h => ?_
    by_cases hx : x ∈ tsupport η
    · have hS : 2 * N ≤ S x := le_of_not_gt fun hlt => h ⟨hx, hlt⟩
      exact ⟨Or.inl (cutoff_zero N hNpos hS), Or.inl (fun hb => (not_lt_of_ge hS) hb.2.2)⟩
    · have hz : η x = 0 := Function.notMem_support.mp (fun h => hx (subset_tsupport η h))
      exact ⟨Or.inr ⟨hz, gradient_off_support hx⟩, Or.inr hz⟩
  have hΛ : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
  have hbg := Filter.Eventually.filter_mono (ae_mono hμ) hb.2.2.2.2
  have hfm {ξ : (Fin n → ℝ) → (Fin n → ℝ)} (hξ : AEStronglyMeasurable ξ μ) :
      AEStronglyMeasurable (fun x => b x (ξ x)) μ :=
    aestronglyMeasurable_comp_of_caratheodory (fun z => (hb.1.1 z).mono_measure hμ)
      (ae_mono hμ hb.1.2) hξ
  have hF (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (hξG : ∀ x, len (ξ x) ≤ G x) :
      ∀ᵐ x ∂μ, len (b x (ξ x)) ≤ Λ * G x ^ (p - 1) := hbg.mono fun x hx =>
    (hx (ξ x) 0 0).1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (len_nonneg _) (hξG x) (by linarith)) hΛ)
  have hF₁ := hF (ratioXi H₁) fun x => le_add_of_nonneg_right (len_nonneg _)
  have hF₂ := hF (ratioZeta H₂) fun x => le_add_of_nonneg_left (len_nonneg _)
  have pieces (F : (Fin n → ℝ) → (Fin n → ℝ)) (ℓ q : ℝ → ℝ)
      (hFm : AEStronglyMeasurable F μ) (hF : ∀ᵐ x ∂μ, len (F x) ≤ Λ * G x ^ (p - 1))
      (hℓ : Continuous ℓ) (hq : Continuous q)
      (hℓb : ∀ a ∈ Icc (0 : ℝ) 1, |ℓ a| ≤ 1) (hqb : ∀ a ∈ Icc (0 : ℝ) 1, |q a| ≤ 1) :
      Integrable (fun x => χ (S x) * ℓ (t x) * dot (F x) (Dη x)) μ ∧
        IntegrableOn (fun x => η x * ℓ (t x) * dot (F x) (DS x)) B μ ∧
        Integrable (fun x => η x * χ (S x) * q (t x) * dot (F x) (Dt x)) μ := by
    refine integrable_test_pieces hp hΛ hM hW hB hGW h1W hηm hχm
      (hℓ.measurable.comp_aemeasurable htm).aestronglyMeasurable
      (hq.measurable.comp_aemeasurable htm).aestronglyMeasurable hDηm hDS hDt hFm ?_ hzero
    filter_upwards [hset.ae_bounds, hF] with x hx hFx
    obtain ⟨_, _, hS, hta, htb⟩ := hx
    have ht : t x ∈ Icc 0 1 := ⟨hta.le, htb.le⟩
    have hGx : 0 ≤ G x := add_nonneg (len_nonneg _) (len_nonneg _)
    refine ⟨hGx, hηbound x, cutoff_bound N hNpos (by linarith), hℓb _ ht, hqb _ ht,
      hDηbound x, len_add_le _ _, ?_, hFx⟩
    exact ratio_gradient_length_bound ht (by linarith : 1 ≤ S x) (ratioXi H₁ x) (ratioZeta H₂ x)
  -- Apply the polar test with Θ = 1, then split its integral into the three integrable terms.
  have test (ℓ q : ℝ → ℝ) (hq : Continuous q) (hd : ∀ t, HasDerivAt ℓ (q t) t)
      (hℓL : LipschitzOnWith 1 ℓ (Icc 0 1)) (hℓb : ∀ a ∈ Icc (0 : ℝ) 1, |ℓ a| ≤ 1)
      (hqb : ∀ a ∈ Icc (0 : ℝ) 1, |q a| ≤ 1) :
      Test F₁ (fun x => ℓ ↑(τ x)) (fun x => q (t x)) ∧
        Test F₂ (fun x => ℓ ↑(τ x)) (fun x => q (t x)) := by
    have hℓ : Continuous ℓ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have hproj : (fun x => ℓ ↑(τ x)) =ᵐ[μ] fun x => ℓ (t x) := by
      filter_upwards [hset.ae_bounds] with x hx
      rw [show τ x = ⟨t x, ⟨hx.2.2.2.1.le, hx.2.2.2.2.le⟩⟩ from
        Set.projIcc_of_mem zero_le_one _]
    let Dψ := fun x => (χ (S x) * ℓ (t x)) • Dη x -
      ((1 / N) * B.indicator (fun _ => (1 : ℝ)) x * η x * ℓ (t x)) • DS x +
        (η x * χ (S x)) • (q (t x) • Dt x)
    have hpolar := lem_setup.polar_test Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
      cStar hset N hN η ⟨L, hη⟩ hcompact hsupp ℓ ⟨1, hℓL⟩ (fun _ => 1)
      ⟨0, LipschitzWith.const _⟩ m hm hmPolar
    have hderiv : deriv ℓ = q := funext fun a => (hd a).deriv
    have hpolar' : (∫ x, dot (F₁ x) (Dψ x) ∂μ) = 0 ∧
        (∫ x, dot (F₂ x) (Dψ x) ∂μ) = 0 := by
      constructor
      · simpa only [mul_one, deriv_const', mul_zero, zero_smul, add_zero, hderiv] using hpolar.1.2
      · simpa only [mul_one, deriv_const', mul_zero, zero_smul, add_zero, hderiv] using hpolar.2.2
    have of_zero (F : (Fin n → ℝ) → (Fin n → ℝ)) (hFm : AEStronglyMeasurable F μ)
        (hF : ∀ᵐ x ∂μ, len (F x) ≤ Λ * G x ^ (p - 1))
        (hz : (∫ x, dot (F x) (Dψ x) ∂μ) = 0) :
        Test F (fun x => ℓ ↑(τ x)) (fun x => q (t x)) := by
      obtain ⟨ha, hd', he⟩ := pieces F ℓ q hFm hF hℓ hq hℓb hqb
      exact split_projected_test hB hBr N hproj ha hd' he hz
    exact ⟨of_zero F₁ (hfm hξ) hF₁ hpolar'.1, of_zero F₂ (hfm hζ) hF₂ hpolar'.2⟩
  let qg : ℝ → ℝ := fun s => (1 - s) ^ (p - 1)
  let qh : ℝ → ℝ := fun s => s ^ (p - 1)
  let g : ℝ → ℝ := fun a => ∫ s in (t₀ : ℝ)..a, qg s
  let h : ℝ → ℝ := fun a => ∫ s in (t₀ : ℝ)..a, qh s
  have hc : Continuous qh := Real.continuous_rpow_const (by linarith)
  have hc' : Continuous qg := hc.comp (continuous_const.sub continuous_id)
  have hb₁ : ∀ a ∈ Icc (0 : ℝ) 1, |qg a| ≤ 1 := fun a ha => by
    have h0 := sub_nonneg.mpr ha.2
    rw [show qg a = (1 - a) ^ (p - 1) from rfl, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (sub_le_self 1 ha.1) (by linarith)
  have hb₂ : ∀ a ∈ Icc (0 : ℝ) 1, |qh a| ≤ 1 := fun a ha => by
    rw [show qh a = a ^ (p - 1) from rfl, abs_of_nonneg (Real.rpow_nonneg ha.1 _)]
    exact Real.rpow_le_one ha.1 ha.2 (by linarith)
  obtain ⟨hdg, hLg, hbg⟩ := interval_test_coeff t₀ hc' hb₁
  obtain ⟨hdh, hLh, hbh⟩ := interval_test_coeff t₀ hc hb₂
  have hg := (test g qg hc' hdg hLg hbg hb₁).1
  have hh := (test (-h) (-qh) hc.neg (fun a => (hdh a).neg) hLh.neg
    (by simpa only [Pi.neg_apply, abs_neg] using hbh)
    (by simpa only [Pi.neg_apply, abs_neg] using hb₂)).2
  exact ⟨hg, hh, combine_ratio_band_tests hp b v₁ v₂ H₁ H₂ cStar N hN t₀ η hg hh⟩

end PLaplace.Paper

end
