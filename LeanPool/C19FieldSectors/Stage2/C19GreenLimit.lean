/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.C19GreenSlices
public import LeanPool.C19FieldSectors.Stage2.C19PoissonIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # C19Green Limit -/

@[expose] public section

namespace LeanEinstein

noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology MeasureTheory Set

/-- Transverse Fourier coordinates divided by the refinement index. -/
def scaledSliceFrequency (p : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  ((p.1/(n : ℝ)),(p.2/(n : ℝ)))

private theorem c19_scaled_frequency_zero (p : ℝ × ℝ) :
    Tendsto (scaledSliceFrequency p) atTop (𝓝 0) := by
  have h (x : ℝ) : Tendsto (fun n : ℕ => x/(n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := x)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact (h p.1).prodMk_nhds (h p.2)

theorem c19_scaled_slice_gap_limit (p : ℝ × ℝ) :
    Tendsto (fun n : ℕ =>
      let q := scaledSliceFrequency p n
      (n : ℝ)^2*(c19SliceDiagonal q.1 q.2-c19SliceAdjacent q.1 q.2))
      atTop (𝓝 (p.1^2+p.2^2)) := by
  let R := |p.1|+|p.2|
  let η (n : ℕ) := R/(n : ℝ)
  let L := p.1^2+p.2^2
  let f (n : ℕ) :=
    let q := scaledSliceFrequency p n
    (n : ℝ)^2*(c19SliceDiagonal q.1 q.2-c19SliceAdjacent q.1 q.2)
  have hEta : Tendsto η atTop (𝓝 0) := by
    simpa [η,div_eq_mul_inv] using (tendsto_const_nhds (x := R)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hSmall : ∀ᶠ n in atTop, η n < 1/2 := (tendsto_order.1 hEta).2 _ (by norm_num)
  have hBound : ∀ᶠ n : ℕ in atTop,
      ‖f n-L‖ ≤ (10/3 : ℝ)*R^4*((n : ℝ)⁻¹)^2 := by
    filter_upwards [hSmall,eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    have hN : 0 < (n : ℝ) := by exact_mod_cast hn₀
    let q := scaledSliceFrequency p n
    let k : V2.LatticeMomentum := ![q.1,q.2,0]
    have hη : 0 ≤ η n := by unfold η R; positivity
    have hk (a : Fin 3) : |k a| ≤ η n := by
      fin_cases a
      · change |p.1/(n : ℝ)| ≤ η n
        rw [abs_div,abs_of_pos hN]
        exact div_le_div_of_nonneg_right (by unfold R; linarith [abs_nonneg p.2]) hN.le
      · change |p.2/(n : ℝ)| ≤ η n
        rw [abs_div,abs_of_pos hN]
        exact div_le_div_of_nonneg_right (by unfold R; linarith [abs_nonneg p.1]) hN.le
      · simpa [k] using hη
    have hErr := c19_radial_symbol_expansion k (η n) hη hk (by linarith)
    have hQ : (∑ a, (k a)^2) = q.1^2+q.2^2 := by
      rw [Fin.sum_univ_three]
      change q.1^2+q.2^2+(0:ℝ)^2 = _
      ring
    rw [c19_radial_symbol_slice,hQ] at hErr
    change |c19SliceDiagonal q.1 q.2-c19SliceAdjacent q.1 q.2 * Real.cos 0 -
      (q.1^2+q.2^2)| ≤ _ at hErr
    rw [Real.cos_zero,mul_one] at hErr
    have he : (n : ℝ)^2*(q.1^2+q.2^2) = L := by
      dsimp [q,scaledSliceFrequency,L]
      field_simp [hN.ne']
    have hMul := mul_le_mul_of_nonneg_left hErr (sq_nonneg (n : ℝ))
    rw [← abs_of_nonneg (sq_nonneg (n : ℝ)),← abs_mul] at hMul
    rw [mul_sub,he] at hMul
    rw [Real.norm_eq_abs]
    refine hMul.trans_eq ?_
    rw [abs_of_nonneg (sq_nonneg (n : ℝ))]
    dsimp [η]
    field_simp [hN.ne']
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hZero : Tendsto (fun n => f n-L) atTop (𝓝 0) := by
    refine squeeze_zero_norm' hBound ?_
    simpa using ((hInv.pow 2).const_mul ((10/3 : ℝ)*R^4))
  simpa [f,L] using hZero.add_const L

/-- Pointwise scaling of the exact adjacent-slice inverse. -/
theorem c19_scaled_slice_pointwise (p : ℝ × ℝ) (hp : p ≠ 0) :
    Tendsto (fun n : ℕ => c19FrequencySlice (scaledSliceFrequency p n) (n : ℤ)/(n : ℝ))
      atTop (𝓝 (Real.exp (-transverseRadius p)/(2*transverseRadius p))) := by
  let ρ := transverseRadius p
  let a (n : ℕ) := c19SliceDiagonal (scaledSliceFrequency p n).1 (scaledSliceFrequency p n).2
  let b (n : ℕ) := c19SliceAdjacent (scaledSliceFrequency p n).1 (scaledSliceFrequency p n).2
  let d (n : ℕ) := latticeSliceDiscriminant (a n) (b n)
  let r (n : ℕ) := latticeSliceRoot (a n) (b n)
  have hRadius : 0 < ρ := by
    apply Real.sqrt_pos.2
    by_contra! h
    apply hp
    have hp₀ : p.1 = 0 := by nlinarith [sq_nonneg p.2]
    have hp₁ : p.2 = 0 := by nlinarith [sq_nonneg p.1]
    exact Prod.ext hp₀ hp₁
  have hA : Tendsto a atTop (𝓝 2) := by
    have hC : Continuous (fun p : ℝ × ℝ => c19SliceDiagonal p.1 p.2) := by
      unfold c19SliceDiagonal
      fun_prop
    have he : c19SliceDiagonal 0 0 = 2 := by norm_num [c19SliceDiagonal]
    simpa only [Function.comp_def,Prod.fst_zero,Prod.snd_zero,he] using
      (hC.continuousAt (x := 0)).tendsto.comp (c19_scaled_frequency_zero p)
  have hB : Tendsto b atTop (𝓝 2) := by
    have hC : Continuous (fun p : ℝ × ℝ => c19SliceAdjacent p.1 p.2) := by
      unfold c19SliceAdjacent
      fun_prop
    have he : c19SliceAdjacent 0 0 = 2 := by norm_num [c19SliceAdjacent]
    simpa only [Function.comp_def,Prod.fst_zero,Prod.snd_zero,he] using
      (hC.continuousAt (x := 0)).tendsto.comp (c19_scaled_frequency_zero p)
  have hD : Tendsto d atTop (𝓝 0) := by
    simpa [d,latticeSliceDiscriminant] using ((hA.pow 2).sub (hB.pow 2)).sqrt
  have hFirst : Tendsto (fun n : ℕ => (n : ℝ)^2*(a n-b n)) atTop (𝓝 (p.1^2+p.2^2)) :=
    c19_scaled_slice_gap_limit p
  have hDisc : Tendsto (fun n : ℕ => (n : ℝ)*d n) atTop (𝓝 (2*ρ)) := by
    have h := (hFirst.mul (hA.add hB)).sqrt
    have he : √((p.1^2+p.2^2)*(2+2)) = 2*ρ := by
      rw [mul_comm,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2+2)]
      norm_num [ρ,transverseRadius]
    rw [he] at h
    apply h.congr
    intro n
    rw [mul_assoc, show (a n-b n)*(a n+b n) = (a n)^2-(b n)^2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0:ℝ) ≤ n)]
    rfl
  have hLinear : Tendsto (fun n : ℕ => (n : ℝ)*(a n-b n)) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h := hFirst.mul hInv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hh : (n : ℝ) ≠ 0 := by positivity
    change (n : ℝ)^2*(a n-b n)*(n : ℝ)⁻¹ = (n : ℝ)*(a n-b n)
    field_simp [hh]
  have hRoot : Tendsto (fun n : ℕ => (n : ℝ)*(r n-1)) atTop (𝓝 (-ρ)) := by
    have h := (hLinear.neg.sub hDisc).div (hA.add hD) (by norm_num : (2:ℝ)+0 ≠ 0)
    have he : -(0:ℝ)-2*ρ = 2*(-ρ) := by ring
    simp only [he,add_zero,mul_comm (2:ℝ) (-ρ),mul_div_cancel_right₀ _ (by norm_num :
      (2:ℝ) ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_order.1 (hA.add hD)).1 1 (by norm_num)] with n hn
    have hh : a n+d n ≠ 0 := by exact (zero_lt_one.trans hn).ne'
    change (-((n : ℝ)*(a n-b n))-(n : ℝ)*d n)/(a n+d n) =
      (n : ℝ)*(b n/(a n+d n)-1)
    field_simp [hh]
    ring
  have hPow := Real.tendsto_one_add_pow_exp_of_tendsto hRoot
  have hPow' : Tendsto (fun n : ℕ => r n ^ n) atTop (𝓝 (Real.exp (-ρ))) := by
    exact hPow.congr fun n => by rw [show 1+(r n-1) = r n by ring]
  refine (hPow'.div hDisc (by positivity)).congr ?_
  intro n
  simp only [c19FrequencySlice,c19ShiftedFrequencySlice,add_zero]
  change r n^n/((n : ℝ)*d n) = (r n^(Int.natAbs (n : ℤ))/d n)/(n : ℝ)
  simp [div_div,mul_comm]

/-- The rescaled frequency profile is extended by zero outside its
    rescaled Brillouin square. -/
def c19RescaledSlice (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  {p | scaledSliceFrequency p n ∈ c19FrequencySquare}.indicator
    (fun p => c19FrequencySlice (scaledSliceFrequency p n) (n : ℤ)/(n : ℝ)) p

private theorem c19_rescaled_measurable (n : ℕ) : Measurable (c19RescaledSlice n) := by
  have hc : Continuous (fun p => scaledSliceFrequency p n) := by
    unfold scaledSliceFrequency
    fun_prop
  unfold c19RescaledSlice
  apply Measurable.indicator _ (hc.measurable (measurableSet_Icc.prod measurableSet_Icc))
  unfold c19FrequencySlice c19ShiftedFrequencySlice latticeSliceGreen latticeSliceRoot
    latticeSliceDiscriminant
    c19SliceDiagonal c19SliceAdjacent scaledSliceFrequency
  fun_prop

private theorem c19_rescaled_slice_limit (p : ℝ × ℝ) (hp : p ≠ 0) :
    Tendsto (fun n => c19RescaledSlice n p) atTop (𝓝 (poissonSlice p)) := by
  have h₀ := c19_scaled_frequency_zero p
  have hx0 : Tendsto (fun n => (scaledSliceFrequency p n).1) atTop (𝓝 (0:ℝ)) :=
    (continuous_fst.continuousAt (x := (0:ℝ × ℝ))).tendsto.comp h₀
  have hy0 : Tendsto (fun n => (scaledSliceFrequency p n).2) atTop (𝓝 (0:ℝ)) :=
    (continuous_snd.continuousAt (x := (0:ℝ × ℝ))).tendsto.comp h₀
  have hx := (tendsto_order.1 hx0.norm).2 Real.pi (by simpa only [norm_zero] using Real.pi_pos)
  have hy := (tendsto_order.1 hy0.norm).2 Real.pi (by simpa only [norm_zero] using Real.pi_pos)
  refine (c19_scaled_slice_pointwise p hp).congr' ?_
  filter_upwards [hx,hy] with n hx hy
  have hmem : scaledSliceFrequency p n ∈ c19FrequencySquare :=
    ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using hx.le),
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hy.le)⟩
  change c19FrequencySlice (scaledSliceFrequency p n) (n : ℤ)/(n : ℝ) = c19RescaledSlice n p
  unfold c19RescaledSlice
  rw [indicator_of_mem (show p ∈ {v | scaledSliceFrequency v n ∈ c19FrequencySquare} from hmem)]

private def c19SliceMajorant (p : ℝ × ℝ) : ℝ :=
  2*Real.pi*(Real.exp (-(1/(24*Real.pi))*transverseRadius p)/transverseRadius p)

private theorem c19_slice_majorant_integrable : Integrable c19SliceMajorant :=
  (integrable_radial_exp_div_radius _ (by positivity [Real.pi_pos])).const_mul _

private theorem c19_rescaled_bound (n : ℕ) (hn : 0 < n) (p : ℝ × ℝ) (hp : p ≠ 0) :
    |c19RescaledSlice n p| ≤ c19SliceMajorant p := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let q := scaledSliceFrequency p n
  unfold c19RescaledSlice
  by_cases hq : q ∈ c19FrequencySquare
  · have hpQ : p ∈ {v | scaledSliceFrequency v n ∈ c19FrequencySquare} := hq
    rw [indicator_of_mem hpQ]
    have hx : |q.1| ≤ Real.pi := abs_le.mpr hq.1
    have hy : |q.2| ≤ Real.pi := abs_le.mpr hq.2
    have hq₀ : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
      by_contra! h
      exact hp (Prod.ext ((div_eq_zero_iff.mp h.1).resolve_right hN.ne')
        ((div_eq_zero_iff.mp h.2).resolve_right hN.ne'))
    let a := c19SliceDiagonal q.1 q.2
    let b := c19SliceAdjacent q.1 q.2
    let d := latticeSliceDiscriminant a b
    let r := latticeSliceRoot a b
    have hd : 0 < d := lattice_slice_discriminant_pos (c19_slice_gap _ _ hx hy hq₀)
    have hQ : max |q.1| |q.2| = ‖p‖/(n : ℝ) := by
      dsimp [q,scaledSliceFrequency]
      simp only [abs_div,abs_of_pos hN,max_div_div_right hN.le,Prod.norm_def,Real.norm_eq_abs]
    have hD : ‖p‖/Real.pi ≤ (n : ℝ)*d := by
      have h := c19_slice_discriminant_lower _ _ hx hy
      rw [hQ,div_right_comm] at h
      exact (div_le_iff₀ hN).mp h |>.trans_eq (mul_comm _ _)
    have hR : |r|^n ≤ Real.exp (-(‖p‖/(12*Real.pi))) := by
      have hh := c19_slice_root_majorant _ _ hx hy hq₀
      rw [hQ] at hh
      refine (pow_le_pow_left₀ (abs_nonneg _) hh _).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [hN.ne',Real.pi_pos.ne']
    have hNorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hρ : 0 < transverseRadius p := by
      apply Real.sqrt_pos.2
      by_contra! hh
      have hp₀ : p.1 = 0 := by nlinarith [sq_nonneg p.2]
      have hp₁ : p.2 = 0 := by nlinarith [sq_nonneg p.1]
      exact hp (Prod.ext hp₀ hp₁)
    have hρ_le : transverseRadius p ≤ 2*‖p‖ := by
      have h₀ : |p.1| ≤ ‖p‖ := le_max_left _ _
      have h₁ : |p.2| ≤ ‖p‖ := le_max_right _ _
      have h₀₂ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
      have h₁₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
      rw [sq_abs] at h₀₂ h₁₂
      have he : (transverseRadius p)^2 = p.1^2+p.2^2 :=
        Real.sq_sqrt (by positivity)
      apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
      nlinarith only [h₀₂,h₁₂,he,sq_nonneg ‖p‖]
    have hExp : Real.exp (-(‖p‖/(12*Real.pi))) ≤
        Real.exp (-(1/(24*Real.pi))*transverseRadius p) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hρ_le
        (show 0 ≤ 1/(24*Real.pi) by positivity [Real.pi_pos])
      have he : (2*‖p‖)*(1/(24*Real.pi)) = ‖p‖/(12*Real.pi) := by ring
      rw [he] at h
      linarith only [h]
    simp only [c19FrequencySlice,c19ShiftedFrequencySlice,add_zero]
    change |r^(Int.natAbs (n : ℤ))/d/(n : ℝ)| ≤ _
    rw [Int.natAbs_natCast,div_div,abs_div,abs_pow,abs_of_pos (mul_pos hd hN)]
    rw [mul_comm d]
    calc
      _ ≤ Real.exp (-(‖p‖/(12*Real.pi))) / (‖p‖/Real.pi) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hNorm Real.pi_pos) hD
        |>.trans' (div_le_div_of_nonneg_right hR (by positivity))
      _ ≤ Real.exp (-(1/(24*Real.pi))*transverseRadius p) / (‖p‖/Real.pi) :=
        div_le_div_of_nonneg_right hExp (by positivity [Real.pi_pos])
      _ ≤ _ := by
        unfold c19SliceMajorant
        rw [div_div_eq_mul_div]
        let E := Real.exp (-(1/(24*Real.pi))*transverseRadius p)
        change E*Real.pi/‖p‖ ≤ 2*Real.pi*(E/transverseRadius p)
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hNorm hρ).2
        have hE : 0 ≤ E*Real.pi := mul_nonneg (Real.exp_nonneg _) Real.pi_pos.le
        nlinarith only [mul_le_mul_of_nonneg_right hρ_le hE]
  · have hpQ : p ∉ {v | scaledSliceFrequency v n ∈ c19FrequencySquare} := hq
    rw [indicator_of_notMem hpQ,abs_zero]
    unfold c19SliceMajorant transverseRadius
    positivity [Real.pi_pos]

theorem c19_rescaled_slice_l1 :
    Tendsto (fun n => ∫ p, |c19RescaledSlice n p-poissonSlice p|) atTop (𝓝 0) := by
  have hm : Measurable poissonSlice := by unfold poissonSlice transverseRadius; fun_prop
  have hAe : ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ 0 := Measure.ae_ne volume 0
  have hPois (p : ℝ × ℝ) (hp : p ≠ 0) : |poissonSlice p| ≤ c19SliceMajorant p :=
    le_of_tendsto (c19_rescaled_slice_limit p hp).abs
      ((eventually_gt_atTop (0:ℕ)).mono fun n hn => c19_rescaled_bound n hn p hp)
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun p => |c19RescaledSlice n p-poissonSlice p|) := by
    exact (continuous_abs.measurable.comp ((c19_rescaled_measurable n).sub hm)).aestronglyMeasurable
  have hBound : ∀ᶠ n in atTop, ∀ᵐ p : ℝ × ℝ ∂volume,
      ‖|c19RescaledSlice n p-poissonSlice p|‖ ≤ 2*c19SliceMajorant p := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    filter_upwards [hAe] with p hp
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (by linarith [c19_rescaled_bound n hn p hp,hPois p hp])
  have hLim : ∀ᵐ p : ℝ × ℝ ∂volume,
      Tendsto (fun n => |c19RescaledSlice n p-poissonSlice p|) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hAe] with p hp
    simpa using ((c19_rescaled_slice_limit p hp).sub_const (poissonSlice p)).abs
  have h := tendsto_integral_filter_of_dominated_convergence (fun p => 2*c19SliceMajorant p)
    (Eventually.of_forall hMeas) hBound (c19_slice_majorant_integrable.const_mul 2) hLim
  simpa using h

private def sliceEnvelope (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.cos (a*p.1)*Real.cos (b*p.2)

private theorem slice_envelope_abs (a b : ℝ) (p : ℝ × ℝ) :
    |sliceEnvelope a b p| ≤ 1 := by
  unfold sliceEnvelope
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (Real.abs_cos_le_one _)

private theorem c19_rescaled_slice_integrable (n : ℕ) (hn : 0 < n) :
    Integrable (c19RescaledSlice n) := by
  apply c19_slice_majorant_integrable.mono' (c19_rescaled_measurable n).aestronglyMeasurable
  filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with p hp
  exact c19_rescaled_bound n hn p hp

private theorem c19_rescaled_slice_integral (i : CubicSite)
    (n : ℕ) (hn : 0 < n) (hi : (i 2).natAbs = n) :
    (n : ℝ)*c19SliceKernel i = ((2*Real.pi)^2)⁻¹ *
      ∫ p, sliceEnvelope ((i 0 : ℝ)/(n : ℝ)) ((i 1 : ℝ)/(n : ℝ)) p*c19RescaledSlice n p := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let f := c19FrequencySquare.indicator (fun p => c19SliceWave p i)
  have hDim : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod]; simp
  have hC := Measure.integral_comp_smul volume f ((n : ℝ)⁻¹)
  rw [hDim,inv_pow,inv_inv,abs_of_nonneg (sq_nonneg (n : ℝ)),smul_eq_mul] at hC
  have hSet : MeasurableSet c19FrequencySquare := measurableSet_Icc.prod measurableSet_Icc
  have hZ (p : ℝ × ℝ) :
      sliceEnvelope ((i 0 : ℝ)/(n : ℝ)) ((i 1 : ℝ)/(n : ℝ)) p*c19RescaledSlice n p =
        (n : ℝ)⁻¹*f ((n : ℝ)⁻¹ • p) := by
    have hp : (n : ℝ)⁻¹ • p = scaledSliceFrequency p n := by
      apply Prod.ext <;> simp [scaledSliceFrequency,div_eq_mul_inv,smul_eq_mul,mul_comm]
    rw [hp]
    by_cases hb : scaledSliceFrequency p n ∈ c19FrequencySquare
    · unfold f c19RescaledSlice
      have hpQ : p ∈ {v | scaledSliceFrequency v n ∈ c19FrequencySquare} := hb
      rw [indicator_of_mem hb,indicator_of_mem hpQ]
      simp only [c19SliceWave,c19ShiftedSliceWave,c19FrequencySlice,c19ShiftedFrequencySlice,
        latticeSliceGreen,hi,Int.natAbs_natCast]
      unfold sliceEnvelope scaledSliceFrequency
      have hCos (x y : ℝ) : Real.cos (x / (n : ℝ) * y) = Real.cos (x * (y / (n : ℝ))) := by
        congr 1
        ring
      rw [hCos,hCos]
      ring
    · unfold f c19RescaledSlice
      have hpQ : p ∉ {v | scaledSliceFrequency v n ∈ c19FrequencySquare} := hb
      rw [indicator_of_notMem hb,indicator_of_notMem hpQ,mul_zero,mul_zero]
  simp_rw [hZ,integral_const_mul,hC]
  unfold f c19SliceKernel c19ShiftedSliceKernel
  rw [integral_indicator hSet]
  field_simp [hN.ne',Real.pi_pos.ne']

/-- The same L¹ error controls every tangential frequency in a slice. -/
theorem c19_slice_kernel_uniform_error (i : CubicSite)
    (n : ℕ) (hn : 0 < n) (hi : (i 2).natAbs = n) :
    |(n : ℝ)*c19SliceKernel i -
      1/(4*Real.pi*Real.sqrt (1+((i 0 : ℝ)/(n : ℝ))^2+((i 1 : ℝ)/(n : ℝ))^2))| ≤
      ((2*Real.pi)^2)⁻¹ * ∫ p, |c19RescaledSlice n p-poissonSlice p| := by
  let a := (i 0 : ℝ)/(n : ℝ)
  let b := (i 1 : ℝ)/(n : ℝ)
  let c : ℝ := ((2*Real.pi)^2)⁻¹
  have hPoisson :
      1/(4*Real.pi*Real.sqrt (1+a^2+b^2)) =
        c*(∫ p, sliceEnvelope a b p*poissonSlice p) := by
    unfold sliceEnvelope
    rw [c19_poisson_cosine_transform]
    unfold c
    have hPos : 0 < √(1+a^2+b^2) := Real.sqrt_pos.2 (by positivity)
    field_simp [Real.pi_pos.ne',hPos.ne']
    norm_num
  rw [c19_rescaled_slice_integral i n hn hi]
  change |c*(∫ p, sliceEnvelope a b p*c19RescaledSlice n p) - _| ≤ _
  rw [hPoisson,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hPois : Integrable poissonSlice := by
    have h := (integrable_radial_exp_div_radius 1 (by norm_num)).const_mul (1/2:ℝ)
    refine h.congr (Eventually.of_forall fun p => ?_)
    dsimp only [poissonSlice]
    simp only [neg_one_mul]
    ring
  have hWeight (f : ℝ × ℝ → ℝ) (hf : Integrable f) :
      Integrable (fun p => sliceEnvelope a b p*f p) := by
    have hc : Continuous (sliceEnvelope a b) := by unfold sliceEnvelope; fun_prop
    apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖sliceEnvelope a b p*f p‖ ≤ ‖f p‖
      rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (slice_envelope_abs a b p)
  have hNative := c19_rescaled_slice_integrable n hn
  have hInt := (hNative.sub hPois).norm
  rw [← integral_sub (hWeight _ hNative) (hWeight _ hPois)]
  have he (p : ℝ × ℝ) :
      sliceEnvelope a b p*c19RescaledSlice n p-sliceEnvelope a b p*poissonSlice p =
        sliceEnvelope a b p*(c19RescaledSlice n p-poissonSlice p) := by ring
  simp_rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hInt ?_)
  · exact (hWeight _ (hNative.sub hPois)).norm
  · intro p
    change ‖sliceEnvelope a b p*(c19RescaledSlice n p-poissonSlice p)‖ ≤
      ‖c19RescaledSlice n p-poissonSlice p‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (slice_envelope_abs a b p)

end
end LeanEinstein
