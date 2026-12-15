/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.LaguerrePacketTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Direct synthesis of modulated Laguerre packets, using the disk change of
parameter induced by modulation. This proves the expansion for the inputs in
Appendix B without a completeness assumption on an abstract Laguerre family. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Complex Filter Metric
open scoped Topology BigOperators
namespace U22V.Laguerre

/-- Classical Laguerre generating series on its full open unit disk. -/
theorem hasSum_ordinary_unit (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => ordinary n t * z^n) (gen t z) := by
  have hdiff : DifferentiableOn ℂ (gen t) (ball 0 1) := by
    intro v hv
    have hn : ‖v‖ < 1 := by simpa [mem_ball] using hv
    have hne : 1-v ≠ 0 := by
      intro h; rw [←sub_eq_zero.mp h, norm_one] at hn; linarith
    unfold gen
    fun_prop
  convert Complex.hasSum_taylorSeries_on_ball hdiff
    (show z ∈ ball (0:ℂ) 1 by simpa [mem_ball] using hz) using 1
  ext n
  simp [ordinary,div_eq_mul_inv]
  ring

/-- The disk parameter change representing multiplication by the pure phase
for every real t, at each nonsingular input parameter. -/
theorem modulate_gen (σ t : ℝ) {v : ℂ} (hA : base σ v ≠ 0) (hv : 1 - v ≠ 0) :
    (base σ v)⁻¹ * gen t (slope σ v / base σ v) =
    Complex.exp (-I*(σ:ℂ)*t)*gen t v := by
  have h1 : 1 - slope σ v / base σ v = (1-v)/base σ v := by
    rw [eq_div_iff hA,sub_mul,one_mul,div_mul_cancel₀ _ hA]
    dsimp [base,slope]; ring
  have h2 : (slope σ v/base σ v)/((1-v)/base σ v) = I*σ+v/(1-v) := by
    rw [div_div_div_cancel_right₀ hA]
    rw [div_eq_iff hv]
    dsimp [slope]
    field_simp
    ring
  have he : (-(t:ℂ))*(I*σ+v/(1-v)) = -I*σ*t + (-(t:ℂ))*(v/(1-v)) := by ring
  rw [gen,gen,h1,h2,he,Complex.exp_add]
  field_simp

private theorem base_zero_ne (σ : ℝ) : base σ 0 ≠ 0 := by
  intro h
  have H := congrArg Complex.re h
  simp [base,Complex.mul_re] at H

private theorem disk_ratio (σ : ℝ) :
    ∃ u : ℝ, 0<u ∧ u<1 ∧ ∀ᶠ v : ℂ in 𝓝 0, ‖slope σ v/base σ v‖<u := by
  have hA := base_zero_ne σ
  have hs : ‖slope σ 0/base σ 0‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hA)]
    have hsq : ‖base σ 0‖^2 = 1+σ^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]; simp [base,Complex.mul_re,Complex.mul_im,sq]
    have hsn : ‖slope σ 0‖ = |σ| := by simp [slope]
    rw [hsn]
    nlinarith [sq_abs σ, norm_nonneg (base σ 0),abs_nonneg σ]
  obtain ⟨u,h0,hu⟩ := exists_between hs
  have hcont : ContinuousAt (fun v : ℂ => slope σ v / base σ v) 0 := by
    unfold slope base at *; fun_prop
  exact ⟨u,(norm_nonneg _).trans_lt h0,hu,hcont.norm (Iio_mem_nhds h0)⟩

theorem coeff_symmetric (σ : ℝ) (l j : ℕ) : coeff σ l j = coeff σ j l := by
  rw [coeff_eq_weighted_integral,coeff_eq_weighted_integral]
  congr 1; ext t; ring

/-- Pointwise expansion of each actual modulated basis function, for arbitrary
fixed momentum. Its proof differentiates the convergent disk representation
by a Cauchy integral with a summable majorant on the contour. -/
theorem hasSum_modulated_ordinary (σ t : ℝ) (j : ℕ) :
    HasSum (fun l : ℕ => coeff σ l j * ordinary l t)
      (Complex.exp (-I*(σ:ℂ)*t)*ordinary j t) := by
  let K := 1+|σ|
  have hK : 1+|σ| ≤ K := le_rfl
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hd : 0 < radiusStep K := by unfold radiusStep; positivity
  obtain ⟨u,hu,hu1,hu_near⟩ := disk_ratio σ
  obtain ⟨r₀,hr₀,hnear⟩ := Metric.mem_nhds_iff.mp hu_near
  let r := min (r₀/2) (1/8)
  have hr : 0<r := lt_min (by linarith) (by norm_num)
  have hrsmall : r≤1/8 := min_le_right _ _
  have hrnear : r<r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hR : r≤1+radiusStep K := by linarith
  let Z := circleMap 0 r
  let W := cauchyWeight r j
  let μ : Measure ℝ := volume.restrict (Icc 0 (2*Real.pi))
  let F (l : ℕ) (θ : ℝ) := W θ * (ordinary l t * column σ l (Z θ))
  let φ := Complex.exp (-I*(σ:ℂ)*t)
  let f (θ : ℝ) := W θ * (φ * gen t (Z θ))
  let M := ‖W 0‖*(4*K)
  let bnd (l : ℕ) (_ : ℝ) := M*(‖ordinary l t‖*u^l)
  have hn (θ : ℝ) : ‖Z θ‖ = r := norm_arg _ _ hr.le
  have hratio (θ : ℝ) : ‖slope σ (Z θ)/base σ (Z θ)‖ < u := hnear <| by
    rw [mem_ball,dist_zero_right,hn]; exact hrnear
  have hb (θ : ℝ) : base σ (Z θ) ≠ 0 ∧ ‖(base σ (Z θ))⁻¹‖ ≤ 4*K := by
    have H := bidisk_estimate hK ((hn θ).le.trans hR) (v:=0) (by simp [hd.le])
    simp only [den_eq,mul_zero,sub_zero] at H
    exact ⟨norm_pos_iff.mp ((by positivity : 0<1/(4*K)).trans_le H.1),H.2⟩
  have hs : Summable (fun l : ℕ => ‖ordinary l t‖*u^l) := by
    have h := (hasSum_ordinary_unit t (z:=(u:ℂ)) (by simpa [abs_of_pos hu] using hu1)).summable.norm
    simpa [norm_mul,norm_pow,abs_of_pos hu] using h
  have hLim : HasSum (fun l => ∫ θ, F l θ ∂μ) (∫ θ, f θ ∂μ) := by
    apply hasSum_integral_of_dominated_convergence bnd
    · intro l
      apply Measurable.aestronglyMeasurable
      dsimp [F,W,Z,cauchyWeight,column,base,slope]
      fun_prop
    · intro l
      apply ae_of_all
      intro θ
      have hpow := pow_le_pow_left₀ (norm_nonneg _) (hratio θ).le l
      dsimp [F,bnd,M,column]
      simp only [norm_mul,norm_pow,show ‖W θ‖ = ‖W 0‖ from weight_norm _ _ _]
      calc
        _ ≤ ‖W 0‖ * (‖ordinary l t‖*(4*K * u^l)) := by
          gcongr
          exact (hb θ).2
        _ = _ := by ring
    · exact ae_of_all _ (fun _ => hs.mul_left M)
    · exact integrable_const (μ:=μ) (∑' l : ℕ, M*(‖ordinary l t‖*u^l))
    · apply ae_of_all
      intro θ
      have hz : 1-Z θ≠0 := by
        intro H; have hn' := hn θ; rw [←sub_eq_zero.mp H,norm_one] at hn'; linarith
      have him := ((hasSum_ordinary_unit t ((hratio θ).trans hu1)).mul_left (base σ (Z
          θ))⁻¹).mul_left (W θ)
      rw [modulate_gen σ t (hb θ).1 hz] at him
      convert him using 1
      ext l; dsimp [F,column]; ring
  have hterm (l : ℕ) : (∫ θ, F l θ ∂μ) = coeff σ l j * ordinary l t := by
    rw [coeff_symmetric σ l j, coeff, ← extract_eq hr j
      ((column_diff l hK).mono (closedBall_subset_closedBall hR))]
    unfold extract
    rw [← integral_mul_const]
    congr 1; ext θ; dsimp [F,W,Z]; ring
  have hsum : (∫ θ, f θ ∂μ) = φ * ordinary j t := by
    rw [← ordinary_extract j t hr hrsmall]
    unfold extract
    rw [← integral_const_mul]
    congr 1; ext θ; dsimp [f,W,Z]; ring
  simpa only [hterm,hsum] using hLim

/-- Every finite input superposition has its exact pointwise expansion in
the same basis after modulation. -/
theorem hasSum_modulated_packet {n : ℕ} (σ t : ℝ) (c : Fin (n + 1) → ℂ) :
    HasSum (fun l : ℕ => packetCoeff σ c l * ordinary l t)
      (Complex.exp (-I*(σ:ℂ)*t) * packet c t) := by
  have H := hasSum_sum (s := Finset.univ)
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) =>
      (hasSum_modulated_ordinary σ t j.val).mul_left (c j))
  convert H using 1
  · ext l; dsimp [packetCoeff]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
  · rw [packet,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

end U22V.Laguerre
