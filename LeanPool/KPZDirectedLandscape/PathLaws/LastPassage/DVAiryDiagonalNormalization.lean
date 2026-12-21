/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryNegativeArgumentBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryDiagonalGaussianNormalization
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Tactic

/-! # DV airy diagonal normalization -/

@[expose] public section

namespace PathLaws
open MeasureTheory Set Filter
open scoped Interval Topology

noncomputable section

/-- The Liouville energy derivative follows from
`hasDerivAt_airy_liouville_product` and
`hasDerivAt_airy_liouville_normalized_derivative`. Dauvergne–Virág §5,
Lemmas 5.1–5.2 give count-moment bounds; this identity is a separate analytic
derivation. -/
theorem hasDerivAt_physical_airy_liouville_energy (x : ℝ) (hx : 0 < x) :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    let h := fun t : ℝ => deriv g t / Real.sqrt t
    HasDerivAt (fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2)
      (-15 / (16 * x ^ 4) * g x ^ 2) x := by
  dsimp only
  let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
  let h := fun t : ℝ => deriv g t / Real.sqrt t
  change HasDerivAt (fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2)
    (-15 / (16 * x ^ 4) * g x ^ 2) x
  -- The first Liouville equation follows from the product derivative.
  have hg : HasDerivAt g (Real.sqrt x * h x) x := by
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have he : Real.sqrt x * h x = deriv g x := by
      dsimp [h]
      field_simp
    rw [he]
    exact (hasDerivAt_airy_liouville_product x hx).differentiableAt.hasDerivAt
  -- The accepted second equation supplies the derivative of the normalized derivative.
  have hh : HasDerivAt h (-Real.sqrt x * (1 + 5 / (16 * x ^ 3)) * g x) x :=
    hasDerivAt_airy_liouville_normalized_derivative x hx
  have hq : HasDerivAt (fun t : ℝ => 1 + 5 / (16 * t ^ 3))
      (-15 / (16 * x ^ 4)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add
      ((hasDerivAt_const x (5 / 16 : ℝ)).div
        (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx.ne')) using 1
    · funext t
      simp only [Pi.add_apply, Pi.div_apply]
      ring
    · field_simp
      ring
  -- The two Liouville terms cancel in the derivative of the energy.
  convert (hh.pow 2).add (hq.mul (hg.pow 2)) using 1
  · simp only [Pi.pow_apply]
    ring


/-- The physical Liouville energy has a finite limit. This analytic consequence
of `hasDerivAt_physical_airy_liouville_energy` supports the count-moment
estimates of Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_liouville_energy_tendsto :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    let h := fun t : ℝ => deriv g t / Real.sqrt t
    ∃ L : ℝ, Filter.Tendsto
      (fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2)
      Filter.atTop (nhds L) := by
  dsimp only
  let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
  let h := fun t : ℝ => deriv g t / Real.sqrt t
  let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
  change ∃ L : ℝ, Filter.Tendsto E Filter.atTop (nhds L)
  have hder (x : ℝ) (hx : 0 < x) :
      HasDerivAt E (-15 / (16 * x ^ 4) * g x ^ 2) x :=
    hasDerivAt_physical_airy_liouville_energy x hx
  -- The derivative is nonpositive, so the energy decreases on the positive half-line.
  have hanti : AntitoneOn E (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hxp : 0 < x := interior_subset hx
    rw [(hder x hxp).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (sq_nonneg _)
  -- Clamp at one to obtain a globally antitone function bounded below by zero.
  let F := fun t : ℝ => E (max 1 t)
  have hFanti : Antitone F := by
    intro x y hxy
    exact hanti (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (lt_of_lt_of_le zero_lt_one
      (le_max_left _ _)) (max_le_max le_rfl hxy)
  have hFbelow : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro z ⟨t, rfl⟩
    have hp : 0 < max (1 : ℝ) t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp [F, E]
    have hq : 0 ≤ 1 + 5 / (16 * max 1 t ^ 3) := by positivity
    exact add_nonneg (sq_nonneg _) (mul_nonneg hq (sq_nonneg _))
  refine ⟨⨅ t, F t, ?_⟩
  have ht := tendsto_atTop_ciInf hFanti hFbelow
  apply ht.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [F, max_eq_right hx]


/-- The Liouville energy derivative has a uniform inverse-fourth-power bound.
This follows from `airy_normalized_energy_bounded` and
`hasDerivAt_physical_airy_liouville_energy`; it is an analytic input for the
count-moment estimates of Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_liouville_energy_derivative_bound :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(-15 / (16 * x ^ 4) * g x ^ 2)| ≤ C / x ^ 4 := by
  dsimp only
  let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
  let h := fun t : ℝ => deriv g t / Real.sqrt t
  let B := h 1 ^ 2 + (1 + 5 / (16 * (1 : ℝ) ^ 3)) * g 1 ^ 2
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (Real.sqrt x * h x) x := by
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have he : Real.sqrt x * h x = deriv g x := by
      dsimp [h]
      field_simp
    rw [he]
    exact (hasDerivAt_airy_liouville_product x hx).differentiableAt.hasDerivAt
  have hh (x : ℝ) (hx : 0 < x) :
      HasDerivAt h (-Real.sqrt x * (1 + 5 / (16 * x ^ 3)) * g x) x :=
    hasDerivAt_airy_liouville_normalized_derivative x hx
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨15 / 16 * B + 1, by positivity, ?_⟩
  intro x hx
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have he := (airy_normalized_energy_bounded g h hg hh x hx).1
  change h x ^ 2 + (1 + 5 / (16 * x ^ 3)) * g x ^ 2 ≤ B at he
  have hq : 0 ≤ 5 / (16 * x ^ 3) := by positivity
  have hgsq : g x ^ 2 ≤ B := by
    have hp := mul_nonneg hq (sq_nonneg (g x))
    nlinarith [sq_nonneg (h x)]
  have hneg : -15 / (16 * x ^ 4) * g x ^ 2 ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    · exact sq_nonneg _
  rw [abs_of_nonpos hneg]
  have hden : 0 < x ^ 4 := pow_pos hxp _
  apply (le_div_iff₀ hden).2
  field_simp
  nlinarith


/-- Integrating the Liouville energy derivative gives an inverse-cube bound
on its variation. The majorant is interval integrable. This is an analytic
consequence of `physical_airy_liouville_energy_derivative_bound` for the
count-moment estimates of Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_liouville_energy_interval_bound :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    let h := fun t : ℝ => deriv g t / Real.sqrt t
    let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => C / t ^ 4) volume a b ∧
      |E b - E a| ≤ C / (3 * a ^ 3) := by
  dsimp only
  let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
  let h := fun t : ℝ => deriv g t / Real.sqrt t
  let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
  let D := fun t : ℝ => -15 / (16 * t ^ 4) * g t ^ 2
  obtain ⟨C, hC, hbound⟩ := physical_airy_liouville_energy_derivative_bound
  refine ⟨C, hC, ?_⟩
  intro a b ha hab
  have htpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := by linarith [ht.1]
  have hgcont : ContinuousOn g (Icc a b) := by
    intro t ht
    exact (hasDerivAt_airy_liouville_product t (htpos t ht)).continuousAt.continuousWithinAt
  have hdcont : ContinuousOn D (Icc a b) := by
    apply (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 4)) ?_).mul
      (hgcont.pow 2)
    intro t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (htpos t ht).ne')
  have hqcont : ContinuousOn (fun t : ℝ => C / t ^ 4) (Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.pow 4)
    intro t ht
    exact pow_ne_zero _ (htpos t ht).ne'
  have hdint : IntervalIntegrable D volume a b := hdcont.intervalIntegrable_of_Icc hab
  have hqint : IntervalIntegrable (fun t : ℝ => C / t ^ 4) volume a b :=
    hqcont.intervalIntegrable_of_Icc hab
  refine ⟨hqint, ?_⟩
  change |E b - E a| ≤ C / (3 * a ^ 3)
  -- Integrate the exact energy derivative over the interval.
  have hFTC : (∫ t in a..b, D t) = E b - E a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
      exact hasDerivAt_physical_airy_liouville_energy t (htpos t ht')
    · exact hdint
  have hcomp := intervalIntegral.integral_mono_on hab hdint.abs hqint (fun t ht =>
    hbound t (le_trans ha ht.1))
  have habs : |∫ t in a..b, D t| ≤ ∫ t in a..b, |D t| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have hPder (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => -C / (3 * t ^ 3)) (C / t ^ 4) t := by
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
    have hp := (hasDerivAt_const t (-C / 3)).div (hasDerivAt_pow 3 t)
      (pow_ne_zero 3 (htpos t ht').ne')
    convert hp using 1
    · funext y
      simp only [Pi.div_apply]
      ring
    · have htne : t ≠ 0 := (htpos t ht').ne'
      field_simp [htne]
      ring
  have hP : (∫ t in a..b, C / t ^ 4) = -C / (3 * b ^ 3) - (-C / (3 * a ^ 3)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hPder hqint
  have hbpos : 0 < b := by linarith
  have hnonneg : 0 ≤ C / (3 * b ^ 3) := by positivity
  rw [hFTC] at habs
  simp only [neg_div] at hP
  linarith


/-- The physical Liouville energy converges with an inverse-cube error.
This combines `physical_airy_liouville_energy_tendsto` with
`physical_airy_liouville_energy_interval_bound`; the argument is an analytic
derivation supporting Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_liouville_energy_limit_bound :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    let h := fun t : ℝ => deriv g t / Real.sqrt t
    let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
    ∃ L C : ℝ, 0 < C ∧ Tendsto E atTop (nhds L) ∧
      ∀ a : ℝ, 1 ≤ a → |E a - L| ≤ C / a ^ 3 := by
  dsimp only
  let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
  let h := fun t : ℝ => deriv g t / Real.sqrt t
  let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
  obtain ⟨L, hL⟩ := physical_airy_liouville_energy_tendsto
  obtain ⟨C, hC, hbound⟩ := physical_airy_liouville_energy_interval_bound
  refine ⟨L, C, hC, hL, ?_⟩
  intro a ha
  have ht : Tendsto (fun b : ℝ => |E b - E a|) atTop (nhds |L - E a|) :=
    (hL.sub tendsto_const_nhds).abs
  have hlim : |L - E a| ≤ C / (3 * a ^ 3) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop a] with b hb
    exact (hbound a b ha hb).2
  have hthird : C / (3 * a ^ 3) ≤ C / a ^ 3 := by
    have hp : 0 < a ^ 3 := pow_pos (by linarith) _
    apply (div_le_div_iff₀ (by positivity : 0 < 3 * a ^ 3) hp).2
    nlinarith
  rw [abs_sub_comm]
  exact hlim.trans hthird


/-- The exact physical diagonal in Liouville variables follows from
`physical_airy_kernel_diagonal` and `hasDerivAt_airy_liouville_product`.
It is a separate analytic identity for the count-moment estimates in
Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_diagonal_liouville_identity (x : ℝ) (hx : 0 < x) :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    let h := fun t : ℝ => deriv g t / Real.sqrt t
    physicalAirySpectralKernel 0 (-x) (-x) =
      Real.sqrt x * (h x ^ 2 + (1 + 5 / (16 * x ^ 3)) * g x ^ 2) -
        h x * g x / (2 * x) - g x ^ 2 / (4 * x ^ 2 * Real.sqrt x) := by
  dsimp only
  let p := x ^ (1 / 4 : ℝ)
  let A := physicalAiryProfile (-x)
  let Ap := deriv physicalAiryProfile (-x)
  have hp : 0 < p := Real.rpow_pos_of_pos hx _
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hroot : Real.sqrt x = p * p := by
    dsimp [p]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hp4 : p ^ 4 = x := by
    have ht := Real.sq_sqrt hx.le
    rw [hroot] at ht
    nlinarith
  have hd := (hasDerivAt_airy_liouville_product x hx).deriv
  rw [Real.rpow_sub_one hx.ne'] at hd
  change deriv (fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)) x =
    (1 / 4 : ℝ) * (p / x) * A - p * Ap at hd
  rw [(physical_airy_kernel_diagonal (-x)).2, hd]
  change Ap ^ 2 - (-x) * A ^ 2 =
    Real.sqrt x * ((((1 / 4 : ℝ) * (p / x) * A - p * Ap) / Real.sqrt x) ^ 2 +
      (1 + 5 / (16 * x ^ 3)) * (p * A) ^ 2) -
      (((1 / 4 : ℝ) * (p / x) * A - p * Ap) / Real.sqrt x) * (p * A) / (2 * x) -
      (p * A) ^ 2 / (4 * x ^ 2 * Real.sqrt x)
  rw [hroot]
  rw [← hp4]
  field_simp [hp.ne']
  ring


/-- The Liouville energy limit determines the leading square-root diagonal
with an inverse-distance error, by `physical_airy_diagonal_liouville_identity`
and `physical_airy_liouville_energy_limit_bound`. -/
private theorem physical_airy_diagonal_neg_error_of_energy_limit :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    let h := fun t : ℝ => deriv g t / Real.sqrt t
    let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
    ∃ L C : ℝ, 0 < C ∧ Tendsto E atTop (𝓝 L) ∧ ∀ x : ℝ, 1 ≤ x →
      |physicalAirySpectralKernel 0 (-x) (-x) - L * Real.sqrt x| ≤ C / x := by
  let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
  let h := fun t : ℝ => deriv g t / Real.sqrt t
  let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
  obtain ⟨L, C, hC, hlim, herror⟩ := physical_airy_liouville_energy_limit_bound
  let B := |L| + C
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) hC.le
  refine ⟨L, C + B + B, by positivity, hlim, ?_⟩
  intro x hx
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hs : 1 ≤ Real.sqrt x := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have hsx : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hp.le, mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg x)]
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx3 : x ^ 2 ≤ x ^ 3 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg x)
  have hcub : 1 ≤ x ^ 3 := hx.trans (hx2.trans hx3)
  have he : |E x - L| ≤ C / x ^ 3 := herror x hx
  have hE : E x ≤ B := by
    have hfrac : C / x ^ 3 ≤ C := (div_le_iff₀ (pow_pos hp 3)).2 (by nlinarith)
    dsimp [B]
    linarith [(abs_le.mp he).2, le_abs_self L]
  have hsum : h x ^ 2 + g x ^ 2 ≤ B := by
    have hpos : 0 ≤ 5 / (16 * x ^ 3) * g x ^ 2 := by positivity
    dsimp [E] at hE
    linarith
  have hg : g x ^ 2 ≤ B := by linarith [sq_nonneg (h x)]
  have hprod : |h x * g x| ≤ B := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|h x| - |g x|), sq_abs (h x), sq_abs (g x)]
  -- Bound the energy error and the two explicit correction terms separately.
  have hfirst : |Real.sqrt x * (E x - L)| ≤ C / x := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt x * |E x - L| ≤ x * (C / x ^ 3) :=
        mul_le_mul hsx he (abs_nonneg _) hp.le
      _ = C / x ^ 2 := by field_simp
      _ ≤ C / x := div_le_div_of_nonneg_left hC.le hp hx2
  have hsecond : |h x * g x / (2 * x)| ≤ B / x := by
    rw [abs_div, abs_of_pos (show 0 < 2 * x by positivity)]
    exact (div_le_div_of_nonneg_right hprod (by positivity)).trans
      (div_le_div_of_nonneg_left hB hp (by linarith))
  have hthird : |g x ^ 2 / (4 * x ^ 2 * Real.sqrt x)| ≤ B / x := by
    have hden : x ≤ 4 * x ^ 2 * Real.sqrt x := by
      calc
        x ≤ x ^ 2 := hx2
        _ ≤ 4 * x ^ 2 * Real.sqrt x := by
          nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
    rw [abs_of_nonneg (by positivity : 0 ≤ g x ^ 2 / (4 * x ^ 2 * Real.sqrt x))]
    exact (div_le_div_of_nonneg_right hg (by positivity)).trans
      (div_le_div_of_nonneg_left hB hp hden)
  have hdiag : physicalAirySpectralKernel 0 (-x) (-x) =
      Real.sqrt x * E x - h x * g x / (2 * x) - g x ^ 2 / (4 * x ^ 2 * Real.sqrt x) :=
    physical_airy_diagonal_liouville_identity x hp
  rw [hdiag, show Real.sqrt x * E x - h x * g x / (2 * x) -
      g x ^ 2 / (4 * x ^ 2 * Real.sqrt x) - L * Real.sqrt x =
      Real.sqrt x * (E x - L) - h x * g x / (2 * x) -
        g x ^ 2 / (4 * x ^ 2 * Real.sqrt x) by ring]
  have habs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b
  exact ((habs _ _).trans (add_le_add
    ((habs _ _).trans (add_le_add hfirst hsecond)) hthird)).trans_eq
      (by simp only [← add_div])

private theorem scaled_diagonal_sqrt_integral (d : ℝ) (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => Real.exp (-d * x) * Real.sqrt x) (Ioi 0) ∧
    Real.sqrt d * (d * ∫ x in Ioi (0 : ℝ), Real.exp (-d * x) * Real.sqrt x) =
      Real.sqrt Real.pi / 2 := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := 1 / 2) (by norm_num) zero_lt_one hd
  refine ⟨?_, ?_⟩
  · simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm] using hi
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hd
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hgamma
  simp only [← Real.sqrt_eq_rpow] at hgamma
  rw [show (fun x : ℝ => Real.exp (-d * x) * Real.sqrt x) =
    fun x => Real.sqrt x * Real.exp (-(d * x)) by
      funext x; rw [neg_mul, mul_comm], hgamma]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    Real.rpow_add (by positivity : 0 < 1 / d), Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  field_simp [(Real.sqrt_pos.2 hd).ne', hd.ne']


/-- The Gaussian pairing identifies the physical Liouville energy limit as
`1/π` and fixes the leading coefficient of the negative diagonal. This is the
density input for Dauvergne–Virág §5, Lemma 5.1(i), derived from
`physical_airy_liouville_energy_limit_bound` and
`physical_airy_negative_diagonal_gaussian_integration_by_parts`. -/
theorem physical_airy_liouville_energy_normalization :
    let g := fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)
    let h := fun t : ℝ => deriv g t / Real.sqrt t
    let E := fun t : ℝ => h t ^ 2 + (1 + 5 / (16 * t ^ 3)) * g t ^ 2
    Tendsto E atTop (𝓝 (1 / Real.pi)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |physicalAirySpectralKernel 0 (-x) (-x) - Real.sqrt x / Real.pi| ≤ C / x := by
  obtain ⟨L, C, hC, hlim, herror⟩ := physical_airy_diagonal_neg_error_of_energy_limit
  let F := fun x : ℝ => physicalAirySpectralKernel 0 (-x) (-x)
  let R := fun x : ℝ => F x - L * Real.sqrt x
  have hR : Continuous R :=
    (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_physical_airy_diagonal_neg x).continuousAt).sub
        (continuous_const.mul Real.continuous_sqrt)
  -- Extend the inverse-distance estimate to a uniform bound by compactness.
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hR.abs.continuousOn
  let B := |R y| + C
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) hC.le
  have hb (x : ℝ) (hx : 0 ≤ x) : |R x| ≤ B := by
    by_cases h : x ≤ 1
    · exact (hy ⟨hx, h⟩).trans (le_add_of_nonneg_right hC.le)
    · exact (herror x (le_of_not_ge h)).trans
        (((div_le_iff₀ (zero_lt_one.trans (lt_of_not_ge h))).2 (by nlinarith)).trans
          (le_add_of_nonneg_left (abs_nonneg _)))
  let Q := fun d : ℝ => Real.sqrt d *
    (∫ x in Ioi (0 : ℝ), Real.exp (-d * x) * physicalAiryProfile (-x) ^ 2)
  have hclose (d : ℝ) (hd : 0 < d) :
      |Q d - L * (Real.sqrt Real.pi / 2)| ≤
        Real.sqrt d * (B + |F 0|) := by
    let w := fun x : ℝ => Real.exp (-d * x)
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    obtain ⟨_, hf, hparts⟩ := physical_airy_negative_diagonal_gaussian_integration_by_parts d hd
    obtain ⟨hs, hscale⟩ := scaled_diagonal_sqrt_integral d hd
    have hlead : Integrable (fun x => L * (w x * Real.sqrt x)) μ := hs.const_mul L
    have hr : Integrable (fun x => w x * R x) μ := by
      have hi : Integrable (fun x => w x * F x) μ := hf
      refine (hi.sub hlead).congr ?_
      filter_upwards with x
      dsimp [R]
      ring
    have hw : Integrable w μ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0
    have hwval : (∫ x, w x ∂μ) = 1 / d := by
      simpa only [w, μ, mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg] using
        integral_exp_mul_Ioi (neg_lt_zero.mpr hd) (0 : ℝ)
    have hbound : |∫ x, w x * R x ∂μ| ≤ B / d := by
      refine (abs_integral_le_integral_abs).trans ?_
      rw [show B / d = B * (1 / d) by ring, ← hwval, ← integral_const_mul]
      apply integral_mono_ae hr.abs (hw.const_mul B)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with x hx
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x (le_of_lt hx)) (Real.exp_nonneg _)
    have hsplit : (∫ x, w x * F x ∂μ) =
        (∫ x, w x * R x ∂μ) + L * (∫ x, w x * Real.sqrt x ∂μ) := by
      rw [← integral_const_mul, ← integral_add hr hlead]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [R]
      ring
    have hidentity : Q d - L * (Real.sqrt Real.pi / 2) =
        Real.sqrt d * (d * (∫ x, w x * R x ∂μ) - F 0) := by
      dsimp [Q]
      rw [hparts]
      have hF0 : F 0 = physicalAirySpectralKernel 0 0 0 := by simp only [F, neg_zero]
      rw [← hF0]
      change Real.sqrt d * (-F 0 + d * (∫ x, w x * F x ∂μ)) - _ = _
      rw [hsplit, ← hscale]
      ring
    rw [hidentity, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have habs := abs_sub_le (d * (∫ x, w x * R x ∂μ)) 0 (F 0)
    simp only [sub_zero, zero_sub, abs_neg] at habs
    refine habs.trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hbound hd.le).trans_eq (by field_simp)
  -- The scaled remainder and the endpoint term vanish as the weight tends to one.
  have hsmall : Tendsto (fun d : ℝ => Real.sqrt d * (B + |F 0|)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun d : ℝ => Real.sqrt d * (B + |F 0|)) 0 := by fun_prop
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Real.sqrt_zero, zero_mul] using ht
  have hdiff : Tendsto (fun d => Q d - L * (Real.sqrt Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hsmall
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact hclose d hd
  have hgauss : Tendsto Q (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt Real.pi))) :=
    tendsto_physical_airy_gaussian_reflected_square
  have hcoeff : L * (Real.sqrt Real.pi / 2) = 1 / (2 * Real.sqrt Real.pi) := by
    have he := tendsto_nhds_unique (hgauss.sub_const (L * (Real.sqrt Real.pi / 2))) hdiff
    linarith
  have hL : L = 1 / Real.pi := by
    have hp := (Real.sqrt_pos.2 Real.pi_pos).ne'
    apply (mul_right_cancel₀ (show Real.sqrt Real.pi / 2 ≠ 0 by positivity))
    rw [hcoeff]
    field_simp [hp, Real.pi_pos.ne']
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  refine ⟨hL ▸ hlim, C, hC, fun x hx => ?_⟩
  rw [show Real.sqrt x / Real.pi = (1 / Real.pi) * Real.sqrt x by ring, ← hL]
  exact herror x hx

/-- The physical negative Airy diagonal has leading coefficient `1/π`
with a uniform inverse-distance error, by `physical_airy_liouville_energy_normalization`.
This is the density estimate used for Dauvergne–Virág §5, Lemma 5.1(i). -/
theorem physical_airy_diagonal_neg_error :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |physicalAirySpectralKernel 0 (-x) (-x) - Real.sqrt x / Real.pi| ≤ C / x :=
  physical_airy_liouville_energy_normalization.2

end
end PathLaws
