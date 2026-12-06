/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173SmallBallDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp

/-!
# Small balls of the extracted quadratic in C173

For Eq. (11), a cube contained in the positive diagonal ellipsoid and a cube
containing it have volume proportional to `ε ^ (n / 2)`. Continuity and positivity
of the Gibbs density at the origin preserve this exponent.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace C173.SmallBall

/-- The variable part of Eq. (10), with positive coefficients `a i`. -/
noncomputable def diagonalQuadratic {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  ∑ i, a i * x i ^ 2

private theorem continuous_diagonalQuadratic {n : ℕ} (a : Fin n → ℝ) :
    Continuous (diagonalQuadratic a) := by
  unfold diagonalQuadratic
  fun_prop

/-- The law of Eq. (10) for density `ρ`, diagonal coefficients `a` and additive shift `c`. -/
noncomputable def quadraticLaw {n : ℕ} (a : Fin n → ℝ)
    (ρ : (Fin n → ℝ) → ℝ) (c : ℝ) : Measure ℝ :=
  (volume.withDensity fun x => ENNReal.ofReal (ρ x)).map fun x => c + diagonalQuadratic a x

private theorem quadraticLaw_real_Iic {n : ℕ} (a : Fin n → ℝ)
    (ρ : (Fin n → ℝ) → ℝ) (c t : ℝ) :
    (quadraticLaw a ρ c).real (Iic t) =
      (volume.withDensity fun x => ENNReal.ofReal (ρ x)).real
        {x | c + diagonalQuadratic a x ≤ t} := by
  have hmeas : Measurable (fun x => c + diagonalQuadratic a x) :=
    (continuous_const.add (continuous_diagonalQuadratic a)).measurable
  exact congrArg ENNReal.toReal (Measure.map_apply hmeas measurableSet_Iic)

private theorem quadraticLaw_zero_below {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : (Fin n → ℝ) → ℝ) {c t : ℝ} (ht : t < c) :
    (quadraticLaw a ρ c).real (Iic t) = 0 := by
  rw [quadraticLaw_real_Iic]
  have hset : {x | c + diagonalQuadratic a x ≤ t} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    have hq : 0 ≤ diagonalQuadratic a x :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
    linarith
  rw [hset]
  simp [Measure.real]

private theorem volume_cube_sqrt {n : ℕ} (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.closedBall (0 : Fin n → ℝ) (Real.sqrt (ε / b))) =
      ENNReal.ofReal ((2 / Real.sqrt b) ^ n * ε ^ ((n : ℝ) / 2)) := by
  rw [Real.volume_pi_closedBall 0 (Real.sqrt_nonneg _), Fintype.card_fin]
  congr 1
  rw [Real.sqrt_div hε.le, Real.rpow_div_two_eq_sqrt _ hε.le, Real.rpow_natCast, ← mul_pow]
  congr 1
  ring

private theorem setLIntegral_const_eq {n : ℕ} (s : Set (Fin n → ℝ)) (k : ℝ≥0∞) :
    (∫⁻ _ in s, k ∂volume) = k * volume s := by
  rw [lintegral_const, Measure.restrict_apply_univ]

/-- The quadratic scalar CDF satisfies Eq. (11)'s two-sided power bounds. -/
theorem quadraticLaw_hasSmallBallExponent {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (ρ : (Fin n → ℝ) → ℝ) (hρ : ContinuousAt ρ 0)
    (hρ0 : 0 < ρ 0) (c : ℝ) :
    HasSmallBallExponent (fun t => (quadraticLaw a ρ c).real (Iic t)) c ((n : ℝ) / 2) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ a
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let b := a i₀
  have hb : 0 < b := ha i₀
  have hb_le (i : Fin n) : b ≤ a i := hi₀ i (Finset.mem_univ _)
  let B := 1 + ∑ i, a i
  have hsum : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => (ha i).le
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one hsum
  obtain ⟨r, hr, hdensity⟩ := Metric.continuousAt_iff.mp hρ (ρ 0 / 2) (half_pos hρ0)
  refine ⟨(ρ 0 / 2) * (2 / Real.sqrt B) ^ n,
    (ρ 0 + ρ 0 / 2) * (2 / Real.sqrt b) ^ n, b * r ^ 2,
    by positivity, by positivity, by positivity, ?_⟩
  intro ε hε hεr
  let s := {x | diagonalQuadratic a x ≤ ε}
  let inner := Metric.closedBall (0 : Fin n → ℝ) (Real.sqrt (ε / B))
  let outer := Metric.closedBall (0 : Fin n → ℝ) (Real.sqrt (ε / b))
  have hinner : inner ⊆ s := by
    intro x hx
    have hnorm : ‖x‖ ≤ Real.sqrt (ε / B) := by
      simpa [inner, Metric.mem_closedBall, dist_zero_right] using hx
    have hsqrt : Real.sqrt (ε / B) ^ 2 = ε / B := Real.sq_sqrt (div_nonneg hε.le hB.le)
    calc
      diagonalQuadratic a x ≤ ∑ i : Fin n, a i * (ε / B) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (ha i).le
        have hcoord : |x i| ≤ Real.sqrt (ε / B) := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hnorm
        rw [← hsqrt, ← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      _ = (∑ i : Fin n, a i) * (ε / B) := (Finset.sum_mul _ _ _).symm
      _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
      _ = ε := by field_simp [hB.ne']
  have houter : s ⊆ outer := by
    intro x hx
    change diagonalQuadratic a x ≤ ε at hx
    simp only [outer, Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    have hi : a i * x i ^ 2 ≤ diagonalQuadratic a x :=
      Finset.single_le_sum (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (Finset.mem_univ i)
    have hsq : x i ^ 2 ≤ ε / b := by
      apply (le_div_iff₀ hb).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (hb_le i) (sq_nonneg _)).trans (hi.trans hx)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨Real.neg_sqrt_le_of_sq_le hsq, Real.le_sqrt_of_sq_le hsq⟩
  have hsmall (x) (hx : x ∈ s) : dist x 0 < r := by
    have hout : dist x 0 ≤ Real.sqrt (ε / b) := houter hx
    have hr' : ε / b < r ^ 2 := (div_lt_iff₀ hb).2 (by simpa only [mul_comm] using hεr)
    have hsqrt : Real.sqrt (ε / b) < r := by
      simpa only [Real.sqrt_sq hr.le] using Real.sqrt_lt_sqrt (by positivity) hr'
    exact hout.trans_lt hsqrt
  have hs : MeasurableSet s := (continuous_diagonalQuadratic a).measurable measurableSet_Iic
  have hρbounds (x) (hx : x ∈ s) : ρ 0 / 2 ≤ ρ x ∧ ρ x ≤ ρ 0 + ρ 0 / 2 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (by simpa only [Real.dist_eq] using hdensity (hsmall x hx))
    constructor <;> linarith
  have hleft : ENNReal.ofReal (ρ 0 / 2) * volume inner ≤
      ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂volume := by
    refine (mul_le_mul_of_nonneg_left (measure_mono hinner) zero_le).trans ?_
    rw [← setLIntegral_const_eq]
    exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (hρbounds x hx).1
  have hright : (∫⁻ x in s, ENNReal.ofReal (ρ x) ∂volume) ≤
      ENNReal.ofReal (ρ 0 + ρ 0 / 2) * volume outer := by
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal (ρ 0 + ρ 0 / 2) ∂volume :=
        setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (hρbounds x hx).2
      _ = ENNReal.ofReal (ρ 0 + ρ 0 / 2) * volume s := setLIntegral_const_eq _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono houter) zero_le
  have hvolInner :
      volume inner = ENNReal.ofReal ((2 / Real.sqrt B) ^ n * ε ^ ((n : ℝ) / 2)) :=
    volume_cube_sqrt B hε
  have hvolOuter :
      volume outer = ENNReal.ofReal ((2 / Real.sqrt b) ^ n * ε ^ ((n : ℝ) / 2)) :=
    volume_cube_sqrt b hε
  have hright' : ENNReal.ofReal (ρ 0 + ρ 0 / 2) * volume outer ≠ ⊤ := by
    rw [hvolOuter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfin : (∫⁻ x in s, ENNReal.ofReal (ρ x) ∂volume) ≠ ⊤ :=
    (lt_of_le_of_lt hright (lt_top_iff_ne_top.mpr hright')).ne
  have hCdf : (quadraticLaw a ρ c).real (Iic (c + ε)) =
      (∫⁻ x in s, ENNReal.ofReal (ρ x) ∂volume).toReal := by
    rw [quadraticLaw_real_Iic, show {x | c + diagonalQuadratic a x ≤ c + ε} = s by
      ext x
      simp [s], withDensity_real_apply _ hs]
  simp only [hCdf]
  constructor
  · have h := ENNReal.toReal_mono hfin hleft
    rw [hvolInner, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ← mul_assoc] at h
    exact h
  · have h := ENNReal.toReal_mono hright' hright
    rw [hvolOuter, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ← mul_assoc] at h
    exact h

/-- The shifted positive diagonal pushforward determines dimension under the Gibbs small-ball
conditions, even with different unknown coefficient vectors and densities. -/
theorem endpoint_dimension_eq_of_same_quadraticLaw {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ρ : (Fin n → ℝ) → ℝ) (σ : (Fin m → ℝ) → ℝ)
    (hρ : ContinuousAt ρ 0) (hσ : ContinuousAt σ 0) (hρ0 : 0 < ρ 0) (hσ0 : 0 < σ 0)
    {c d : ℝ} (hsame : quadraticLaw a ρ c = quadraticLaw b σ d) : c = d ∧ n = m :=
  endpoint_dimension_eq_of_same_cdf
    (funext fun t => congrArg (fun μ : Measure ℝ => μ.real (Iic t)) hsame)
    (fun _ => quadraticLaw_zero_below a ha ρ) (fun _ => quadraticLaw_zero_below b hb σ)
    (quadraticLaw_hasSmallBallExponent hn a ha ρ hρ hρ0 c)
    (quadraticLaw_hasSmallBallExponent hm b hb σ hσ hσ0 d)

end C173.SmallBall
