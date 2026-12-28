/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.CompensatedWork
public import LeanPool.SchrodingerPoissonConvergence.BondEstimates

/-! # Leading force changes between the segment center and update layer -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex
noncomputable section

private theorem norm_re_product (a b : ℂ) : ‖(↑a.re : ℂ) * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)

/-- Changing the layer in the leading matter force costs only products
    of the actual midpoint offsets and the native amplitudes. -/
theorem leading_matter_force_centering (a b u v A B U V : ℂ) :
    ‖leadingMatterForce A B U V - leadingMatterForce a b u v‖ ≤
      38 * ((‖B‖ + ‖V‖) * ‖U - u‖ + (‖B - b‖ + ‖V - v‖) * ‖u‖ +
        ‖V‖ * ‖A - a‖ + ‖V - v‖ * ‖a‖) := by
  let q₁ := (↑(B + V).re : ℂ) * (U - u)
  let q₂ := (↑((B - b) + (V - v)).re : ℂ) * u
  let q₃ := (↑V.re : ℂ) * (A - a)
  let q₄ := (↑(V - v).re : ℂ) * a
  have he : leadingMatterForce A B U V - leadingMatterForce a b u v = -38 * (q₁ + q₂ + q₃ + q₄) :=
    by
    simp only [leadingMatterForce, q₁, q₂, q₃, q₄, Complex.add_re, Complex.sub_re,
      Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have h₁ : ‖q₁‖ ≤ (‖B‖ + ‖V‖) * ‖U - u‖ := (norm_re_product _ _).trans
    (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  have h₂ : ‖q₂‖ ≤ (‖B - b‖ + ‖V - v‖) * ‖u‖ := (norm_re_product _ _).trans
    (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  have h₃ : ‖q₃‖ ≤ ‖V‖ * ‖A - a‖ := norm_re_product _ _
  have h₄ : ‖q₄‖ ≤ ‖V - v‖ * ‖a‖ := norm_re_product _ _
  rw [he, norm_mul, norm_neg, show ‖(38 : ℂ)‖ = 38 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

/-- The regulator density force has a corresponding centered estimate.
    It needs no spatially constant χ direction. -/
theorem leading_regulator_force_centering (a u A U : ℂ) :
    ‖leadingRegulatorForce A U - leadingRegulatorForce a u‖ ≤
      19 * ((2 * ‖A‖ + ‖U‖ + ‖u‖) * ‖U - u‖ + 2 * ‖A - a‖ * ‖u‖) := by
  let q₁ := realPair A (U - u)
  let q₂ := realPair (A - a) u
  let q₃ := realPair (U + u) (U - u)
  have hq : normSq (A + U) - normSq A - (normSq (a + u) - normSq a) =
      2 * q₁ + 2 * q₂ + q₃ := by
    simp [q₁, q₂, q₃, realPair, Complex.normSq_apply, Complex.mul_re]
    ring
  have he : leadingRegulatorForce A U - leadingRegulatorForce a u =
      (-19 : ℂ) * ((2 * q₁ + 2 * q₂ + q₃ : ℝ) : ℂ) := by
    unfold leadingRegulatorForce
    rw [← hq]
    push_cast
    ring
  have h₁ : |q₁| ≤ ‖A‖ * ‖U - u‖ := abs_realPair_le _ _
  have h₂ : |q₂| ≤ ‖A - a‖ * ‖u‖ := abs_realPair_le _ _
  have h₃ : |q₃| ≤ (‖U‖ + ‖u‖) * ‖U - u‖ := (abs_realPair_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  rw [he, norm_mul, norm_neg, show ‖(19 : ℂ)‖ = 19 by norm_num,
    Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ht := (abs_add_le (2 * q₁ + 2 * q₂) q₃).trans
    (add_le_add (abs_add_le (2 * q₁) (2 * q₂)) (le_refl _))
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  linarith only [ht, h₁, h₂, h₃]

private theorem density_increment (a u : ℂ) :
    |normSq (a + u) - normSq a| ≤ (‖a + u‖ + ‖a‖) * ‖u‖ := by
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq,
    show ‖a + u‖ ^ 2 - ‖a‖ ^ 2 = (‖a + u‖ - ‖a‖) * (‖a + u‖ + ‖a‖) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a + u‖ + ‖a‖), mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (a + u) a

/-- The exact cubic remainder in the matter onsite force has a spatially
    weighted χ error. Squaring and summing does not require χ in ℓ². -/
theorem matter_onsite_cubic_difference (p b u v : ℂ) {P : ℝ}
    (hp : ‖p‖ ≤ P) (hb : ‖b‖ ≤ P) (hu : ‖u‖ ≤ P) (hv : ‖v‖ ≤ P) :
    ‖(↑(normSq (p + u) + normSq (b + v)) : ℂ) * (p + u) -
        (↑(normSq p + normSq b) : ℂ) * p‖ ≤
      11 * P ^ 2 * ‖u‖ + 3 * P * ‖p * v‖ := by
  let s := normSq (p + u) + normSq (b + v)
  let t := normSq p + normSq b
  have hp₀ := norm_nonneg p
  have hP := hp₀.trans hp
  have hpu : ‖p + u‖ ≤ 2 * P := (norm_add_le _ _).trans (by linarith only [hp, hu])
  have hbv : ‖b + v‖ ≤ 2 * P := (norm_add_le _ _).trans (by linarith only [hb, hv])
  have hs : s ≤ 8 * P ^ 2 := by
    dsimp only [s]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hpu 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hbv 2
    linarith only [h₁, h₂]
  have hd (a w : ℂ) (ha : ‖a‖ ≤ P) (haw : ‖a + w‖ ≤ 2 * P) :
      |normSq (a + w) - normSq a| ≤ 3 * P * ‖w‖ :=
    (density_increment a w).trans (mul_le_mul_of_nonneg_right
      (by linarith only [ha, haw]) (norm_nonneg _))
  have ht : |s - t| ≤ 3 * P * ‖u‖ + 3 * P * ‖v‖ := by
    have he : s - t = (normSq (p + u) - normSq p) + (normSq (b + v) - normSq b) := by
      dsimp only [s, t]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (hd p u hp hpu) (hd b v hb hbv))
  change ‖(s : ℂ) * (p + u) - (t : ℂ) * p‖ ≤ _
  rw [show (s : ℂ) * (p + u) - (t : ℂ) * p = (s : ℂ) * u + ((s - t : ℝ) : ℂ) * p by
    push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ s from add_nonneg (normSq_nonneg _) (normSq_nonneg _)), norm_mul]
  have h₁ := mul_le_mul_of_nonneg_right hs (norm_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right ht hp₀
  have h₃ : 3 * P * ‖u‖ * ‖p‖ ≤ 3 * P * ‖u‖ * P :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  linarith only [h₁, h₂, h₃]

/-- The mixed onsite regulator term that remains after removing its
    leading Poisson source has the same weighted χ structure. -/
theorem regulator_onsite_mixed_difference (p b u v : ℂ) {P : ℝ}
    (hp : ‖p‖ ≤ P) (hb : ‖b‖ ≤ P) (hu : ‖u‖ ≤ P) (hv : ‖v‖ ≤ P) :
    ‖(↑(normSq (p + u)) : ℂ) * (b + v) - (↑(normSq p) : ℂ) * b‖ ≤
      6 * P ^ 2 * ‖u‖ + P * ‖p * v‖ := by
  have hP := (norm_nonneg p).trans hp
  have hpu : ‖p + u‖ ≤ 2 * P := (norm_add_le _ _).trans (by linarith only [hp, hu])
  have hbv : ‖b + v‖ ≤ 2 * P := (norm_add_le _ _).trans (by linarith only [hb, hv])
  have hd : |normSq (p + u) - normSq p| ≤ 3 * P * ‖u‖ :=
    (density_increment p u).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hpu, hp]) (norm_nonneg u))
  rw [show (↑(normSq (p + u)) : ℂ) * (b + v) - (↑(normSq p) : ℂ) * b =
      (↑(normSq (p + u) - normSq p) : ℂ) * (b + v) + (↑(normSq p) : ℂ) * v by push_cast; ring]
  have hq : normSq p ≤ P * ‖p‖ := by
    rw [normSq_eq_norm_sq, pow_two]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (normSq_nonneg p), norm_mul]
  calc
    _ ≤ (3 * P * ‖u‖) * (2 * P) + (P * ‖p‖) * ‖v‖ := add_le_add
      (mul_le_mul hd hbv (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    _ = _ := by ring

/-- The two polynomial onsite remainders satisfy compatible ℓ² bounds
    on the same Ψ and χ profiles. The mixed products use the Ψ ℓ³ and χ
    ℓ⁶ controls supplied by the coupled energy argument. -/
theorem onsite_cubic_spatial_bounds (p b u v : Profile Stage1Native.SharedAction.CubicSite)
    {P A U K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hp : ∀ i, ‖p i‖ ≤ P) (hb : ∀ i, ‖b i‖ ≤ P)
    (hu : ∀ i, ‖u i‖ ≤ P) (hv : ∀ i, ‖v i‖ ≤ P)
    (hp₃ : SpatialBound 3 p A) (hu₂ : SpatialBound 2 u U) (hv₆ : SpatialBound 6 v K) :
    SpatialBound 2 (fun i =>
      (↑(normSq (p i + u i) + normSq (b i + v i)) : ℂ) * (p i + u i) -
        (↑(normSq (p i) + normSq (b i)) : ℂ) * p i) (11 * P ^ 2 * U + 3 * P * (A * K)) ∧
    SpatialBound 2 (fun i => (↑(normSq (p i + u i)) : ℂ) * (b i + v i) -
        (↑(normSq (p i)) : ℂ) * b i) (6 * P ^ 2 * U + P * (A * K)) := by
  have hP := (norm_nonneg (p 0)).trans (hp 0)
  have hmul := SpatialBound.mul_three_six hA hK hp₃ hv₆
  have mul_real (r : ℝ) (hr : 0 ≤ r) {f : Profile Stage1Native.SharedAction.CubicSite}
      {M : ℝ} (hf : SpatialBound 2 f M) :
      SpatialBound 2 (fun i => (r : ℂ) * f i) (r * M) := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using hf.mul_const (r : ℂ)
  have hn (r : ℝ) (hr : 0 ≤ r) (z : ℂ) : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  refine ⟨SpatialBound.sq_of_norm_add (mul_real (11 * P ^ 2) (by positivity) hu₂)
      (mul_real (3 * P) (by positivity) hmul) (fun i => ?_),
    SpatialBound.sq_of_norm_add (mul_real (6 * P ^ 2) (by positivity) hu₂)
      (mul_real P hP hmul) (fun i => ?_)⟩
  · rw [hn _ (by positivity), hn _ (by positivity)]
    exact matter_onsite_cubic_difference _ _ _ _ (hp i) (hb i) (hu i) (hv i)
  · rw [hn _ (by positivity), hn _ hP]
    exact regulator_onsite_mixed_difference _ _ _ _ (hp i) (hb i) (hu i) (hv i)

/-- The V3.7 flat well has fourth-order local Lipschitz suppression in
    the density offset. Both χ values can have arbitrary complex phase. -/
theorem flat_well_force_difference (c v : ℂ) {D M : ℝ}
    (hc : ‖c‖ ≤ D) (hn : ‖c + v‖ ≤ D)
    (ha : |normSq (c + v) - 19 ^ 2| ≤ M) (hb : |normSq c - 19 ^ 2| ≤ M) :
    ‖(↑(C19Core.CoarseGraining.calibrationWell (normSq (c + v))) : ℂ) * (c + v) -
        (↑(C19Core.CoarseGraining.calibrationWell (normSq c)) : ℂ) * c‖ ≤
      (3 / 19 ^ 8) * (M + 10 * D ^ 2) * M ^ 4 * ‖v‖ := by
  let s := normSq (c + v) - 19 ^ 2
  let t := normSq c - 19 ^ 2
  have hd : 0 ≤ D := (norm_nonneg c).trans hc
  have hm : 0 ≤ M := (abs_nonneg t).trans hb
  have hst : |s - t| ≤ 2 * D * ‖v‖ := by
    rw [show s - t = normSq (c + v) - normSq c by dsimp only [s, t]; ring]
    exact (density_increment c v).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hc, hn]) (norm_nonneg _))
  have hf : |s ^ 5 - t ^ 5| ≤ (2 * D * ‖v‖) * 5 * M ^ 4 := by
    have hz : max |s| |t| ≤ M := max_le ha hb
    have hp := abs_pow_sub_pow_le (a := s) (b := t) (n := 5)
    norm_num at hp
    exact hp.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hst (by norm_num))
      (pow_le_pow_left₀ ((abs_nonneg s).trans (le_max_left _ _)) hz 4)
      (by positivity) (by positivity))
  have hs : |s ^ 5| ≤ M ^ 5 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 5
  have hsplit :
      (↑(C19Core.CoarseGraining.calibrationWell (normSq (c + v))) : ℂ) * (c + v) -
          (↑(C19Core.CoarseGraining.calibrationWell (normSq c)) : ℂ) * c =
        (((3 / 19 ^ 8 : ℝ) : ℂ)) * ((↑(s ^ 5) : ℂ) * v + (↑(s ^ 5 - t ^ 5) : ℂ) * c) := by
    unfold C19Core.CoarseGraining.calibrationWell
    dsimp only [s, t]
    push_cast
    ring
  rw [hsplit, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 19 ^ 8)]
  calc
    _ ≤ (3 / 19 ^ 8) * (M ^ 5 * ‖v‖ + ((2 * D * ‖v‖) * 5 * M ^ 4) * D) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
        (mul_le_mul hf hc (norm_nonneg _) (by positivity))
    _ = _ := by ring

end
end C19SchrodingerPoisson
