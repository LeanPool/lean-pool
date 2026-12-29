/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Cutoff

/-! # The sign change is a growing-mode threshold -/
@[expose] public section
namespace C19Jeans

open C19Core.CoarseGraining
noncomputable section

theorem chi_radial_nonnegative {b : ℝ} (hb : Background b) : 0 ≤ chiRadial b := by
  unfold chiRadial wellSlope
  positivity [hb.positive]

theorem chi_spatial_positive {b k : ℝ} (hb : Background b) (hk : 0 < k) :
    0 < chiSpatial b k := by
  unfold chiSpatial gamma
  positivity [occupation_pos hb.belowVacuum]

theorem matter_spatial_positive {b k : ℝ} (hb : Background b) (hk : 0 < k) :
    0 < matterSpatial b k := by
  unfold matterSpatial gamma
  positivity [hb.positive]

theorem carrier_cos_lower {b : ℝ} (hb : Background b) : 1/2 ≤ carrierCos b :=
  carrier_real hb

theorem radial_minor_difference (b k d : ℝ) :
    radialMinor b k d = cutoffPolynomial b k +
      d*(carrierCos b*(chiSpatial b k+chiRadial b)+matterSpatial b k+2*occupation b) +
      carrierCos b*d^2 := by
  rw [← radial_minor_static]
  unfold radialMinor radialDiagonal
  ring

theorem phase_minor_difference (b k d : ℝ) :
    phaseMinor b k d = 2*gamma*b*k^2 +
      d*(carrierCos b*chiSpatial b k+matterSpatial b k) + carrierCos b*d^2 := by
  rw [← phase_minor_static]
  unfold phaseMinor phaseDiagonal
  ring

theorem active_phase_minor {b k d : ℝ} (hb : Background b) (hk : 0 < k) (hd : 0 ≤ d) :
    0 < phaseMinor b k d := by
  have hr : 0 < carrierCos b := by linarith [carrier_cos_lower hb]
  rw [phase_minor_difference]
  unfold gamma
  positivity [hb.positive, chi_spatial_positive hb hk, matter_spatial_positive hb hk]

theorem radial_minor_lower {b k d : ℝ} (hb : Background b) (hk : 0 < k) (hd : 0 ≤ d) :
    cutoffPolynomial b k + (1/2)*d^2 ≤ radialMinor b k d := by
  have hr : 0 < carrierCos b := by linarith [carrier_cos_lower hb]
  have hc : 0 ≤ chiRadial b := chi_radial_nonnegative hb
  have hx : 0 < matterSpatial b k := matter_spatial_positive hb hk
  have hz : 0 < chiSpatial b k := chi_spatial_positive hb hk
  have ho : 0 < occupation b := occupation_pos hb.belowVacuum
  have h₁ : 0 ≤ d*(carrierCos b*(chiSpatial b k+chiRadial b)+matterSpatial b k+2*occupation b) := by
    positivity
  have h₂ := mul_le_mul_of_nonneg_right (carrier_cos_lower hb) (sq_nonneg d)
  rw [radial_minor_difference]
  linarith

theorem time_term_nonnegative {b k d : ℝ} (hb : Background b) (hk : 0 < k) (hd : 0 ≤ d) :
    0 ≤ carrierSinSq b * d * (4/timeStep^2+d) * radialDiagonal b k d * phaseDiagonal b k d := by
  have hsin : 0 ≤ carrierSinSq b := by rw [← carrier_im_sq hb]; positivity
  have hc := chi_radial_nonnegative hb
  have hs := chi_spatial_positive hb hk
  unfold radialDiagonal phaseDiagonal
  positivity

theorem no_positive_root {b k d : ℝ} (hb : Background b) (hk : 0 < k)
    (hd : 0 < d) (hp : 0 ≤ cutoffPolynomial b k) : 0 < determinant b k d := by
  have hr := radial_minor_lower hb hk hd.le
  have h₀ : 0 < radialMinor b k d := by nlinarith [sq_pos_of_pos hd]
  have h₁ := mul_pos h₀ (active_phase_minor hb hk hd.le)
  unfold determinant
  linarith [time_term_nonnegative hb hk hd.le]

/-- The bare action selects the sign of the growing density branch by this
polynomial. The reverse direction excludes a positive real temporal parameter. -/
theorem positive_root_iff {b k : ℝ} (hb : Background b) (hk : 0 < k) :
    (∃ d : ℝ, 0 < d ∧ determinant b k d = 0) ↔ cutoffPolynomial b k < 0 := by
  constructor
  · rintro ⟨d, hd, hdet⟩
    by_contra! hp
    exact (no_positive_root hb hk hd hp).ne' hdet
  · intro hp
    let a := 2-cutoffPolynomial b k
    have hpos : 0 < a := by dsimp [a]; linarith
    have hpoly : 0 < cutoffPolynomial b k+a^2/2 := by
      dsimp [a]
      nlinarith [sq_nonneg (cutoffPolynomial b k)]
    have hrad : 0 ≤ radialMinor b k a := by
      have h := radial_minor_lower hb hk hpos.le
      linarith
    have hin : 0 ≤ determinant b k a := by
      unfold determinant
      exact add_nonneg (mul_nonneg hrad (active_phase_minor hb hk hpos.le).le)
        (time_term_nonnegative hb hk hpos.le)
    have hbase : determinant b k 0 < 0 := by
      rw [determinant_static]
      apply mul_neg_of_neg_of_pos hp
      unfold gamma
      positivity [hb.positive]
    obtain ⟨d, hd, hdet⟩ := determinant_root hpos.le hbase.le hin
    refine ⟨d, lt_of_le_of_ne hd.1 ?_, hdet⟩
    rintro rfl
    exact hbase.ne hdet

theorem unstable_below_unique_cutoff {b : ℝ} (hb : Background b) (hs : wellSlope b < 1) :
    ∃ kJ : ℝ, 0 < kJ ∧ cutoffPolynomial b kJ = 0 ∧
      ∀ k : ℝ, 0 < k → ((∃ d : ℝ, 0 < d ∧ determinant b k d = 0) ↔ k < kJ) := by
  obtain ⟨kJ, ⟨hJ, hzero⟩, _⟩ := cutoff_exists_unique hb hs
  refine ⟨kJ, hJ, hzero, ?_⟩
  intro k hk
  rw [positive_root_iff hb hk]
  let a := 2*gamma*b
  let l := cutoffLinear b
  let c := 4*occupation b*b*(wellSlope b-1)
  have ha : 0 < a := by dsimp [a, gamma]; positivity [hb.positive]
  have hc : c < 0 := by
    unfold c
    exact mul_neg_of_pos_of_neg (by positivity [occupation_pos hb.belowVacuum, hb.positive])
      (by linarith)
  change a*kJ^2+l*kJ+c = 0 at hzero
  have he : kJ*(a*kJ+l) = -c := by linear_combination hzero
  have hal : 0 < a*kJ+l := by
    apply pos_of_mul_pos_left _ hJ.le
    rw [mul_comm, he]
    exact neg_pos.mpr hc
  have hpos : 0 < a*(k+kJ)+l := by nlinarith [mul_pos ha hk]
  have hf : cutoffPolynomial b k = (k-kJ)*(a*(k+kJ)+l) := by
    change a*k^2+l*k+c = _
    linear_combination hzero
  rw [hf]
  constructor
  · intro h
    by_contra! hle
    exact (mul_nonneg (sub_nonneg.mpr hle) hpos.le).not_gt h
  · intro h
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hpos

end
end C19Jeans
