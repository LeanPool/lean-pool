/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LogisticFixedPointInterface.Basic

/-! # Logistic fixed-point interface: attainment

Every tolerance is attained, existence only: wide
width drives the effective parameter and the
multiplier gap to two below any tolerance and the
fixed point below any bound, narrow width drives
the fixed point and multiplier to any tolerance of
sharp. Exact finite arrival is obstructed: the
effective parameter never reaches zero, the fixed
point never reaches one, the multiplier never
reaches two, and sharp values are attained exactly
at zero width. Driven effective-parameter,
fixed-point, and multiplier targets are attained
uniquely inside their true feasible ranges only.
Candidate model only. No added numbers: targets
and tolerance are declared inputs.
-/

namespace LeanPool.LogisticFixedPointInterface

public section

theorem effR_gap {R H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    R - effR R H sigma = R * sigma / (H + sigma) := by
  unfold effR
  have e : H + sigma ≠ 0 := by grind
  grind

theorem xStar_gap {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    sharpFixed R - xStar R H sigma = sigma / (R * H) := by
  rw [xStar_affine hR hH hs]; grind

theorem mult_gap {R H sigma : Rat} :
    multOf R H sigma - sharpMult R = R - effR R H sigma := by
  unfold multOf sharpMult; grind

theorem effR_lt_eps {R H eps : Rat} (hR : 0 < R)
    (hH : 0 < H) (he : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ effR R H sigma < eps := by
  refine ⟨H * R / eps, ?_, ?_⟩
  · rw [le_div_iff_of_pos he]
    have h := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
      (show (0 : Rat) ≤ R by grind)
    grind
  · have hs : (0 : Rat) ≤ H * R / eps := by
      rw [le_div_iff_of_pos he]
      have h := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
        (show (0 : Rat) ≤ R by grind)
      grind
    rw [effR_lt_iff hR hH hs he]
    have e : H * (R - eps) / eps = H * R / eps - H := by
      have e2 : eps ≠ 0 := by grind
      grind
    rw [e]; grind

theorem xStar_lt_bound {R H bound : Rat} (hR : 0 < R)
    (hH : 0 < H) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ xStar R H sigma < bound := by
  obtain ⟨n, hn⟩ := exists_nat_gt (sharpFixed R - bound)
  refine ⟨n * (R * H), ?_, ?_⟩
  · exact Rat.mul_nonneg (nat_cast_nonneg n)
      (by have h := Rat.mul_pos hR hH; grind)
  · have hs : (0 : Rat) ≤ n * (R * H) :=
      Rat.mul_nonneg (nat_cast_nonneg n)
        (by have h := Rat.mul_pos hR hH; grind)
    rw [xStar_affine hR hH hs]
    have hp := Rat.mul_pos hR hH
    have e : n * (R * H) / (R * H) = n := by
      have e2 : R * H ≠ 0 := by grind
      grind
    rw [e]; grind

theorem xStar_gap_lt_eps {R H eps : Rat} (hR : 0 < R)
    (hH : 0 < H) (he : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma
      ∧ sharpFixed R - xStar R H sigma < eps := by
  refine ⟨eps * (R * H) / 2, ?_, ?_⟩
  · rw [le_div_iff_of_pos (by grind : (0 : Rat) < 2)]
    have h1 := Rat.mul_pos hR hH
    have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ eps by grind)
      (show (0 : Rat) ≤ R * H by grind)
    grind
  · have hs : (0 : Rat) ≤ eps * (R * H) / 2 := by
      rw [le_div_iff_of_pos (by grind : (0 : Rat) < 2)]
      have h1 := Rat.mul_pos hR hH
      have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ eps by grind)
        (show (0 : Rat) ≤ R * H by grind)
      grind
    rw [xStar_gap hR hH hs]
    have hp := Rat.mul_pos hR hH
    have e : eps * (R * H) / 2 / (R * H) = eps / 2 := by
      have e2 : R * H ≠ 0 := by grind
      grind
    rw [e]; grind

theorem effR_gap_lt_eps {R H eps : Rat} (hR : 0 < R)
    (hH : 0 < H) (he : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ R - effR R H sigma < eps := by
  by_cases hc : eps < 2 * R
  · refine ⟨recSigmaR R H (R - eps / 2), ?_, ?_⟩
    · exact (recSigmaR_nonneg_iff hR hH (by grind)).mpr
        (by grind)
    · rw [effR_recSigmaR hR hH (by grind : R - eps / 2 ≠ 0)]
      grind
  · exact ⟨0, by grind, by rw [effR_zero hH]; grind⟩

theorem tolerance_attainment {R H eps bound : Rat}
    (hR : 0 < R) (hH : 0 < H) (he : 0 < eps) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ effR R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ absRat (multOf R H sigma - 2) < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ xStar R H sigma < bound)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ sharpFixed R - xStar R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ R - effR R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ multOf R H sigma - sharpMult R < eps) := by
  obtain ⟨s1, hs1, h1⟩ := effR_lt_eps hR hH he
  obtain ⟨s5, hs5, h5⟩ := effR_gap_lt_eps hR hH he
  refine ⟨⟨s1, hs1, h1⟩, ⟨s1, hs1, ?_⟩,
    xStar_lt_bound hR hH, xStar_gap_lt_eps hR hH he,
    ⟨s5, hs5, h5⟩, ⟨s5, hs5, ?_⟩⟩
  · have e : multOf R H s1 - 2 = -effR R H s1 := by
      unfold multOf; grind
    rw [e]
    have hpos := effR_pos hR hH hs1
    rw [absRat_of_nonpos (by grind : -effR R H s1 ≤ 0)]
    grind
  · rw [mult_gap]; exact h5

theorem finite_arrival_obstruction {R H sigma : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R H sigma ≠ 0
      ∧ xStar R H sigma ≠ 1
      ∧ multOf R H sigma ≠ 2
      ∧ (effR R H sigma = R ↔ sigma = 0)
      ∧ (xStar R H sigma = sharpFixed R ↔ sigma = 0)
      ∧ (multOf R H sigma = sharpMult R ↔ sigma = 0)
      ∧ 0 < effR R H sigma
      ∧ xStar R H sigma < 1
      ∧ multOf R H sigma < 2 := by
  have hpos := effR_pos hR hH hs
  refine ⟨by grind, by
      have h := xStar_lt_one hR hH hs; grind, by
      have h := multOf_lt_two hR hH hs; grind,
    ⟨fun h => ?_, fun h => by rw [h, effR_zero hH]⟩,
    ⟨fun h => ?_, fun h => by rw [h, xStar_zero hH]⟩,
    ⟨fun h => ?_, fun h => by rw [h, multOf_zero hH]⟩,
    hpos, xStar_lt_one hR hH hs, multOf_lt_two hR hH hs⟩
  · by_cases hsig : sigma = 0
    · exact hsig
    · have hlt := effR_lt hR hH (show (0 : Rat) < sigma by grind)
      grind
  · by_cases hsig : sigma = 0
    · exact hsig
    · have hlt := xStar_lt_sharp hR hH
        (show (0 : Rat) < sigma by grind)
      grind
  · by_cases hsig : sigma = 0
    · exact hsig
    · have hlt := multOf_gt_sharp hR hH
        (show (0 : Rat) < sigma by grind)
      grind

theorem driven_attainment {R H t x m : Rat}
    (hR : 0 < R) (hH : 0 < H) (ht0 : 0 < t)
    (htR : t ≤ R) (hx0 : 0 < x) (hxsharp : x ≤ sharpFixed R)
    (hm1 : sharpMult R ≤ m) (hm2 : m < 2) :
    (∃ sigma : Rat, (0 ≤ sigma ∧ effR R H sigma = t)
        ∧ ∀ b : Rat, 0 ≤ b → effR R H b = t → b = sigma)
      ∧ (∃ sigma : Rat, (0 ≤ sigma ∧ xStar R H sigma = x)
          ∧ ∀ b : Rat, 0 ≤ b → xStar R H b = x → b = sigma)
      ∧ (∃ sigma : Rat, (0 ≤ sigma ∧ multOf R H sigma = m)
          ∧ ∀ b : Rat, 0 ≤ b → multOf R H b = m → b = sigma)
      ∧ 0 < x ∧ x ≤ sharpFixed R := by
  have hrecR : (0 : Rat) ≤ recSigmaR R H t :=
    (recSigmaR_nonneg_iff hR hH ht0).mpr htR
  have hrecX : (0 : Rat) ≤ recSigmaX R H x :=
    (recSigmaX_nonneg_iff hR hH).mpr hxsharp
  have hrecM : (0 : Rat) ≤ recSigmaMult R H m :=
    (recSigmaMult_nonneg_iff hR hH hm2).mpr hm1
  refine ⟨⟨recSigmaR R H t,
      ⟨hrecR, effR_recSigmaR hR hH (by grind)⟩,
      fun b hb1 hb2 => ?_⟩,
    ⟨recSigmaX R H x,
      ⟨hrecX, xStar_recSigmaX hR hH (by
        have h := sharpFixed_lt_one hR; grind)⟩,
      fun b hb1 hb2 => ?_⟩,
    ⟨recSigmaMult R H m,
      ⟨hrecM, multOf_recSigmaMult hR hH hm2⟩,
      fun b hb1 hb2 => ?_⟩,
    hx0, hxsharp⟩
  · have he : effR R H b = effR R H (recSigmaR R H t) := by
      rw [hb2, effR_recSigmaR hR hH (by grind)]
    exact effR_inj hR hH hb1 hrecR he
  · have he : xStar R H b = xStar R H (recSigmaX R H x) := by
      rw [hb2, xStar_recSigmaX hR hH (by
        have h := sharpFixed_lt_one hR; grind)]
    exact xStar_inj hR hH hb1 hrecX he
  · have he : multOf R H b = multOf R H (recSigmaMult R H m) := by
      rw [hb2, multOf_recSigmaMult hR hH hm2]
    exact multOf_inj hR hH hb1 hrecM he

end

end LeanPool.LogisticFixedPointInterface
