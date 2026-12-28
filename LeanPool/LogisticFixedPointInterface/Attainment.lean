/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LogisticFixedPointInterface.Basic
import LeanPool.ColdFrontMeasured.Attenuation

/-! # Logistic fixed-point interface: attainment

Every tolerance is attained, existence only: wide
width drives the effective parameter and the
multiplier gap to two below any tolerance and the
fixed point below any bound. Zero width realizes the sharp values, so
it satisfies every positive tolerance around them. At finite width, the
effective parameter never reaches zero, the fixed
point never reaches one, the multiplier never
reaches two, and sharp values are attained exactly
at zero width. Jointly feasible effective-parameter, fixed-point, and
multiplier targets with a strictly positive fixed-point target each
have a unique nonnegative width. The parameter attainment is a rescaling
of `LeanPool.ColdFrontMeasured.attenuation_degeneracy`.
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
  have hwidth : (0 : Rat) ≤ H * R / eps := by
    rw [le_div_iff_of_pos he]
    simpa [Rat.zero_mul] using Rat.mul_nonneg (Rat.le_of_lt hH) (Rat.le_of_lt hR)
  refine ⟨H * R / eps, hwidth, ?_⟩
  rw [effR_lt_iff hH hwidth he]
  have hsplit : H * (R - eps) / eps = H * R / eps - H := by
    have heps : eps ≠ 0 := by grind
    grind
  rw [hsplit]
  grind

theorem xStar_lt_bound {R H bound : Rat} (hR : 0 < R)
    (hH : 0 < H) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ xStar R H sigma < bound := by
  obtain ⟨n, hn⟩ := exists_nat_gt (sharpFixed R - bound)
  have hproduct := Rat.mul_pos hR hH
  have hwidth : (0 : Rat) ≤ n * (R * H) :=
    Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt hproduct)
  refine ⟨n * (R * H), hwidth, ?_⟩
  rw [xStar_affine hR hH hwidth]
  have hcancel : n * (R * H) / (R * H) = n := by grind
  rw [hcancel]
  grind

theorem xStar_gap_lt_eps {R H eps : Rat} (hH : 0 < H) (he : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ sharpFixed R - xStar R H sigma < eps := by
  exact ⟨0, by decide, by rw [xStar_zero hH]; grind⟩

theorem effR_gap_lt_eps {R H eps : Rat} (hH : 0 < H) (he : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ R - effR R H sigma < eps := by
  exact ⟨0, by decide, by rw [effR_zero hH]; grind⟩

theorem tolerance_attainment {R H eps bound : Rat}
    (hR : 0 < R) (hH : 0 < H) (he : 0 < eps) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ effR R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ Rat.abs (multOf R H sigma - 2) < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ xStar R H sigma < bound)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ sharpFixed R - xStar R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ R - effR R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ multOf R H sigma - sharpMult R < eps) := by
  obtain ⟨s1, hs1, h1⟩ := effR_lt_eps hR hH he
  obtain ⟨s5, hs5, h5⟩ := effR_gap_lt_eps hH he
  refine ⟨⟨s1, hs1, h1⟩, ⟨s1, hs1, ?_⟩,
    xStar_lt_bound hR hH, xStar_gap_lt_eps hH he,
    ⟨s5, hs5, h5⟩, ⟨s5, hs5, ?_⟩⟩
  · have e : multOf R H s1 - 2 = -effR R H s1 := by
      unfold multOf; grind
    rw [e]
    have hpos := effR_pos hR hH hs1
    rw [Rat.abs_of_nonpos (by grind : -effR R H s1 ≤ 0)]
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

private theorem bounce_three : ColdFrontMeasured.bounceOf 3 = 1 / 2 := by
  unfold ColdFrontMeasured.bounceOf
  grind

private theorem effR_eq_attenuation {R H sigma : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R H sigma = (2 * R) * ColdFrontMeasured.rEff 3 (sigma / H) := by
  have hHne : H ≠ 0 := by grind
  have hwidth : H + sigma ≠ 0 := by grind
  unfold effR ColdFrontMeasured.rEff ColdFrontMeasured.atten
  rw [bounce_three]
  grind

/-- Rescale the pooled attenuation parameter from load to width and from
sharp bounce `1 / 2` to the sharp parameter `R`. -/
private theorem effR_attained {R H t : Rat} (hR : 0 < R) (hH : 0 < H) (ht : 0 < t)
    (htR : t ≤ R) : ∃ sigma : Rat, (0 ≤ sigma ∧ effR R H sigma = t) ∧
      ∀ b : Rat, 0 ≤ b → effR R H b = t → b = sigma := by
  have hscale : 0 < 2 * R := by grind
  have htarget : 0 < t / (2 * R) := div_pos_of_pos ht hscale
  have hbound : t / (2 * R) ≤ ColdFrontMeasured.bounceOf 3 := by
    rw [div_le_iff_of_pos hscale, bounce_three]
    grind
  obtain ⟨load, hload, hread, hunique⟩ :=
    ColdFrontMeasured.attenuation_degeneracy (by decide : (1 : Rat) < 3) htarget hbound
  have hwidth : 0 ≤ H * load := Rat.mul_nonneg (Rat.le_of_lt hH) hload
  refine ⟨H * load, ⟨hwidth, ?_⟩, ?_⟩
  · have hratio : H * load / H = load := by grind
    rw [effR_eq_attenuation hH hwidth, hratio, hread]
    grind
  · intro b hb hbRead
    have hbLoad : 0 ≤ b / H := by
      rw [le_div_iff_of_pos hH]
      simpa using hb
    rw [effR_eq_attenuation hH hb] at hbRead
    have hbBounce : ColdFrontMeasured.rEff 3 (b / H) = t / (2 * R) := by grind
    have hratio := hunique (b / H) hbLoad hbBounce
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
  have hxWidth : 0 ≤ recSigmaX R H x := (recSigmaX_nonneg_iff hR hH).mpr hxsharp
  have hxLess : x < 1 := by have h := sharpFixed_lt_one hR; grind
  have hxValue : xStar R H (recSigmaX R H x) = x := xStar_recSigmaX hR hH hxLess
  obtain ⟨xWidth, hxWidthData, hxUnique⟩ :=
    effR_attained hR hH (effR_pos hR hH hxWidth) (effR_le hR hH hxWidth)
  obtain ⟨mWidth, hmWidthData, hmUnique⟩ :=
    effR_attained hR hH (t := 2 - m) (by grind) (by unfold sharpMult at hm1; grind)
  refine ⟨effR_attained hR hH ht0 htR, ⟨xWidth, ⟨hxWidthData.1, ?_⟩, ?_⟩,
    ⟨mWidth, ⟨hmWidthData.1, ?_⟩, ?_⟩, hx0, hxsharp⟩
  · rwa [xStar_eq, hxWidthData.2, ← xStar_eq]
  · intro b hb hread
    apply hxUnique b hb
    calc
      effR R H b = rOfX (xStar R H b) := (rOfX_xStar hR hH hb).symm
      _ = rOfX x := congrArg rOfX hread
      _ = rOfX (xStar R H (recSigmaX R H x)) := congrArg rOfX hxValue.symm
      _ = _ := rOfX_xStar hR hH hxWidth
  · unfold multOf
    rw [hmWidthData.2]
    grind
  · intro b hb hread
    apply hmUnique b hb
    rw [← rOfMult_multOf, hread]
    rfl

end

end LeanPool.LogisticFixedPointInterface
