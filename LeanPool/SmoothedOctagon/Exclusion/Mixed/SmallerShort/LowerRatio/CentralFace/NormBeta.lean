/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.OuterFace
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.NormBeta.BetaEstimates
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.NormBeta.NormEndpoints
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.NormBeta.PsiSign

/-!
# Smaller-short window, lower ratio, central face: the norm and beta reductions

On the central face
(`x(x + 2) ≥ 6α²`, so `x ≥ √7 - 1 > 41/25` and `α ≤ α_U(x) = (1013x + 676)/2340`), with the
order strip `x + (α - 1)/2 ≤ β ≤ x + (10/13)(α - 1)`:

* both tests are concave quadratics in `u`, with `(F₀)_u ≤ (F₁)_u` (`T ≥ 2`, `w_u ≤ 0`) and
  `(F₁)_u(3/4) = Ψ = Γ_u - cH < 0`, where `H = α′B/(αK) + η′/(αK) + γ′/(αKB)` increases in `B`
  (`α′ > 0`, `γ′ = D₀(D₀ - S³) < 0`), so `Ψ ≤ Ψ(x + (α - 1)/2) < 0`;
  hence both tests decrease in `u ≥ 3/4` (`lrc_F1_ustep`, `lrc_F0_ustep`);
* `(F₀)_u ≥ -1/5` for `u ≤ 19/25` (concave in `β`, two endpoint signs);
* `(r₀)_β ≥ 1/40 + 1/1000` (increasing in `β` by `B³ ≥ 27α²(β - α)`, `18α(x - α) > K`, and in `u`;
  sign `P₀`) and `(r₁)_β ≥ 1/40 + 1/1000` at `u = 19/25`
  (`(r₁)_β = (u - 1)/α + 4uηx/(αK) + 1/B - Q₀/B²` with `Q₀ ≥ 3α/2 ≥ B/2`, sign `P₁`, `P_Q`);
  hence `F₀` decreases in `β` along the ceiling `u_ℓ(x, β)` (`|(u_ℓ)_β| ≤ 15/1992`) and `F₁`
  decreases in `β` at `u = 19/25` (`lrc_F0_bstep`, `lrc_F1_bstep`).

The two-variable signs are bounded termwise on boxes in `(x, α)` (or below the tangent chord `α_U`
of the cap). The tests use the cubic logarithm majorant, whose defect `ε(y) ≤ 1/625` is absorbed
by the `1/1000` slack.

## Main API

* `lrc_F0_uquad`, `lrc_F1_uquad`, `lrc_Psi_neg`, `lrc_F1_ustep`, `lrc_F0_ustep`,
  `lrc_F0u_ge`, `lrc_R2b_ge`, `lrc_R1b_ge`, `lrc_F1_bstep`, `lrc_F0_bstep`.
-/

@[expose] public section

namespace SmoothedOctagon

open Set Real

/-! ### Norm quadratics -/

theorem lrc_F0_uquad (x a b u1 u2 : ℝ) :
    lrcF0 x a b u1 - lrcF0 x a b u2 = (u1 - u2) * (lrcGu x u2 - 7 / 96 * lrcR2u x a b) -
      (u1 - u2) ^ 2 * (1 + x) ^ 6 / (16 * (x * (x + 2)) ^ 2) := by
  simp only [lrcF0, lrcR2, lrcw, lrcEL, lrcG, lrcGu, lrcR2u, lrcwu, lrcE]
  ring

theorem lrc_F1_uquad (x a b u1 u2 : ℝ) :
    lrcF1 x a b u1 - lrcF1 x a b u2 = (u1 - u2) * (lrcGu x u2 - 7 / 96 * (lrcR2u x a b +
      (lrcT x a b - 2) * lrcwu x a b)) - (u1 - u2) ^ 2 * (1 + x) ^ 6 / (16 * (x * (x
        + 2)) ^ 2) := by
  simp only [lrcF1, lrcF0, lrcR2, lrcw, lrcEL, lrcG, lrcGu, lrcR2u, lrcwu, lrcE]
  ring

theorem lrc_Gu_diff (x u u' : ℝ) :
    lrcGu x u - lrcGu x u' = (u' - u) * (2 * (1 + x) ^ 6 / (16 * (x * (x + 2)) ^ 2)) := by
  simp only [lrcGu, lrcE]
  ring

/-- The central domain facts used repeatedly. -/
theorem lrc_dom {x a b : ℝ} (hx : 41 / 25 ≤ x) (hx2 : x ≤ 2) (ha1 : 1 ≤ a) (ha2 : a ≤ 7 / 6)
    (hb0 : x ≤ b) (hb1 : b ≤ x + 10 / 13 * (a - 1)) :
    0 < ssDg x b a ∧ ssDg x b a < (1 + x) ^ 3 ∧ 2 * a * (a + b) ≤ lrcK x a ∧
      lrcK x a ≤ 18 * a * (x - a) := by
  unfold ssDg lrcK
  have h1 : 0 ≤ (b - x) * (x - a) := mul_nonneg (by linarith) (by linarith)
  have h2 : (66 / 25 : ℝ) ^ 3 ≤ (1 + x) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-! ### `Ψ ≤ 0` and the norm steps -/

theorem lrc_Psi_neg {x a b : ℝ} (hx : 41 / 25 ≤ x) (hx2 : x ≤ 2) (ha1 : 1 ≤ a) (ha2 : a ≤ 7 / 6)
    (hb0 : x + (a - 1) / 2 ≤ b) :
    lrcGu x (3 / 4) - 7 / 96 * (lrcR2u x a b + (lrcT x a b - 2) * lrcwu x a b) ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hK : 0 < lrcK x a := by unfold lrcK; positivity
  have hD0 : 0 < lroD0 x a := by unfold lroD0; nlinarith
  have hD1 : lroD0 x a < (1 + x) ^ 3 := by
    have h2 : (66 / 25 : ℝ) ^ 3 ≤ (1 + x) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    unfold lroD0; nlinarith
  have hal : 0 < a ^ 2 - 4 * a * x + 5 * x ^ 2 + 2 * x := by nlinarith [sq_nonneg (a - 2 * x)]
  have hB0 : 0 < a + (x + (a - 1) / 2) := by linarith
  have hB : 0 < a + b := by linarith
  have hmono : lrcR2u x a (x + (a - 1) / 2) + (lrcT x a (x + (a - 1) / 2) - 2) *
      lrcwu x a (x + (a - 1) / 2) ≤ lrcR2u x a b + (lrcT x a b - 2) * lrcwu x a b := by
    rw [lrc_H_sep hx0 ha0 hB0, lrc_H_sep hx0 ha0 hB]
    have hk : 0 < a * lrcK x a := mul_pos ha0 hK
    have h1 : (a ^ 2 - 4 * a * x + 5 * x ^ 2 + 2 * x) * (a + (x + (a - 1) / 2)) / (a * lrcK x a) ≤
        (a ^ 2 - 4 * a * x + 5 * x ^ 2 + 2 * x) * (a + b) / (a * lrcK x a) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hal.le) hk.le
    have h2 : lroD0 x a * (lroD0 x a - (1 + x) ^ 3) / (a * lrcK x a * (a + (x + (a - 1) / 2))) ≤
        lroD0 x a * (lroD0 x a - (1 + x) ^ 3) / (a * lrcK x a * (a + b)) := by
      have hn : lroD0 x a * (lroD0 x a - (1 + x) ^ 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hD0.le (by linarith)
      rw [div_le_div_iff₀ (mul_pos hk hB0) (mul_pos hk hB)]
      have : a * lrcK x a * (a + (x + (a - 1) / 2)) ≤ a * lrcK x a * (a + b) :=
        mul_le_mul_of_nonneg_left (by linarith) hk.le
      exact mul_le_mul_of_nonpos_left this hn
    linarith only [h1, h2]
  have hid := lrcPphi_id hx ha1
  have hP := lrcPphis_pos (t := x - 41 / 25) (s := a - 1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [← lrcPphix_eq] at hP
  have hden : 0 < a * x ^ 2 * (2 * x + 3 * a - 1) * (x + 2) ^ 2 * (x * (x + 2) + a ^ 2) ^ 2 := by
    have : 0 < 2 * x + 3 * a - 1 := by linarith
    positivity
  have hquotient := div_nonneg hP hden.le
  linarith only [hmono, hid, hquotient]

theorem lrc_wu_nonpos {x a b : ℝ} (hx : 0 < x) (h0 : 0 < ssDg x b a) (h1 : ssDg x b a < (1
  + x) ^ 3) :
    lrcwu x a b ≤ 0 := by
  have hK : 0 < lrcK x a := by unfold lrcK; positivity
  have e : lrcwu x a b = ssDg x b a * (ssDg x b a - (1 + x) ^ 3) / lrcK x a ^ 2 := by
    simp only [lrcwu, lrcd, lrcL]; field_simp
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith))
    (by positivity)

theorem lrc_T_ge {x a b : ℝ} (ha : 0 < a) (hab : 0 < a + b) (h : 2 * a * (a + b) ≤ lrcK x a) :
    2 ≤ lrcT x a b := by
  unfold lrcT; rw [le_div_iff₀ (by positivity)]; linarith

/-- `(F₀)_u ≤ (F₁)_u ≤ 0` for `u ≥ 3/4` on the strip. -/
theorem lrc_Fu_nonpos {x a b u : ℝ} (hx : 41 / 25 ≤ x) (hx2 : x ≤ 2) (ha1 : 1 ≤ a) (ha2 : a ≤ 7 / 6)
    (hb0 : x + (a - 1) / 2 ≤ b) (hb1 : b ≤ x + 10 / 13 * (a - 1)) (hu : 3 / 4 ≤ u) :
    lrcGu x u - 7 / 96 * lrcR2u x a b ≤ 0 ∧
      lrcGu x u - 7 / 96 * (lrcR2u x a b + (lrcT x a b - 2) * lrcwu x a b) ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hD0, hD1, hT, -⟩ := lrc_dom hx hx2 ha1 ha2 (by linarith) hb1
  have hP := lrc_Psi_neg hx hx2 ha1 ha2 hb0
  have hG := lrc_Gu_diff x u (3 / 4)
  have hG0 : (3 / 4 - u) * (2 * (1 + x) ^ 6 / (16 * (x * (x + 2)) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hw := lrc_wu_nonpos hx0 hD0 hD1
  have hT2 := lrc_T_ge ha0 (by linarith) hT
  have hproduct := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT2) hw
  constructor
  · linarith only [hP, hG, hG0, hproduct]
  · linarith only [hP, hG, hG0]

theorem lrc_F1_ustep {x a b u1 u2 : ℝ} (hx : 41 / 25 ≤ x) (hx2 : x ≤ 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ 7 / 6) (hb0 : x + (a - 1) / 2 ≤ b) (hb1 : b ≤ x + 10 / 13 * (a - 1))
    (h1 : 3 / 4 ≤ u1) (h12 : u1 ≤ u2) : lrcF1 x a b u2 ≤ lrcF1 x a b u1 := by
  have hq := lrc_F1_uquad x a b u2 u1
  have hF := (lrc_Fu_nonpos hx hx2 ha1 ha2 hb0 hb1 h1).2
  have hquad : 0 ≤ (u2 - u1) ^ 2 * (1 + x) ^ 6 / (16 * (x * (x + 2)) ^ 2) := by positivity
  have hlinear := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h12) hF
  linarith only [hq, hquad, hlinear]

theorem lrc_F0_ustep {x a b u1 u2 : ℝ} (hx : 41 / 25 ≤ x) (hx2 : x ≤ 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ 7 / 6) (hb0 : x + (a - 1) / 2 ≤ b) (hb1 : b ≤ x + 10 / 13 * (a - 1))
    (h1 : 3 / 4 ≤ u1) (h12 : u1 ≤ u2) : lrcF0 x a b u2 ≤ lrcF0 x a b u1 := by
  have hq := lrc_F0_uquad x a b u2 u1
  have hF := (lrc_Fu_nonpos hx hx2 ha1 ha2 hb0 hb1 h1).1
  have hquad : 0 ≤ (u2 - u1) ^ 2 * (1 + x) ^ 6 / (16 * (x * (x + 2)) ^ 2) := by positivity
  have hlinear := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h12) hF
  linarith only [hq, hquad, hlinear]

/-! ### `(F₀)_u ≥ -1/5` -/

/-- The tangent chord `α_U(x) = (1013x + 676)/2340` lies above the cap `√(x(x + 2)/6)`. -/
theorem lrc_aU {x a : ℝ} (hx : 1 ≤ x) (_ha : 0 < a) (hqc : 6 * a ^ 2 ≤ x * (x + 2)) :
    a ≤ (1013 * x + 676) / 2340 := by
  have h1 : a ^ 2 ≤ ((1013 * x + 676) / 2340) ^ 2 := by nlinarith [sq_nonneg (337 * x - 676)]
  have h2 : 0 ≤ (1013 * x + 676) / 2340 := by positivity
  nlinarith [sq_nonneg (a - (1013 * x + 676) / 2340), sq_nonneg (a + (1013 * x + 676) / 2340)]

theorem lrc_F0u_ge {x a b u : ℝ} (hx : 41 / 25 ≤ x) (hx2 : x ≤ 2) (ha1 : 1 ≤ a)
    (haU : a ≤ (1013 * x + 676) / 2340) (hb0 : x + (a - 1) / 2 ≤ b)
    (hb1 : b ≤ x + 10 / 13 * (a - 1)) (hu : u ≤ 19 / 25) :
    -(1 / 5) ≤ lrcGu x u - 7 / 96 * lrcR2u x a b := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hK : lrcK x a ≠ 0 := by unfold lrcK; positivity
  have hG := lrc_Gu_diff x u (19 / 25)
  have hG0 : 0 ≤ (19 / 25 - u) * (2 * (1 + x) ^ 6 / (16 * (x * (x + 2)) ^ 2)) :=
    mul_nonneg (by linarith) (by positivity)
  have hid : ∀ s, (x + 10 / 13 * (a - 1) - (x + (a - 1) / 2)) *
      (lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a s) -
      (x + 10 / 13 * (a - 1) - s) * (lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a (x + (a - 1) / 2)) -
      (s - (x + (a - 1) / 2)) * (lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a (x + 10 / 13 * (a - 1))) =
      7 / 12 * (x - a) ^ 2 / lrcK x a ^ 2 * (s - (x + (a - 1) / 2)) *
        (x + 10 / 13 * (a - 1) - s) * (x + 10 / 13 * (a - 1) - (x + (a - 1) / 2)) := by
    intro s
    have affine (s : ℝ) : lrcd x a s =
        (a ^ 2 + 1 + 2 * x) / lrcK x a + lrcdb x a * s := by
      unfold lrcd lrcdb ssDg
      field_simp [hK]
      ring
    have curvature : 7 / 12 * (x - a) ^ 2 / lrcK x a ^ 2 = 7 / 48 * lrcdb x a ^ 2 := by
      unfold lrcdb
      field_simp [hK]
      ring
    rw [curvature]
    generalize x + (a - 1) / 2 = left
    generalize x + 10 / 13 * (a - 1) = right
    simp only [lrcR2u, lrcwu, affine, add_div]
    generalize lrcGu x (19 / 25) = G
    generalize lrcL x a = L
    generalize (a ^ 2 + 1 + 2 * x) / lrcK x a = offset
    generalize lrcdb x a = slope
    ring
  have hm := lr_conc3 (f := fun s => lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a s) hb0 hb1
    (by positivity) hid
  have hs0 : 0 ≤ (1013 * x + 676) / 2340 - a := by linarith
  have hs1 : (1013 * x + 676) / 2340 - a ≤ 31 / 200 := by linarith
  have hden : 0 < a * x ^ 2 * (x + 2) ^ 2 * (x * (x + 2) + a ^ 2) ^ 2 := by positivity
  have e1 : -(1 / 5) ≤ lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a (x + (a - 1) / 2) := by
    have hP := lrcPu0s_pos (t := x - 41 / 25) (s := (1013 * x + 676) / 2340 - a) (by linarith)
      (by linarith) hs0 hs1
    rw [← lrcPu0x_eq] at hP
    have hIdentity := lrcPu0_id hx ha1
    have hquotient : 0 ≤ lrcPu0x x a / (a * x ^ 2 * (x + 2) ^ 2 * (x * (x + 2) + a ^ 2) ^ 2) :=
      div_nonneg hP hden.le
    linarith only [hIdentity, hquotient]
  have e2 : -(1 / 5) ≤ lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a (x + 10 / 13 * (a - 1)) := by
    have hP := lrcPu1s_pos (t := x - 41 / 25) (s := (1013 * x + 676) / 2340 - a) (by linarith)
      (by linarith) hs0 hs1
    rw [← lrcPu1x_eq] at hP
    have hIdentity := lrcPu1_id hx ha1
    have hquotient : 0 ≤ lrcPu1x x a / (a * x ^ 2 * (x + 2) ^ 2 * (x * (x + 2) + a ^ 2) ^ 2) :=
      div_nonneg hP hden.le
    linarith only [hIdentity, hquotient]
  linarith only [le_trans (le_min e1 e2) hm, hG, hG0]

end SmoothedOctagon
