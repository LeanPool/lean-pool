/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.ShortConnector
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Windows
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! The short crossing in the completed hole, at a common transverse height on both faces. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The joined tests of the pasted field give a short walk on the completed layers. -/
theorem upper_refilled_connector_of_joined (Z C γ K CK p : ℝ)
    (hZ : 0 ≤ Z) (hC : 0 < C) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 20) (hK : 0 < K)
    (hCK : 0 < CK) (hp : 0 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (_hL : 2 ≤ L)
      (r h : ℝ) (_hr : 0 < r) (_hh : 0 < h) (_hh' : h ≤ 1 / 2)
      (_hQr : 0 < scaleR μ r t)
      (_hscale : ∀ l : ℝ, 1 ≤ l → l ≤ 2 * r →
        scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
      (_hprofile : ∀ l : ℝ, 1 ≤ l → ∀ w : ℝ,
        profileK μ t l w ≤ CK * (1 + |w| / scaleW μ l t) ^ p * scaleR μ l t)
      (_hWlarge : ∀ l : ℝ, (L : ℝ) ≤ l → 1 ≤ scaleW μ l t)
      (c₂ u ε' : ℝ) (_huLarge : ∀ l : ℝ, (L : ℝ) ≤ l → 1 ≤ u * l)
      (_hε' : 0 ≤ ε') (_hε₁ : ε' ≤ 1)
      (_hLR : (L : ℝ) ≤ r)
      (o : Site) (q : ℕ) (_hd : h * r = (2 : ℝ)^q * L) (old completed : RSample)
      (_htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z),
      let a := (o.1 : ℤ) - (2 : ℤ)^q
      let b := (o.1 : ℤ) + (2 : ℤ)^q
      let field : Config 1 := fun e => if a ≤ layerOf L e ∧ layerOf L e < b
        then primaryField completed e else primaryField old e
      let base := ((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)
      TestsWithError μ t L (o.1 - ⌊r / L⌋₊) (o.1 + ⌊r / L⌋₊) (2 * r) c₂ u ε'
        (fun l x y => C * (Z + Real.log (profileH μ t base r x y)) ^ C *
          chiRatio r r ^ γ * (1 + r / l) ^ γ * scaleR μ l t) field →
      ∀ y : ℝ, |y| ≤ 1 / 8 →
      ∃ w : (latticeGraph 1).Walk (cutSite L a (upperAnchorHeight μ t r L d o a y))
          (cutSite L b (upperAnchorHeight μ t r L d o b y)),
        IsLayeredWalk L a b w ∧
        reducedCost μ t (deriv (slopeCost μ) t) (primaryField completed) w ≤
          B * h ^ (1 / 20 : ℝ) * scaleR μ r t := by
  obtain ⟨B, hB, hUpper⟩ :=
    upper_short_connector_of_joined Z 1 C γ K CK p hZ zero_le_one hC hγ hγ' hK hCK hp
  refine ⟨2 * B, by positivity, ?_⟩
  intro μ t L d hL r h hr hh hh' hQr hscale hprofile hWlarge c₂ u ε' huLarge
    hε' hε₁ hLR o q hd old completed htangent
  dsimp only
  intro hTests y hy
  let a := (o.1 : ℤ) - (2 : ℤ)^q
  let b := (o.1 : ℤ) + (2 : ℤ)^q
  let field : Config 1 := fun e => if a ≤ layerOf L e ∧ layerOf L e < b
    then primaryField completed e else primaryField old e
  let s := ((b : ℝ) - a) * L
  let W := scaleW μ r t
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hW : 1 ≤ W := hWlarge r hLR
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hFloor : ⌊h * r / L⌋₊ = 2 ^ q := by
    rw [hd, mul_div_cancel_right₀ _ hL₀.ne', ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_pow, Nat.floor_natCast]
  have hPow₀ : (0 : ℤ) < 2 ^ q := by positivity
  have hab : a < b := by dsimp [a, b]; omega
  have hFloor' : (2 : ℤ)^q ≤ (⌊r / L⌋₊ : ℤ) := by
    have hh₁ : h ≤ 1 := by linarith
    have hf := Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hr.le hh₁) hL₀.le)
    rw [hFloor] at hf
    exact_mod_cast hf
  have ha : (o.1 : ℤ) - ⌊r / L⌋₊ ≤ a := by dsimp [a]; omega
  have hb : b ≤ (o.1 : ℤ) + ⌊r / L⌋₊ := by dsimp [b]; omega
  have hs : s = 2 * (h * r) := by
    simp only [s, a, b, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    rw [hd]
    ring
  have hsL : (L : ℝ) ≤ s := by
    rw [hs, hd]
    have hpow : 1 ≤ (2 : ℝ)^q := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hpow hL₀.le, hL₀]
  have hsr : s ≤ r := by
    rw [hs]
    nlinarith only [mul_le_mul_of_nonneg_right hh' hr.le]
  have hsRatio : s / r = 2 * h := by rw [hs, ← mul_assoc, mul_div_cancel_right₀ _ hr.ne']
  have hHeight (i : ℤ) :
      |scaledY μ t (siteVertex L d o) r (cutSite L i (upperAnchorHeight μ t r L d o i y))| ≤ 1 := by
    have hR := upper_anchor_rounding μ t r L d o i y
    have ha := abs_add_le
      (lineOffset t 0 (cutSite L i (upperAnchorHeight μ t r L d o i y) - siteVertex L d o) - y * W)
      (y * W)
    rw [sub_add_cancel, abs_mul, abs_of_pos hW₀] at ha
    rw [scaledY, abs_div, abs_of_pos hW₀, div_le_iff₀ hW₀, one_mul]
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2) * W := le_mul_of_one_le_right (by norm_num) hW
    have hmul := mul_le_mul_of_nonneg_right hy hW₀.le
    exact ha.trans (by linarith only [hR, hhalf, hmul, hW])
  obtain ⟨w, hw, hcost⟩ := hUpper μ t L hL r hr hQr hscale hprofile
    o.1 (o.2 * d) c₂ u ε' hε' hε₁ field (by simpa only [Int.cast_natCast] using hTests)
    a b _ _ ha hab hb hsr (hWlarge s hsL) (huLarge s hsL)
    (upper_same_height_displacement μ t r L d o a b y) (hHeight a) (hHeight b)
  have hwEq : kernelCost μ t (primaryField completed) w = kernelCost μ t field w := by
    apply upper_kernelCost_congr
    intro x hx
    symm
    change (if a ≤ layerOf L ⟨x.edge, x.edge_mem⟩ ∧ layerOf L ⟨x.edge, x.edge_mem⟩ < b then _ else
      _) = _
    rw [ite_eq_left (hw.1 x hx).2]
  refine ⟨w, hw, ?_⟩
  rw [← sep_kernelCost_eq_reducedCost μ t _ w htangent, hwEq,
    sep_kernelCost_eq_reducedCost μ t _ w htangent]
  have hp : (s / r) ^ (1 / 20 : ℝ) ≤ 2 * h ^ (1 / 20 : ℝ) := by
    rw [hsRatio, Real.mul_rpow (by norm_num) hh.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh.le _)
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact hcost.trans (by
    calc
      _ ≤ B * (2 * h ^ (1 / 20 : ℝ)) * scaleR μ r t := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB.le) hQr.le
      _ = _ := by ring)

end FPPCurvature
