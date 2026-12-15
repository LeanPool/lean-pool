/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import LeanPool.FPPFluctuations.Lattice.PowWidth.Iteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width decay under a logarithmic delay

Apply the envelope iteration on the last half of the interval. Use a single
mesh size and a common lower bound for the shrink loss on that interval.
The final comparison absorbs the logarithm from the mesh spacing.
-/

public section

namespace FPPLattice

open CurvatureVariance Filter Set

private theorem pow_shrink_log_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun b : ℝ => (Real.log b) ^ σ) atTop atTop :=
  (tendsto_rpow_atTop hσ).comp Real.tendsto_log_atTop

private theorem pow_shrink_exp_div_log_eventually {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    ∀ᶠ b : ℝ in atTop,
      Real.exp ((Real.log b) ^ σ / 8) ≤ η * Real.exp ((Real.log b) ^ σ / 4) / Real.log b := by
  have hsmall := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_atTop hσ).bound (show 0 < (1 / 16 : ℝ) by norm_num))
  have hlarge := (pow_shrink_log_atTop hσ).eventually_ge_atTop (-16 * Real.log η)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  filter_upwards [hsmall, hlarge, hlog] with b hsmall hlarge hlog
  change ‖Real.log (Real.log b)‖ ≤ (1 / 16 : ℝ) * ‖(Real.log b) ^ σ‖ at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlog),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlog) _)] at hsmall
  have hpos : 0 < Real.log b := zero_lt_one.trans_le hlog
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = Real.exp ((Real.log b) ^ σ / 8 + Real.log (Real.log b)) := by
      rw [Real.exp_add, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log η + (Real.log b) ^ σ / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hsmall, hlarge])
    _ = _ := by rw [Real.exp_add, Real.exp_log hη]

private theorem pow_shrink_log_half (b l : ℝ) (hb : 0 < b)
    (hbl : b / 2 ≤ l) (hlog : 2 * Real.log 2 ≤ Real.log b) :
    Real.log b / 2 ≤ Real.log l := by
  have h := Real.log_le_log (half_pos hb) hbl
  rw [Real.log_div hb.ne' (by norm_num)] at h
  linarith only [h, hlog]

private theorem pow_shrink_rpow_half {σ z w : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hz : 0 ≤ z)
    (hzw : z / 2 ≤ w) :
    z ^ σ / 2 ≤ w ^ σ := by
  have hbase := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hσ₁
  rw [Real.rpow_one] at hbase
  calc
    _ ≤ z ^ σ * (1 / 2 : ℝ) ^ σ := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hz _)
    _ = (z / 2) ^ σ := by
      rw [show z / 2 = z * (1 / 2) by ring, Real.mul_rpow hz (by norm_num)]
    _ ≤ _ := Real.rpow_le_rpow (div_nonneg hz (by norm_num)) hzw hσ.le

private theorem pow_shrinkFactor_loss {σ ε η b l : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hη : 0 ≤ η) (hηε : η ≤ ε) (hb : 0 < b) (hbl : b / 2 ≤ l) (hlb : l ≤ b)
    (hlog : 0 ≤ Real.log b) (hlog₂ : 2 * Real.log 2 ≤ Real.log b) :
    η * Real.exp ((Real.log b) ^ σ / 4) / b ≤ ε / powShrinkFactor σ l := by
  have hl : 0 < l := (half_pos hb).trans_le hbl
  have hr := pow_shrink_rpow_half hσ hσ₁ hlog (pow_shrink_log_half b l hb hbl hlog₂)
  have he : Real.exp ((Real.log b) ^ σ / 4) ≤ Real.exp ((Real.log l) ^ σ / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hr])
  have hn : 0 ≤ η * Real.exp ((Real.log b) ^ σ / 4) := mul_nonneg hη (Real.exp_pos _).le
  have hrewrite : ε / powShrinkFactor σ l = ε * Real.exp ((Real.log l) ^ σ / 2) / l := by
    rw [powShrinkFactor, neg_div, Real.exp_neg]
    field_simp [hl.ne', (Real.exp_pos ((Real.log l) ^ σ / 2)).ne']
  rw [hrewrite]
  exact (div_le_div_of_nonneg_left hn hl hlb).trans
    (div_le_div_of_nonneg_right (mul_le_mul hηε he (Real.exp_pos _).le (hη.trans hηε)) hl.le)

private theorem pow_shrink_loss_le_one {σ η b : ℝ} (hσ₁ : σ ≤ 1) (hη : η ≤ 1)
    (hb : 0 < b) (hlog : 1 ≤ Real.log b) :
    η * Real.exp ((Real.log b) ^ σ / 4) / b ≤ 1 := by
  have hr := Real.rpow_le_rpow_of_exponent_le hlog hσ₁
  rw [Real.rpow_one] at hr
  have he := Real.exp_le_exp.mpr (show (Real.log b) ^ σ / 4 ≤ Real.log b by linarith only [hr,
    hlog])
  rw [Real.exp_log hb] at he
  exact (div_le_one hb).mpr ((mul_le_of_le_one_left (Real.exp_pos _).le hη).trans he)

private theorem pow_shrink_grid_count {b z : ℝ} (hz : 1 ≤ z) (hb : 44 * z ≤ b) :
    b / (44 * z) ≤ (b - b / 2) / (10 * z + 1) - 1 := by
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hD : 0 < 10 * z + 1 := by linarith only [hz]
  have hD₁ : 10 * z + 1 ≤ 11 * z := by linarith only [hz]
  have hB : 0 ≤ b / 2 := by linarith only [hb, hz]
  have hquarter : b / (44 * z) = (b / 2) / (11 * z) / 2 := by
    field_simp
    ring
  have hone : 2 ≤ (b / 2) / (11 * z) :=
    (le_div_iff₀ (mul_pos (by norm_num) hzpos)).mpr (by linarith only [hb])
  have hcompare := div_le_div_of_nonneg_left hB hD hD₁
  rw [show b - b / 2 = b / 2 by ring, hquarter]
  linarith only [hone, hcompare]

theorem pow_width_le_doubleExp_of_shrink
    (μ : PtNorm 1) (l₀ σ ε : ℝ) (hl₀ : 1 ≤ l₀) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hε : 0 < ε)
    (hshrink : ∀ᶠ l : ℝ in atTop, ∀ t : Set.Icc (-1 : ℝ) 1,
      ∃ (hl : l₀ ≤ l - 10 * Real.log l),
        powWidth μ t l ≤ (1 - ε / powShrinkFactor σ l) *
          powWidthEnvelope μ t l₀ ⟨l - 10 * Real.log l, hl⟩) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ l : ℝ in atTop, ∀ t : Set.Icc (-1 : ℝ) 1,
        powWidth μ t l ≤ C * Real.exp (-Real.exp (c * (Real.log l) ^ σ)) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 hshrink
  let η := min 1 ε
  have hη : 0 < η := lt_min zero_lt_one hε
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * Real.log 2))
  have hthin := Real.isLittleO_log_id_atTop.bound (show 0 < (1 / 44 : ℝ) by norm_num)
  refine ⟨4, 1 / 8, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * max l₀ A), hlog, hthin,
    pow_shrink_exp_div_log_eventually hσ (div_pos hη (by norm_num : (0 : ℝ) < 44))]
    with b hb hlog hthin hgrowth
  intro t
  have ha : l₀ ≤ b / 2 := by linarith only [hb, le_max_left l₀ A]
  have haA : A ≤ b / 2 := by linarith only [hb, le_max_right l₀ A]
  have hbpos : 0 < b := by linarith only [ha, hl₀]
  have hz : 1 ≤ Real.log b := (le_max_left _ _).trans hlog
  have hz₀ : 0 ≤ Real.log b := zero_le_one.trans hz
  have hz₂ : 2 * Real.log 2 ≤ Real.log b := (le_max_right _ _).trans hlog
  change ‖Real.log b‖ ≤ (1 / 44 : ℝ) * ‖b‖ at hthin
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz₀, abs_of_pos hbpos] at hthin
  have hc : 44 * Real.log b ≤ b := by linarith only [hthin]
  let D := 10 * Real.log b + 1
  let k := η * Real.exp ((Real.log b) ^ σ / 4) / b
  have hD : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hz₀) zero_lt_one
  have hk : 0 < k := div_pos (mul_pos hη (Real.exp_pos _)) hbpos
  have hk₁ : k ≤ 1 := pow_shrink_loss_le_one hσ₁.le (min_le_left _ _) hbpos hz
  have hstep (x : Ici l₀) (hx : b / 2 ≤ (x : ℝ)) (hxb : (x : ℝ) + D ≤ b)
      (hy : l₀ ≤ (x : ℝ) + D) :
      powWidthEnvelope μ t l₀ ⟨(x : ℝ) + D, hy⟩ ≤ Real.exp (-k) * powWidthEnvelope μ t l₀ x := by
    let l := (x : ℝ) + 10 * Real.log b
    have hxl : (x : ℝ) ≤ l := le_add_of_nonneg_right (mul_nonneg (by norm_num) hz₀)
    have hlb : l ≤ b := by dsimp [l, D] at *; linarith only [hxb]
    have hbl := hx.trans hxl
    have hlpos : 0 < l := (half_pos hbpos).trans_le hbl
    have hlogl : Real.log l ≤ Real.log b := Real.log_le_log hlpos hlb
    have hlogl₀ : 0 ≤ Real.log l := Real.log_nonneg (hl₀.trans (ha.trans hbl))
    obtain ⟨hs, hsh⟩ := hA l (haA.trans hbl) t
    have hxs : (x : ℝ) ≤ l - 10 * Real.log l := by dsimp [l]; linarith only [hlogl]
    have hsl : l - 10 * Real.log l ≤ l := sub_le_self _ (mul_nonneg (by norm_num) hlogl₀)
    have hlD : l + 1 ≤ (x : ℝ) + D := by dsimp [l, D]; linarith
    have hloss : k ≤ ε / powShrinkFactor σ l :=
      pow_shrinkFactor_loss hσ hσ₁.le hη.le (min_le_right _ _) hbpos hbl hlb hz₀ hz₂
    have hq : 1 - ε / powShrinkFactor σ l ≤ Real.exp (-k) :=
      (show 1 - ε / powShrinkFactor σ l ≤ -k + 1 by linarith only [hloss]).trans
        (Real.add_one_le_exp _)
    exact pow_widthEnvelope_le_exp_mul_of_shrink μ t l₀
      (x := x) (s := ⟨l - 10 * Real.log l, hs⟩) (l := ⟨l, x.property.trans hxl⟩)
      (y := ⟨(x : ℝ) + D, hy⟩) hxs hsl hlD hk₁ hq hsh
  have hgrid := pow_width_le_of_envelope_grid μ t ha (by linarith only [hbpos]) hD hk.le hstep
  have hcount := mul_le_mul_of_nonneg_left (pow_shrink_grid_count hz hc) hk.le
  change k * (b / (44 * Real.log b)) ≤ k * ((b - b / 2) / D - 1) at hcount
  have hfactor : k * (b / (44 * Real.log b)) =
      (η / 44) * Real.exp ((Real.log b) ^ σ / 4) / Real.log b := by
    dsimp [k]
    field_simp
  rw [hfactor] at hcount
  rw [show (1 / 8 : ℝ) * (Real.log b) ^ σ = (Real.log b) ^ σ / 8 by ring]
  exact hgrid.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hgrowth.trans hcount])) (by norm_num))

end FPPLattice
