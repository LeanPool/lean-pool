/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Edge
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
For the function `g D x = x * Q D x`, an increasing secant has slope
at most that of any adjacent secant on its left. We compare derivatives
at the two points supplied by the mean value theorem.
-/

@[expose] public section


noncomputable section
namespace SixthSombor

private def bracket (D x : ℝ) : ℝ :=
  let r := Real.sqrt (x ^ 2 + D ^ 2)
  1 - 4 * (x ^ 2 / (D ^ 2 - x ^ 2)) - 4 * (x ^ 2 / (r * (Real.sqrt 2 + 2 * r)))

private theorem bracket_antitone {x y D : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < D) :
    bracket D y ≤ bracket D x := by
  let r := Real.sqrt (x ^ 2 + D ^ 2)
  let t := Real.sqrt (y ^ 2 + D ^ 2)
  have hy₀ := hx.trans_lt hxy
  have hd := hy₀.trans hy
  have hxy₂ := pow_le_pow_left₀ hx hxy.le 2
  have hdy₂ : y ^ 2 < D ^ 2 := pow_lt_pow_left₀ hy hy₀.le (by decide)
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  have hrt : r ≤ t := Real.sqrt_le_sqrt (add_le_add_left hxy₂ _)
  have h₁ : x ^ 2 / (D ^ 2 - x ^ 2) ≤ y ^ 2 / (D ^ 2 - y ^ 2) :=
    div_le_div₀ (sq_nonneg _) hxy₂ (sub_pos.mpr hdy₂) (sub_le_sub_left hxy₂ _)
  have h₂ : x ^ 2 / (r * (Real.sqrt 2 + 2 * r)) ≤ y ^ 2 / (t * (Real.sqrt 2 + 2 * t)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
    have hr₂ : x ^ 2 = r ^ 2 - D ^ 2 := by
      unfold r
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_right]
    have ht₂ : y ^ 2 = t ^ 2 - D ^ 2 := by
      unfold t
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_right]
    rw [hr₂, ht₂]
    convert mul_nonneg (sub_nonneg.mpr hrt)
      (show 0 ≤ Real.sqrt 2 * (r*t + D ^ 2) + 2 * D ^ 2 * (r + t) from by positivity) using 1
    ring
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) _)
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4))

private theorem deriv_g_at {x D : ℝ} (hx : 0 < x) (hxD : x < D) :
    HasDerivAt (g D) (Q D x * bracket D x) x := by
  have hs : x ^ 2 + D ^ 2 ≠ 0 := by positivity
  have hd : Real.sqrt 2 + 2 * Real.sqrt (x ^ 2 + D ^ 2) ≠ 0 := by positivity
  have he : x ^ 2 < D ^ 2 := pow_lt_pow_left₀ hxD hx.le (by decide)
  have hp := (hasDerivAt_id' x).pow 2
  have hr := ((hp.add_const (D ^ 2)).sqrt hs).const_mul 2
  have hf := ((hp.sub_const (D ^ 2)).div (hr.const_add (Real.sqrt 2)) hd).pow 2
  apply ((hasDerivAt_id' x).mul hf).congr_deriv
  unfold bracket Q F
  norm_num only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hsqrt : Real.sqrt (x ^ 2 + D ^ 2) ≠ 0 := by positivity
  have hne := (sub_pos.mpr he).ne'
  field_simp
  ring

private theorem g_continuous (D : ℝ) : Continuous (g D) := by
  unfold g Q F
  exact continuous_id.mul ((((continuous_id.pow 2).sub continuous_const).div
    (continuous_const.add (continuous_const.mul
      (((continuous_id.pow 2).add continuous_const).sqrt))) (fun x => by
        change Real.sqrt 2 + 2 * Real.sqrt (x ^ 2 + D ^ 2) ≠ 0
        positivity)).pow 2)

/-- An increasing right secant bounds the left secant's slope from below. -/
theorem slopes {x y z D : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ D)
    (hup : g D y < g D z) :
    (g D z - g D y) * (y - x) ≤ (g D y - g D x) * (z - y) := by
  let d := fun v => Q D v * bracket D v
  have hy₀ := hx.trans_lt hxy
  have hyD := hyz.trans_le hz
  obtain ⟨a, ha, hea⟩ := exists_hasDerivAt_eq_slope (g D) d hxy (g_continuous D).continuousOn
    (fun _ hu => deriv_g_at (hx.trans_lt hu.1) (hu.2.trans hyD))
  obtain ⟨b, hb, heb⟩ := exists_hasDerivAt_eq_slope (g D) d hyz (g_continuous D).continuousOn
    (fun _ hu => deriv_g_at (hy₀.trans hu.1) (hu.2.trans_le hz))
  have ha₀ := hx.trans_lt ha.1
  have hab := ha.2.trans hb.1
  have hbD := hb.2.trans_le hz
  have hbpos : 0 < d b := heb.symm ▸ div_pos (sub_pos.mpr hup) (sub_pos.mpr hyz)
  have hB := pos_of_mul_pos_right hbpos (show 0 ≤ Q D b from sq_nonneg _)
  have hcomp : d b ≤ d a :=
    mul_le_mul (Q_strict ha₀.le hab hbD.le).le (bracket_antitone ha₀.le hab hbD)
      hB.le (show 0 ≤ Q D a from sq_nonneg _)
  rw [hea, heb] at hcomp
  exact (div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)).mp hcomp

end SixthSombor
