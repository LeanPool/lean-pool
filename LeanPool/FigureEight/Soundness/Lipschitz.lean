/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Lipschitz

(section `Lip` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate

namespace Fig8

/-- The pair force `d / ‖d‖³` written through the inversion `u = (conj d)⁻¹`. -/
lemma force_eq (d : ℂ) (hd : d ≠ 0) :
    d / ((‖d‖ ^ 3 : ℝ) : ℂ) = (conj d)⁻¹ * ((‖(conj d)⁻¹‖ : ℝ) : ℂ) := by
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hn' : ((‖d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [norm_inv, Complex.norm_conj, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

lemma inv_conj_sub (d e : ℂ) (hd : d ≠ 0) (he : e ≠ 0) :
    ‖(conj d)⁻¹ - (conj e)⁻¹‖ = ‖d - e‖ / (‖d‖ * ‖e‖) := by
  have hc : conj d ≠ 0 := by simpa using hd
  have hc' : conj e ≠ 0 := by simpa using he
  rw [inv_sub_inv hc hc', norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, ← map_sub,
    Complex.norm_conj, norm_sub_rev]

lemma force_lip {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ρ ≤ ‖d‖) (he : ρ ≤ ‖e‖) :
    ‖d / ((‖d‖ ^ 3 : ℝ) : ℂ) - e / ((‖e‖ ^ 3 : ℝ) : ℂ)‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  have hd0 : d ≠ 0 := by intro h; rw [h, norm_zero] at hd; linarith
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he; linarith
  rw [force_eq d hd0, force_eq e he0]
  set u := (conj d)⁻¹
  set w := (conj e)⁻¹
  have hu : ‖u‖ = ‖d‖⁻¹ := by simp [u]
  have hw : ‖w‖ = ‖e‖⁻¹ := by simp [w]
  have hdu : ‖u - w‖ = ‖d - e‖ / (‖d‖ * ‖e‖) := inv_conj_sub d e hd0 he0
  have key : u * ((‖u‖ : ℝ) : ℂ) - w * ((‖w‖ : ℝ) : ℂ)
      = (u - w) * ((‖u‖ : ℝ) : ℂ) + w * (((‖u‖ - ‖w‖ : ℝ)) : ℂ) := by push_cast; ring
  rw [key]
  have hnd : 0 < ‖d‖ := by linarith
  have hne : 0 < ‖e‖ := by linarith
  have hb1 : ‖u‖ ≤ 1 / ρ := by rw [hu, one_div]; exact inv_anti₀ hρ hd
  have hb2 : ‖w‖ ≤ 1 / ρ := by rw [hw, one_div]; exact inv_anti₀ hρ he
  have htri : |‖u‖ - ‖w‖| ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
  have hde : ‖d - e‖ / (‖d‖ * ‖e‖) ≤ ‖d - e‖ / (ρ * ρ) := by
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    exact mul_le_mul hd he hρ.le hnd.le
  calc ‖(u - w) * ((‖u‖ : ℝ) : ℂ) + w * (((‖u‖ - ‖w‖ : ℝ)) : ℂ)‖
      ≤ ‖u - w‖ * ‖u‖ + ‖w‖ * |‖u‖ - ‖w‖| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_norm]
    _ ≤ ‖u - w‖ * (1 / ρ) + (1 / ρ) * ‖u - w‖ := by
        gcongr
    _ = 2 / ρ * ‖u - w‖ := by ring
    _ ≤ 2 / ρ * (‖d - e‖ / (ρ * ρ)) := by rw [hdu]; gcongr
    _ = 2 / ρ ^ 3 * ‖d - e‖ := by field_simp

end Fig8
