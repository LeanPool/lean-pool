/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-scale interpolation and uniform subdiffusivity

The envelope interpolates between the bound at the largest length and the
square-root bound at each shorter length. Strict convexity gives a uniform
lower bound on second differences at any fixed positive displacement, forcing
the scale and then its envelope to be subdiffusive.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem scScale_rpow_split {x ρ : ℝ} (hx : 0 < x) :
    x = x ^ (1 - 2 * ρ) * x ^ (2 * ρ) := by
  rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

private theorem scScale_sqrt_rpow {x q : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ q = x ^ (q / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

private theorem scScale_unit_sqrt (μ : PtNorm 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 4 → ∀ m : ℝ, 1 ≤ m →
      scaleR μ m t ≤ C * Real.sqrt m := by
  obtain ⟨_, C, _, hC, hrough⟩ := scaleRA_rough μ
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro t ht m hm
  have hh := (hrough t ht 1 m le_rfl (zero_lt_one.trans_le hm)).2
  rw [scaleRA_one, one_pow, one_mul] at hh
  have hm' : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm
  calc
    scaleR μ m t ≤ C * (1 + Real.sqrt m) := hh
    _ ≤ C * (Real.sqrt m + Real.sqrt m) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hm' _) hC.le
    _ = _ := by ring

theorem envelopeB_le_single (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 4 → ∀ s : ℝ, 1 ≤ s →
      scaleR μ s t ≤ envelopeB μ ρ 1 s t ∧
        envelopeB μ ρ 1 s t ≤ C * s ^ ρ * scaleR μ s t ^ (1 - 2 * ρ) := by
  obtain ⟨C, hC, hbound⟩ := scScale_unit_sqrt μ
  refine ⟨C ^ (2 * ρ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro t ht s hs
  have hs₀ := zero_lt_one.trans_le hs
  constructor
  · simpa only [scaleRA_one] using scaleRA_le_envelopeB μ hρ zero_lt_one hs t
  · apply envelopeB_le_of_forall μ hs t
    intro m hm hms
    have hm₀ := zero_lt_one.trans_le hm
    have hR := (scaleR_spec μ hm₀ t).1
    have hmono := (scaleRA_time μ zero_lt_one hm₀
      ((le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hms)) t).1
    rw [div_mul_cancel₀ _ hm₀.ne', scaleRA_one, scaleRA_one] at hmono
    have hq : 0 ≤ 1 - 2 * ρ := by linarith only [hρ']
    have hq' : 0 ≤ 2 * ρ := mul_nonneg (by norm_num) hρ.le
    have hw := Real.rpow_nonneg (div_nonneg hs₀.le hm₀.le) ρ
    have hpow : (s / m) ^ ρ * Real.sqrt m ^ (2 * ρ) = s ^ ρ := by
      rw [scScale_sqrt_rpow hm₀.le, show 2 * ρ / 2 = ρ by ring,
        ← Real.mul_rpow (div_nonneg hs₀.le hm₀.le) hm₀.le, div_mul_cancel₀ _ hm₀.ne']
    rw [scaleRA_one]
    calc
      (s / m) ^ ρ * scaleR μ m t =
          (s / m) ^ ρ * (scaleR μ m t ^ (1 - 2 * ρ) * scaleR μ m t ^ (2 * ρ)) :=
        congrArg ((s / m) ^ ρ * ·) (scScale_rpow_split hR)
      _ ≤ (s / m) ^ ρ * (scaleR μ s t ^ (1 - 2 * ρ) * (C * Real.sqrt m) ^ (2 * ρ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.rpow_le_rpow hR.le hmono hq)
            (Real.rpow_le_rpow hR.le (hbound t ht m hm) hq')
            (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (hR.le.trans hmono) _)) hw
      _ = C ^ (2 * ρ) * ((s / m) ^ ρ * Real.sqrt m ^ (2 * ρ)) * scaleR μ s t ^ (1 - 2 * ρ) := by
        rw [Real.mul_rpow hC.le (Real.sqrt_nonneg _)]
        ring
      _ = _ := by rw [hpow]

private theorem scScale_sq_le_of_strictConvex (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ t : ℝ, |t| ≤ 4 →
      scaleR μ s t ^ 2 ≤ δ * s := by
  obtain ⟨C, hC, hbound⟩ := scScale_unit_sqrt μ
  obtain ⟨c, hc, hδlow⟩ := exists_le_secondDiff_of_strictConvex μ hS 4 δ hδ
  let L := C / c + 1
  have hL : 0 < L := add_pos (div_pos hC hc) zero_lt_one
  refine ⟨max 1 (L ^ 2), le_max_left _ _, ?_⟩
  intro s hs t ht
  have hs₁ := (le_max_left 1 (L ^ 2)).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hL' := Real.sqrt_le_sqrt ((le_max_right 1 (L ^ 2)).trans hs)
  rw [Real.sqrt_sq hL.le] at hL'
  have hlt : C < c * Real.sqrt s := by
    have h := mul_le_mul_of_nonneg_left hL' hc.le
    have hval : c * L = C + c := by dsimp [L]; field_simp [hc.ne']
    linarith only [h, hval, hc]
  obtain ⟨_, heq⟩ := scaleR_spec μ hs₀ t
  have hdiff : secondDiff μ t (scaleR μ s t ^ 2 / s) < c := by
    have hsmall := mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.2 hs₀)
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hs₀.le] at hsmall
    have hR := (hbound t ht s hs₁).trans_lt hsmall
    apply lt_of_mul_lt_mul_left _ hs₀.le
    rwa [heq, mul_comm s c]
  apply (div_le_iff₀ hs₀).1
  by_contra! h
  have hmono := secondDiff_monotoneOn μ t hδ.le
    (div_nonneg (sq_nonneg _) hs₀.le) h.le
  exact hdiff.not_ge ((hδlow t ht).trans hmono)

theorem envelopeB_le_mul_sqrt (μ : PtNorm 1) (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ t : ℝ, |t| ≤ 4 →
      scaleR μ s t ^ 2 ≤ ε * s ∧ envelopeB μ ρ 1 s t ≤ ε * Real.sqrt s := by
  obtain ⟨C, hC, hsingle⟩ := envelopeB_le_single μ hρ hρ'
  let q := 1 - 2 * ρ
  have hq : 0 < q := by dsimp [q]; linarith only [hρ']
  let η := (ε / C) ^ q⁻¹
  have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hε hC) _
  have hηpow : η ^ q = ε / C := Real.rpow_inv_rpow (div_pos hε hC).le hq.ne'
  let δ := min ε (η ^ 2)
  have hδ : 0 < δ := lt_min hε (pow_pos hη _)
  obtain ⟨s₀, hs₀, hsq⟩ := scScale_sq_le_of_strictConvex μ hS hδ
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs t ht
  have hs₁ := hs₀.trans hs
  have hspos := zero_lt_one.trans_le hs₁
  have hsq' := hsq s hs t ht
  have hR : scaleR μ s t ≤ η * Real.sqrt s := by
    have h := Real.le_sqrt_of_sq_le
      (hsq'.trans (mul_le_mul_of_nonneg_right (min_le_right ε (η ^ 2)) hspos.le))
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le] at h
  refine ⟨hsq'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hspos.le), ?_⟩
  have hRpos := (scaleR_spec μ hspos t).1
  have hpow : s ^ ρ * Real.sqrt s ^ q = Real.sqrt s := by
    rw [scScale_sqrt_rpow hspos.le, ← Real.rpow_add hspos, Real.sqrt_eq_rpow]
    congr 1
    dsimp [q]
    ring
  calc
    envelopeB μ ρ 1 s t ≤ C * s ^ ρ * scaleR μ s t ^ q := (hsingle t ht s hs₁).2
    _ ≤ C * s ^ ρ * (η * Real.sqrt s) ^ q :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRpos.le hR hq.le)
        (mul_nonneg hC.le (Real.rpow_nonneg hspos.le _))
    _ = (C * η ^ q) * (s ^ ρ * Real.sqrt s ^ q) := by
      rw [Real.mul_rpow hη.le (Real.sqrt_nonneg _)]
      ring
    _ = _ := by rw [hpow, hηpow, mul_div_cancel₀ _ hC.ne']

end FPPLattice

end
