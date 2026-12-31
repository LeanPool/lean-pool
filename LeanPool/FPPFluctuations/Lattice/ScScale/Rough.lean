/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Convex.Shift
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds and comparisons for the scale at a single length

The vertical norm gives the rough bounds. Time and amplitude comparisons follow
from the unit-amplitude scale, and the shifted second-difference inequality
gives the comparison at different slopes.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem scScale_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
  intro h
  have hz := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
  change (1 : ℝ) = 0 at hz
  exact one_ne_zero hz

theorem scaleRA_rough (μ : PtNorm 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 4 → ∀ A s : ℝ, 1 ≤ A → 0 < s →
      c * A ^ 2 ≤ scaleRA μ A s t ∧ scaleRA μ A s t ≤ C * (A ^ 2 + A * Real.sqrt s) := by
  let v := μ.val (pt2 0 1)
  let G := slopeCost μ 0 + 4 * v
  have hv : 0 < v := scScale_vertical_pos μ
  have hg0 : 0 ≤ slopeCost μ 0 := apply_nonneg _ _
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let C := max (1 / v) (Real.sqrt (2 * G / v))
  have hC : 0 < C := (one_div_pos.mpr hv).trans_le (le_max_left _ _)
  refine ⟨1 / v, C, one_div_pos.mpr hv, hC, ?_⟩
  intro t ht A s hA hs
  have ha := zero_lt_one.trans_le hA
  have hA2 : 0 < A ^ 2 := pow_pos ha _
  let R := scaleRA μ A s t
  obtain ⟨hR, heq⟩ := scaleRA_spec μ ha hs t
  change 0 < R at hR
  change s * secondDiff μ t (R ^ 2 / (A ^ 2 * s)) = R at heq
  have hu : 0 ≤ R ^ 2 / (A ^ 2 * s) := div_nonneg (sq_nonneg _) (mul_pos hA2 hs).le
  have hcost : slopeCost μ t ≤ G := by
    have h := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
      (abs_slopeCost_sub_le μ t 0)
    rw [sub_zero] at h
    have hv4 := mul_le_mul_of_nonneg_left ht hv.le
    change slopeCost μ t - slopeCost μ 0 ≤ v * |t| at h
    change slopeCost μ t ≤ slopeCost μ 0 + 4 * v
    linarith only [h, hv4]
  constructor
  · have h := mul_le_mul_of_nonneg_left
      (secondDiff_le_mul_abs μ t (R ^ 2 / (A ^ 2 * s))) hs.le
    rw [heq, abs_of_nonneg hu] at h
    change R ≤ s * (v * (R ^ 2 / (A ^ 2 * s))) at h
    have hmul : R ≤ (v * R / A ^ 2) * R := by
      convert h using 1
      field_simp [hA2.ne', hs.ne']
    have hquot : 1 ≤ v * R / A ^ 2 := by
      apply le_of_mul_le_mul_right _ hR
      simpa only [one_mul] using hmul
    have hA2R : A ^ 2 ≤ v * R := by simpa only [one_mul] using (le_div_iff₀ hA2).1 hquot
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hv).2 (by simpa only [mul_comm] using hA2R)
  · have h := mul_le_mul_of_nonneg_left
      (abs_mul_sub_le_secondDiff μ t (R ^ 2 / (A ^ 2 * s))) hs.le
    rw [heq, abs_of_nonneg hu] at h
    change s * (R ^ 2 / (A ^ 2 * s) * v - 2 * slopeCost μ t) ≤ R at h
    have hquad₁ : v * R ^ 2 / A ^ 2 - 2 * slopeCost μ t * s ≤ R := by
      convert h using 1
      field_simp [hA2.ne', hs.ne']
    have hquad₂ : v * R ^ 2 / A ^ 2 ≤ R + 2 * G * s := by
      have hGs := mul_le_mul_of_nonneg_right hcost hs.le
      linarith only [hquad₁, hGs]
    have hquad₃ := (div_le_iff₀ hA2).1 hquad₂
    let a := (1 / v) * A ^ 2
    let b := Real.sqrt (2 * G / v) * A * Real.sqrt s
    have ha' : 0 ≤ a := mul_nonneg (one_div_pos.mpr hv).le hA2.le
    have hb' : 0 ≤ b := by dsimp [b]; positivity
    have hva : v * a = A ^ 2 := by dsimp [a]; field_simp [hv.ne']
    have hvb : v * b ^ 2 = 2 * G * s * A ^ 2 := by
      dsimp [b]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * G / v), Real.sq_sqrt hs.le]
      field_simp [hv.ne']
    have hab : R ≤ a + b := by
      by_contra! hlt
      have hRb : b < R := by linarith only [ha', hlt]
      have hprod : b ^ 2 < R * (R - a) := by
        rw [pow_two]
        exact mul_lt_mul' hRb.le (by linarith only [hlt]) hb' hR
      have hprod' := mul_lt_mul_of_pos_left hprod hv
      nlinarith only [hquad₃, hprod', hvb, congrArg (fun x : ℝ => x * R) hva]
    calc
      R ≤ a + b := hab
      _ ≤ C * A ^ 2 + C * A * Real.sqrt s := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hA2.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)
          (Real.sqrt_nonneg _))
      _ = C * (A ^ 2 + A * Real.sqrt s) := by ring

theorem scaleRA_time (μ : PtNorm 1) {A s r : ℝ} (hA : 0 < A) (hs : 0 < s) (hr : 1 ≤ r) (t : ℝ) :
    scaleRA μ A s t ≤ scaleRA μ A (r * s) t ∧
      scaleRA μ A (r * s) t ≤ Real.sqrt r * scaleRA μ A s t := by
  have ha : 0 < A ^ 2 := pow_pos hA _
  have hlen : 0 < s / A ^ 2 := div_pos hs ha
  have hle : s / A ^ 2 ≤ (r * s) / A ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hs.le hr) ha.le
  change A ^ 2 * scaleR μ (s / A ^ 2) t ≤ A ^ 2 * scaleR μ (r * s / A ^ 2) t ∧
    A ^ 2 * scaleR μ (r * s / A ^ 2) t ≤ Real.sqrt r * (A ^ 2 * scaleR μ (s / A ^ 2) t)
  refine ⟨mul_le_mul_of_nonneg_left (scaleR_mono μ hlen hle t) ha.le, ?_⟩
  have h := scaleR_le_sqrt_mul μ hlen hle t
  rw [show (r * s / A ^ 2) / (s / A ^ 2) = r by field_simp [ha.ne', hs.ne']] at h
  simpa only [mul_left_comm (A ^ 2)] using mul_le_mul_of_nonneg_left h ha.le

theorem scaleRA_amplitude (μ : PtNorm 1) {A s b : ℝ} (hA : 0 < A) (hs : 0 < s) (hb : 1 ≤ b)
    (t : ℝ) :
    b * scaleRA μ A s t ≤ scaleRA μ (b * A) s t ∧
      scaleRA μ (b * A) s t ≤ b ^ 2 * scaleRA μ A s t := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have ha : 0 < b * A := mul_pos hb₀ hA
  obtain ⟨hR, heq⟩ := scaleRA_spec μ hA hs t
  let R := scaleRA μ A s t
  change 0 < R at hR
  change s * secondDiff μ t (R ^ 2 / (A ^ 2 * s)) = R at heq
  have hb₂ : 1 ≤ b ^ 2 := by nlinarith only [hb, sq_nonneg (b - 1)]
  constructor
  · apply le_scaleRA_of_mul_secondDiff_le μ ha hs t (mul_pos hb₀ hR)
    rw [show (b * R) ^ 2 / ((b * A) ^ 2 * s) = R ^ 2 / (A ^ 2 * s) by
      field_simp [hA.ne', hs.ne', hb₀.ne'], heq]
    exact le_mul_of_one_le_left hR.le hb
  · apply scaleRA_le_of_le_mul_secondDiff μ ha hs t (mul_pos (pow_pos hb₀ _) hR)
    let u := (b ^ 2 * R) ^ 2 / ((b * A) ^ 2 * s)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have h := secondDiff_div_le μ t hu hb₂
    rw [show u / b ^ 2 = R ^ 2 / (A ^ 2 * s) by
      dsimp [u]; field_simp [hA.ne', hs.ne', hb₀.ne']] at h
    have h' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hb₀ 2)).1 h) hs.le
    change b ^ 2 * R ≤ s * secondDiff μ t u
    calc
      b ^ 2 * R = s * (secondDiff μ t (R ^ 2 / (A ^ 2 * s)) * b ^ 2) := by
        rw [← mul_assoc, heq, mul_comm R]
      _ ≤ _ := h'

private theorem scScale_mul_secondDiff_le (μ : PtNorm 1) (t : ℝ) {u k : ℝ}
    (hu : 0 ≤ u) (hk : 1 ≤ k) : k * secondDiff μ t u ≤ secondDiff μ t (k * u) := by
  have hk₀ := zero_lt_one.trans_le hk
  have h := secondDiff_div_le μ t (mul_nonneg hk₀.le hu) hk
  rw [mul_comm k u, mul_div_cancel_right₀ _ hk₀.ne'] at h
  simpa only [mul_comm] using (le_div_iff₀ hk₀).1 h

theorem scaleRA_shift (μ : PtNorm 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t t' A s : ℝ, 0 < A → 0 < s →
      scaleRA μ A s t' ≤ C * (scaleRA μ A s t + A * Real.sqrt (s * |t' - t|)) := by
  refine ⟨3, by norm_num, ?_⟩
  intro t t' A s hA hs
  let D := |t' - t|
  let R := scaleRA μ A s t
  let V := 3 * (R + A * Real.sqrt (s * D))
  let k := V / R
  let u := R ^ 2 / (A ^ 2 * s)
  let w := V ^ 2 / (A ^ 2 * s)
  obtain ⟨hR, heq⟩ := scaleRA_spec μ hA hs t
  change 0 < R at hR
  change s * secondDiff μ t u = R at heq
  have hD : 0 ≤ D := abs_nonneg _
  have hden : 0 < A ^ 2 * s := mul_pos (pow_pos hA _) hs
  have hu : 0 ≤ u := div_nonneg (sq_nonneg _) hden.le
  have hV₁ : 3 * R ≤ V := by
    dsimp [V]
    have h := mul_nonneg hA.le (Real.sqrt_nonneg (s * D))
    linarith only [h]
  have hV₂ : 3 * (A * Real.sqrt (s * D)) ≤ V := by dsimp [V]; linarith only [hR]
  have hV : 0 < V := (mul_pos (by norm_num : (0 : ℝ) < 3) hR).trans_le hV₁
  have hk : 3 ≤ k := (le_div_iff₀ hR).2 hV₁
  have hkR : k * R = V := div_mul_cancel₀ V hR.ne'
  have hwD : 9 * D ≤ w := by
    have h := pow_le_pow_left₀ (by positivity) hV₂ 2
    have hsD := Real.sq_sqrt (mul_nonneg hs.le hD)
    change 9 * D ≤ V ^ 2 / (A ^ 2 * s)
    apply (le_div_iff₀ hden).2
    calc
      9 * D * (A ^ 2 * s) = (3 * (A * Real.sqrt (s * D))) ^ 2 := by
        rw [mul_pow, mul_pow, hsD]
        ring
      _ ≤ V ^ 2 := h
  have hw : w = k ^ 2 * u := by
    change V ^ 2 / (A ^ 2 * s) = k ^ 2 * (R ^ 2 / (A ^ 2 * s))
    rw [← hkR, mul_pow, mul_div_assoc]
  have hku : (3 / 2 * k) * u ≤ w - D := by
    have h₁ : 3 / 2 * k ≤ 8 / 9 * k ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ k by linarith only [hk]) (sub_nonneg.mpr hk)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ hu
    rw [mul_assoc (8 / 9 : ℝ), ← hw] at h₂
    linarith only [h₂, hwD]
  have hdil := scScale_mul_secondDiff_le μ t hu (show 1 ≤ 3 / 2 * k by linarith only [hk])
  have hmono := secondDiff_monotoneOn μ t
    (show (3 / 2 * k) * u ∈ Ici 0 from mul_nonneg (by linarith only [hk]) hu)
    (show w - D ∈ Ici 0 from le_trans (mul_nonneg (by linarith only [hk]) hu) hku) hku
  have hshift := two_thirds_mul_secondDiff_le μ (t := t) (t' := t') (u := w)
    (show 5 * D ≤ w from le_trans (by linarith only [hD]) hwD)
  apply scaleRA_le_of_le_mul_secondDiff μ hA hs t' hV
  change V ≤ s * secondDiff μ t' w
  calc
    V = k * R := hkR.symm
    _ = s * (2 / 3 * ((3 / 2 * k) * secondDiff μ t u)) := by
      rw [← heq]
      ring
    _ ≤ s * (2 / 3 * secondDiff μ t (w - D)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdil.trans hmono) (by norm_num)) hs.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hshift hs.le

end FPPLattice

end
