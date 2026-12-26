/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale and width bounds on bounded slope intervals

The vertical norm gives the rough bounds at one length (pl:797).
The envelope weights preserve the square-root term and allow interpolation
against the scale at the longest length (pl:803–806).
The width comparison follows by convex dilation (pl:1232–1235).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem scales_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
  intro h
  have hz := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
  change (1 : ℝ) = 0 at hz
  exact one_ne_zero hz

/-- (u:rough) (pl:797) on `|t| ≤ K`. -/
theorem scaleRA_rough_of_abs_le (μ : PtNorm 1) (K : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ A s : ℝ, 1 ≤ A → 0 < s →
      c * A ^ 2 ≤ scaleRA μ A s t ∧ scaleRA μ A s t ≤ C * (A ^ 2 + A * Real.sqrt s) := by
  by_cases hKneg : K < 0
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun t ht =>
      (hKneg.not_ge ((abs_nonneg t).trans ht)).elim⟩
  have hK := le_of_not_gt hKneg
  let v := μ.val (pt2 0 1)
  let G := slopeCost μ 0 + K * v
  have hv : 0 < v := scales_vertical_pos μ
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
    have hKv := mul_le_mul_of_nonneg_left ht hv.le
    change slopeCost μ t - slopeCost μ 0 ≤ v * |t| at h
    change slopeCost μ t ≤ slopeCost μ 0 + K * v
    linarith only [h, hKv]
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

private theorem scales_rpow_split {x ρ : ℝ} (hx : 0 < x) :
    x = x ^ (1 - 2 * ρ) * x ^ (2 * ρ) := by
  rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

private theorem scales_sqrt_rpow {x q : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ q = x ^ (q / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

private theorem scales_unit_sqrt (μ : PtNorm 1) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ m : ℝ, 1 ≤ m →
      scaleR μ m t ≤ C * Real.sqrt m := by
  obtain ⟨_, C, _, hC, hrough⟩ := scaleRA_rough_of_abs_le μ K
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

private theorem envelopeB_le_single_of_abs_le (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ ρ 1 s t ≤ C * s ^ ρ * scaleR μ s t ^ (1 - 2 * ρ) := by
  obtain ⟨C, hC, hbound⟩ := scales_unit_sqrt μ K
  refine ⟨C ^ (2 * ρ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro t ht s hs
  have hs₀ := zero_lt_one.trans_le hs
  apply envelopeB_le_of_forall μ hs t
  intro m hm hms
  have hm₀ := zero_lt_one.trans_le hm
  have hR : 0 < scaleR μ m t := by
    simpa only [scaleRA_one] using (scaleRA_spec μ zero_lt_one hm₀ t).1
  have hmono := (scaleRA_time μ zero_lt_one hm₀
    ((le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hms)) t).1
  rw [div_mul_cancel₀ _ hm₀.ne', scaleRA_one, scaleRA_one] at hmono
  have hq : 0 ≤ 1 - 2 * ρ := by linarith only [hρ']
  have hq' : 0 ≤ 2 * ρ := mul_nonneg (by norm_num) hρ.le
  have hw := Real.rpow_nonneg (div_nonneg hs₀.le hm₀.le) ρ
  have hpow : (s / m) ^ ρ * Real.sqrt m ^ (2 * ρ) = s ^ ρ := by
    rw [scales_sqrt_rpow hm₀.le, show 2 * ρ / 2 = ρ by ring,
      ← Real.mul_rpow (div_nonneg hs₀.le hm₀.le) hm₀.le, div_mul_cancel₀ _ hm₀.ne']
  rw [scaleRA_one]
  calc
    (s / m) ^ ρ * scaleR μ m t =
        (s / m) ^ ρ * (scaleR μ m t ^ (1 - 2 * ρ) * scaleR μ m t ^ (2 * ρ)) :=
      congrArg ((s / m) ^ ρ * ·) (scales_rpow_split hR)
    _ ≤ (s / m) ^ ρ * (scaleR μ s t ^ (1 - 2 * ρ) * (C * Real.sqrt m) ^ (2 * ρ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.rpow_le_rpow hR.le hmono hq)
          (Real.rpow_le_rpow hR.le (hbound t ht m hm) hq')
          (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (hR.le.trans hmono) _)) hw
    _ = C ^ (2 * ρ) * ((s / m) ^ ρ * Real.sqrt m ^ (2 * ρ)) * scaleR μ s t ^ (1 - 2 * ρ) := by
      rw [Real.mul_rpow hC.le (Real.sqrt_nonneg _)]
      ring
    _ = _ := by rw [hpow]


private theorem scales_rpow_le_sqrt {ρ x : ℝ} (hρ' : ρ ≤ 1 / 2) (hx : 1 ≤ x) :
    x ^ ρ ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx hρ'

private theorem scales_weight_mul_sqrt {ρ s m : ℝ} (hρ' : ρ ≤ 1 / 2) (hm : 0 < m)
    (hms : m ≤ s) : (s / m) ^ ρ * Real.sqrt m ≤ Real.sqrt s := by
  have hs := hm.trans_le hms
  have hdiv : 1 ≤ s / m := (le_div_iff₀ hm).2 (by simpa only [one_mul] using hms)
  calc
    (s / m) ^ ρ * Real.sqrt m ≤ Real.sqrt (s / m) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right (scales_rpow_le_sqrt hρ' hdiv) (Real.sqrt_nonneg _)
    _ = Real.sqrt s := by
      rw [← Real.sqrt_mul (div_nonneg hs.le hm.le), div_mul_cancel₀ _ hm.ne']

/-- (u:Rbound) (pl:803–806), both parts, with the length-one lower bound, on `|t| ≤ K`. -/
theorem envelopeB_bounds_of_abs_le (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (K : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ A s : ℝ, 1 ≤ A → 1 ≤ s →
      c * A ^ 2 * s ^ ρ ≤ envelopeB μ ρ A s t ∧
      envelopeB μ ρ A s t ≤ C * (A ^ 2 * s ^ ρ + A * Real.sqrt s) ∧
      envelopeB μ ρ 1 s t ≤ C * s ^ ρ * scaleR μ s t ^ (1 - 2 * ρ) := by
  obtain ⟨c, C₀, hc, hC₀, hrough⟩ := scaleRA_rough_of_abs_le μ K
  obtain ⟨C₁, hC₁, hsingle⟩ := envelopeB_le_single_of_abs_le μ hρ hρ' K
  let C := max C₀ C₁
  refine ⟨c, C, hc, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro t ht A s hA hs
  have ha := zero_lt_one.trans_le hA
  have hs₀ := zero_lt_one.trans_le hs
  refine ⟨?_, ?_, ?_⟩
  · have h := le_envelopeB μ hρ ha le_rfl hs t
    rw [div_one] at h
    calc
      c * A ^ 2 * s ^ ρ ≤ scaleRA μ A 1 t * s ^ ρ :=
        mul_le_mul_of_nonneg_right (hrough t ht A 1 hA zero_lt_one).1
          (Real.rpow_nonneg hs₀.le _)
      _ = s ^ ρ * scaleRA μ A 1 t := mul_comm _ _
      _ ≤ _ := h
  · apply envelopeB_le_of_forall μ hs t
    intro m hm hms
    have hm₀ := zero_lt_one.trans_le hm
    have hw := Real.rpow_nonneg (div_nonneg hs₀.le hm₀.le) ρ
    have hweight : (s / m) ^ ρ ≤ s ^ ρ :=
      Real.rpow_le_rpow (div_nonneg hs₀.le hm₀.le) (div_le_self hs₀.le hm) hρ.le
    calc
      (s / m) ^ ρ * scaleRA μ A m t ≤ (s / m) ^ ρ * (C₀ * (A ^ 2 + A * Real.sqrt m)) :=
        mul_le_mul_of_nonneg_left (hrough t ht A m hA hm₀).2 hw
      _ = C₀ * (A ^ 2 * (s / m) ^ ρ + A * ((s / m) ^ ρ * Real.sqrt m)) := by ring
      _ ≤ C₀ * (A ^ 2 * s ^ ρ + A * Real.sqrt s) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hweight (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (scales_weight_mul_sqrt hρ'.le hm₀ hms) ha.le)) hC₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hR : 0 < scaleR μ s t := by
      simpa only [scaleRA_one] using (scaleRA_spec μ zero_lt_one hs₀ t).1
    exact (hsingle t ht s hs).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs₀.le _))
        (Real.rpow_nonneg hR.le _))

/-- (u:wactual) (pl:1232–1235) with `w = scWidth μ n t Q`, `Q = B(n,t)`, `R = R(n,t)`, on `|t| ≤ K`.
-/
theorem scWidth_envelopeB_bounds (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * secondDiff μ t (scWidth μ n t (envelopeB μ ρ 1 n t) / n) =
          envelopeB μ ρ 1 n t ∧
      c * envelopeB μ ρ 1 n t ≤ scWidth μ n t (envelopeB μ ρ 1 n t) ∧
      scWidth μ n t (envelopeB μ ρ 1 n t) ≤ scaleR μ n t * envelopeB μ ρ 1 n t ∧
      scaleR μ n t * envelopeB μ ρ 1 n t ≤ envelopeB μ ρ 1 n t ^ 2 ∧
      c * (n : ℝ) ^ ρ ≤ envelopeB μ ρ 1 n t ∧
      envelopeB μ ρ 1 n t ≤ C * Real.sqrt n := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbound⟩ := envelopeB_bounds_of_abs_le μ hρ hρ' K
  let M := μ.val (pt2 0 1)
  have hM : 0 < M := scales_vertical_pos μ
  refine ⟨min c₀ M⁻¹, 2 * C₀, lt_min hc₀ (inv_pos.mpr hM), mul_pos (by norm_num) hC₀, ?_⟩
  intro t ht n hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  let Q := envelopeB μ ρ 1 n t
  let R := scaleR μ n t
  let w := scWidth μ n t Q
  obtain ⟨hlower, hupper, _⟩ := hbound t ht 1 n le_rfl hn₁
  simp only [one_pow, mul_one, one_mul] at hlower hupper
  have hpow := Real.rpow_pos_of_pos hn₀ ρ
  have hQ : 0 < Q := (mul_pos hc₀ hpow).trans_le hlower
  obtain ⟨hw, heq⟩ := scWidth_spec μ hn₀ hQ t
  have hRQ : R ≤ Q := by
    simpa only [scaleRA_one] using scaleRA_le_envelopeB μ hρ zero_lt_one hn₁ t
  have hspec := scaleRA_spec μ zero_lt_one hn₀ t
  rw [scaleRA_one, one_pow, one_mul] at hspec
  change 0 < R ∧ (n : ℝ) * secondDiff μ t (R ^ 2 / n) = R at hspec
  have hwRQ := (sq_le_and_le_mul_of_secondDiff_eq μ hn₀ hspec.1 hRQ hw hspec.2 heq).2
  refine ⟨heq, ?_, by simpa only [mul_comm Q R] using hwRQ, ?_, ?_, ?_⟩
  · have hd := secondDiff_le_mul_abs μ t (w / n)
    rw [abs_of_pos (div_pos hw hn₀)] at hd
    have hQw : Q ≤ M * w := calc
      Q = n * secondDiff μ t (w / n) := heq.symm
      _ ≤ n * (M * (w / n)) := mul_le_mul_of_nonneg_left hd hn₀.le
      _ = M * w := by field_simp
    calc
      min c₀ M⁻¹ * Q ≤ M⁻¹ * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le
      _ = Q / M := by rw [div_eq_inv_mul]
      _ ≤ w := (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using hQw)
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_right hRQ hQ.le
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow.le).trans hlower
  · have hsqrt : (n : ℝ) ^ ρ ≤ Real.sqrt n := scales_rpow_le_sqrt hρ'.le hn₁
    calc
      Q ≤ C₀ * ((n : ℝ) ^ ρ + Real.sqrt n) := hupper
      _ ≤ C₀ * (Real.sqrt n + Real.sqrt n) :=
        mul_le_mul_of_nonneg_left (add_le_add hsqrt le_rfl) hC₀.le
      _ = 2 * C₀ * Real.sqrt n := by ring

end FPPCurvature
