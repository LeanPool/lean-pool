/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46ScalarSupport
public import Mathlib.Tactic.LinearCombination

/-! The interior tangent-square certificate for the DRE46 qubit profile.
The tangent identity applies in the interior, where the denominator is positive. -/

@[expose] public section

noncomputable section
namespace C149.DRE46Scalar

/-- The square-root term in the interior scalar contact formula. -/
def R (z : ℝ) : ℝ := Real.sqrt (z * (z - d))
/-- The interior derivative expression for the mass cap. -/
def mp (v : ℝ) : ℝ := 1/2 + (2 * v - d)/(4 * R v)
/-- The tangent slope of the scalar profile in its capacity coordinate. -/
def slope (v : ℝ) : ℝ := (9/(3 + v) ^ 2 + a * mp v)/(1 + mp v)
/-- The affine tangent to R at the contact parameter v. -/
def tangent (v z : ℝ) : ℝ := R v + (2 * v - d) * (z - v)/(2 * R v)
/-- The capacity coordinate given by the parameter plus its capped mass. -/
def C (z : ℝ) : ℝ := z + mcap z
/-- The explicit endpoint used in the interior tangent certificate. -/
def z1 : ℝ := (71 - Real.sqrt 41)/100

theorem R_sq (z : ℝ) (hz : d ≤ z) : (R z) ^ 2 = z * (z - d) := by
  apply Real.sq_sqrt
  have hz0 : 0 ≤ z := by dsimp [d] at hz; linarith
  exact mul_nonneg hz0 (sub_nonneg.mpr hz)

theorem R_pos (v : ℝ) (hv : d < v) : 0 < R v := by
  apply Real.sqrt_pos.2
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  exact mul_pos hv0 (sub_pos.mpr hv)

theorem z1_bounds : 129/200 < z1 ∧ z1 < 323/500 := by
  have hr0 := Real.sqrt_nonneg (41:ℝ)
  have hr2 := Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num)
  have hrl : (32/5:ℝ)<Real.sqrt 41 := by nlinarith
  have hru : Real.sqrt (41:ℝ)<13/2 := by nlinarith
  dsimp [z1]
  constructor <;> linarith

theorem tangent_pos (v z : ℝ) (hv : d < v) (hz : d ≤ z) :
    0 < tangent v z := by
  have hv0 : 0<v := by dsimp [d] at hv; linarith
  have hR := R_pos v hv
  have hR2 := R_sq v hv.le
  have hbase : tangent v d = d * (v - d)/(2 * R v) := by
    unfold tangent
    field_simp [ne_of_gt hR]
    dsimp [d] at hR2
    nlinarith [hR2]
  have hsplit : tangent v z = tangent v d + (2 * v - d) * (z - d)/(2 * R v) := by
    unfold tangent
    ring
  rw [hsplit,hbase]
  have hpos : 0<d * (v - d)/(2 * R v) := by
    apply div_pos
    · exact mul_pos (by norm_num [d]) (sub_pos.mpr hv)
    · positivity
  have hnonneg : 0 ≤ (2 * v - d) * (z - d)/(2 * R v) := by
    apply div_nonneg
    · exact mul_nonneg (by dsimp [d] at *; linarith) (sub_nonneg.mpr hz)
    · positivity
  linarith

theorem tangent_radical_gap (v z : ℝ) (hv : d < v) (hz : d ≤ z) :
    tangent v z - R z =
      d ^ 2 * (z - v) ^ 2/(4 * (R v) ^ 2 * (tangent v z + R z)) := by
  have hRv := R_pos v hv
  have hLv := tangent_pos v z hv hz
  have hRz : 0 ≤ R z := Real.sqrt_nonneg _
  have hv2 := R_sq v hv.le
  have hz2 := R_sq z hz
  have hn : tangent v z = ((2 * v - d) * z - d * v)/(2 * R v) := by
    unfold tangent
    field_simp [ne_of_gt hRv]
    dsimp [d] at hv2
    nlinarith [hv2]
  have hpoly : (tangent v z) ^ 2 - (R z) ^ 2 = d ^ 2 * (z - v) ^ 2/(4 * (R v) ^ 2) := by
    calc
      _ = (((2 * v - d) * z - d * v) ^ 2 - 4 * (R v) ^ 2 * (R z) ^ 2)/(4 * (R v) ^ 2) := by
        rw [hn]
        field_simp [ne_of_gt hRv]
        ring
      _ = _ := by rw [hv2,hz2]; congr 1; ring
  have hsum : tangent v z + R z ≠ 0 := ne_of_gt (by linarith)
  have hquot : tangent v z - R z=
      (d ^ 2 * (z - v) ^ 2/(4 * (R v) ^ 2))/(tangent v z + R z) := by
    apply (eq_div_iff hsum).2
    nlinarith [hpoly]
  rw [hquot,div_div]

/-- Full interior signs, without an assumption on the desired support. -/
theorem slope_signs (v : ℝ) (hv : d < v) (hv1 : v ≤ z1) :
    0<a - slope v ∧ a - slope v<1/50 ∧ 0<slope v ∧ slope v<a := by
  have hvlo : (16/25:ℝ)<v := hv
  have hvhi : v<(323/500:ℝ) := lt_of_le_of_lt hv1 z1_bounds.2
  have hRv := R_pos v hv
  have hRv2 := R_sq v hv.le
  have hvprod : v * (v - d)<(323/500:ℝ) * (3/500) := by
    have h1 : 0<v := by linarith
    have h2 : v - d<3/500 := by dsimp [d]; linarith
    calc
      v * (v - d) < v * (3/500) := mul_lt_mul_of_pos_left h2 h1
      _ < (323/500) * (3/500) := mul_lt_mul_of_pos_right hvhi (by norm_num)
  have hrhi : R v < (63/1000:ℝ) := by
    dsimp [d] at hRv2 hvprod
    nlinarith
  have hmp : 3 < mp v := by
    have hh : (5/2:ℝ)<(2 * v - d)/(4 * R v) := by
      apply (lt_div_iff₀ (by positivity : 0<4 * R v)).2
      dsimp [d] at *
      linarith
    dsimp [mp]
    linarith
  have hden : 0<(3 + v) ^ 2 := by positivity
  have hnlo : 0<a - 9/(3 + v) ^ 2 := by
    have hh : (9:ℝ)/(3 + v) ^ 2<a := by
      apply (div_lt_iff₀ hden).2
      dsimp [a] at *
      nlinarith
    linarith
  have hnhi : a - 9/(3 + v) ^ 2<(2/25:ℝ) := by
    have hsq : (3 + v) ^ 2<(3 + (323/500:ℝ)) ^ 2 := by nlinarith
    have hh : (67/100:ℝ)<9/(3 + v) ^ 2 := by
      apply (lt_div_iff₀ hden).2
      nlinarith
    dsimp [a]
    linarith
  have hD : 0<1 + mp v := by linarith
  have heq : a - slope v = (a - 9/(3 + v) ^ 2)/(1 + mp v) := by
    unfold slope
    field_simp [ne_of_gt hD]
    ring
  have hp : 0<a - slope v := by rw [heq]; exact div_pos hnlo hD
  have hu : a - slope v<(1/50:ℝ) := by
    rw [heq]
    apply (div_lt_iff₀ hD).2
    linarith
  refine ⟨hp,hu,?_,?_⟩ <;> dsimp [a] at * <;> linarith

/-- Exact SQ identity; z = d is permitted, v = d is not. -/
theorem source_SQ (v z : ℝ) (hv : d < v) (hv1 : v ≤ z1)
    (hz : z ∈ Set.Icc d 1) :
    S (slope v) v - S (slope v) z =
      (z - v) ^ 2 * (9/((3 + v) ^ 2 * (3 + z))+
        (a - slope v) * d ^ 2/(8 * (R v) ^ 2 * (tangent v z + R z))) := by
  have hRv := R_pos v hv
  have hvhi : v<(323/500:ℝ) := lt_of_le_of_lt hv1 z1_bounds.2
  have hv0 : 0<v := by dsimp [d] at hv; linarith
  have hz0 : 0<z := by have := hz.1; dsimp [d] at *; linarith
  have hdv : (3:ℝ) + v ≠ 0 := by positivity
  have hdz : (3:ℝ) + z ≠ 0 := by positivity
  have hmp : 0 < mp v := by
    unfold mp
    have : 0<2 * v - d := by dsimp [d] at *; linarith
    positivity
  have hD : 1 + mp v ≠ 0 := by positivity
  have stat : slope v = 9/(3 + v) ^ 2 + (a - slope v) * mp v := by
    unfold slope
    field_simp [hD]
    ring
  have hw : B v * v - B z * z + 9/(3 + v) ^ 2 * (z - v)=
      9 * (z - v) ^ 2/((3 + v) ^ 2 * (3 + z)) := by
    unfold B
    field_simp [hdv,hdz]
    ring
  have hm : mcap v - mcap z + mp v * (z - v) = (tangent v z - R z)/2 := by
    change (v + R v)/2 - (z + R z)/2 +
      (1/2 + (2 * v - d)/(4 * R v)) * (z - v) =
      (R v + (2 * v - d) * (z - v)/(2 * R v) - R z)/2
    field_simp [ne_of_gt hRv]
    ring
  have hexp : S (slope v) v - S (slope v) z=
      (B v * v - B z * z + 9/(3 + v) ^ 2 * (z - v))+
      (a - slope v) * (mcap v - mcap z + mp v * (z - v)) := by
    unfold S
    linear_combination (z - v) * stat
  have hsum : tangent v z + R z ≠ 0 := ne_of_gt
    (add_pos_of_pos_of_nonneg (tangent_pos v z hv hz.1) (Real.sqrt_nonneg _))
  rw [hexp,hw,hm,tangent_radical_gap v z hv hz.1]
  field_simp [hdv,hdz,ne_of_gt hRv,hsum]
  ring

/-- Parameterized closed scalar API, with all support/product signs proved. -/
theorem Phi_slope_value (v : ℝ) (hv : d < v) (hv1 : v ≤ z1) :
    Phi (slope v) = S (slope v) v ∧ 2 * (a - slope v)<S (slope v) v := by
  have hs := slope_signs v hv hv1
  have hvI : v ∈ Set.Icc d 1 := ⟨hv.le,by linarith [z1_bounds.2]⟩
  have hmax : ∀ z ∈ Set.Icc d 1, S (slope v) z ≤ S (slope v) v := by
    intro z hz
    have he := source_SQ v z hv hv1 hz
    have hRv := R_pos v hv
    have hLv := tangent_pos v z hv hz.1
    have hRz : 0 ≤ R z := Real.sqrt_nonneg _
    have hz0 : 0<z := by have := hz.1; dsimp [d] at *; linarith
    have hp : 0 ≤ (z - v) ^ 2 * (9/((3 + v) ^ 2 * (3 + z))+
        (a - slope v) * d ^ 2/(8 * (R v) ^ 2 * (tangent v z + R z))) := by
      have hv0 : 0<v := by dsimp [d] at hv; linarith
      have hh : 0 ≤ a - slope v := hs.1.le
      positivity
    linarith
  have hdval : S (slope v) d = mu + (24/25) * (a - slope v) := by
    norm_num [S,B,mcap,d,a,mu]
    ring
  have hdom : 2 * (a - slope v)<S (slope v) v := by
    have hmd := hmax d ⟨le_rfl,by norm_num [d]⟩
    rw [hdval] at hmd
    have hc : (0:ℝ) < mu - 13/625 := by norm_num [mu]
    have hh := hs.2.1
    dsimp [a,mu] at hmd hc hh ⊢
    linarith
  refine ⟨Phi_eq_of_maximizer (slope v) v hvI hmax ?_ hdom.le,hdom⟩
  linarith [hs.1]

end C149.DRE46Scalar
