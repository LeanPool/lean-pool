/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tangent comparison and radial powers from adjacent increments on the slope chart (pl:2303–2314).
-/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- Symmetric mass, expressed by the increment of the derivative at the endpoints. -/
private def regDerivativeMass (b : ℝ → ℝ) (t u : ℝ) : ℝ :=
  b (t + u) - b (t - u)

private theorem reg_derivativeMass_mono {b : ℝ → ℝ} (hb : Monotone b) (t : ℝ) :
    Monotone (regDerivativeMass b t) := by
  intro u v huv
  exact sub_le_sub (hb (add_le_add_right huv t)) (hb (sub_le_sub_left huv t))

/-- At each sign, a supporting line at the midpoint controls the outer half
of the tangent remainder. Two adjacent-increment comparisons then control the
whole symmetric mass by the inner half increment on that sign. -/
private theorem reg_tangent_bounds_of_increments (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) {K : ℝ} (hK : 1 ≤ K)
    (hadj : ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      let b := deriv (slopeCost μ)
      0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
      b t - b (t - u) ≤ K * (b (t + u) - b t) ∧
      b (t + u) - b t ≤ K * (b t - b (t - u)))
    {t u : ℝ} (hu : 0 < u) (htl : -(3 / 2 : ℝ) ≤ t - u) (htr : t + u ≤ 3 / 2) :
    let b := deriv (slopeCost μ)
    let a := 1 / (2 * (1 + K) ^ 2)
    let m := u * regDerivativeMass b t u
    (a * m ≤ regTangent μ t (b t) u ∧ regTangent μ t (b t) u ≤ m) ∧
    (a * m ≤ regTangent μ t (b t) (-u) ∧ regTangent μ t (b t) (-u) ≤ m) := by
  dsimp only
  let b := deriv (slopeCost μ)
  have support (x y : ℝ) : slopeCost μ x + b x * (y - x) ≤ slopeCost μ y :=
    reg_deriv_supporting_slope μ (hd x) y
  have hhalf : 0 < u / 2 := by positivity
  obtain ⟨hl, hr, hlr, hrl⟩ := hadj t u hu htl htr
  have hR := (hadj (t + u / 2) (u / 2) hhalf
    (by linarith only [htl, hu]) (by linarith only [htr])).2.2.2
  have hL := (hadj (t - u / 2) (u / 2) hhalf
    (by linarith only [htl]) (by linarith only [htr, hu])).2.2.1
  change b (t + u / 2 + u / 2) - b (t + u / 2) ≤
    K * (b (t + u / 2) - b (t + u / 2 - u / 2)) at hR
  change b (t - u / 2) - b (t - u / 2 - u / 2) ≤
    K * (b (t - u / 2 + u / 2) - b (t - u / 2)) at hL
  rw [show t + u / 2 + u / 2 = t + u by ring, add_sub_cancel_right] at hR
  rw [show t - u / 2 - u / 2 = t - u by ring, sub_add_cancel] at hL
  have hmR : regDerivativeMass b t u ≤ (1 + K) ^ 2 * (b (t + u / 2) - b t) := by
    calc
      regDerivativeMass b t u ≤ (1 + K) * (b (t + u) - b t) := by
        unfold regDerivativeMass
        change b t - b (t - u) ≤ K * (b (t + u) - b t) at hlr
        linarith only [hlr]
      _ ≤ (1 + K) * ((1 + K) * (b (t + u / 2) - b t)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hR]) (by linarith only [hK])
      _ = _ := by ring
  have hmL : regDerivativeMass b t u ≤ (1 + K) ^ 2 * (b t - b (t - u / 2)) := by
    calc
      regDerivativeMass b t u ≤ (1 + K) * (b t - b (t - u)) := by
        unfold regDerivativeMass
        change b (t + u) - b t ≤ K * (b t - b (t - u)) at hrl
        linarith only [hrl]
      _ ≤ (1 + K) * ((1 + K) * (b t - b (t - u / 2))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hL]) (by linarith only [hK])
      _ = _ := by ring
  have lower {j : ℝ} (hj : regDerivativeMass b t u ≤ (1 + K) ^ 2 * j) :
      1 / (2 * (1 + K) ^ 2) * (u * regDerivativeMass b t u) ≤ u / 2 * j := by
    have hden : 0 < 2 * (1 + K) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hK]))
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hden]
    calc
      u * regDerivativeMass b t u ≤ u * ((1 + K) ^ 2 * j) :=
        mul_le_mul_of_nonneg_left hj hu.le
      _ = _ := by ring
  change 0 < b t - b (t - u) at hl
  change 0 < b (t + u) - b t at hr
  have rightLower : u / 2 * (b (t + u / 2) - b t) ≤ regTangent μ t (b t) u := by
    have h₁ := support t (t + u / 2)
    have h₂ := support (t + u / 2) (t + u)
    rw [add_sub_cancel_left] at h₁
    rw [show t + u - (t + u / 2) = u / 2 by ring] at h₂
    unfold regTangent
    linarith only [h₁, h₂]
  have leftLower : u / 2 * (b t - b (t - u / 2)) ≤ regTangent μ t (b t) (-u) := by
    have h₁ := support t (t - u / 2)
    have h₂ := support (t - u / 2) (t - u)
    rw [show t - u / 2 - t = -(u / 2) by ring] at h₁
    rw [show t - u - (t - u / 2) = -(u / 2) by ring] at h₂
    unfold regTangent
    rw [← sub_eq_add_neg]
    linarith only [h₁, h₂]
  refine ⟨⟨(lower hmR).trans rightLower, ?_⟩, ⟨(lower hmL).trans leftLower, ?_⟩⟩
  · have h := support (t + u) t
    rw [show t - (t + u) = -u by ring] at h
    have hm := mul_nonneg hu.le hl.le
    change regTangent μ t (b t) u ≤ u * regDerivativeMass b t u
    unfold regTangent regDerivativeMass
    linarith only [h, hm]
  · have h := support (t - u) t
    rw [show t - (t - u) = u by ring] at h
    have hm := mul_nonneg hu.le hr.le
    change regTangent μ t (b t) (-u) ≤ u * regDerivativeMass b t u
    unfold regTangent regDerivativeMass
    rw [← sub_eq_add_neg]
    linarith only [h, hm]

/-- The extra increment on each side compares with the inner increment on
that side, at the common endpoint. -/
private theorem reg_derivativeMass_double {b : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hadj : ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
      b t - b (t - u) ≤ K * (b (t + u) - b t) ∧
      b (t + u) - b t ≤ K * (b t - b (t - u)))
    {t u : ℝ} (hu : 0 < u) (htl : -(3 / 2 : ℝ) ≤ t - 2 * u) (htr : t + 2 * u ≤ 3 / 2) :
    (1 + K⁻¹) * regDerivativeMass b t u ≤ regDerivativeMass b t (2 * u) ∧
    regDerivativeMass b t (2 * u) ≤ (1 + K) * regDerivativeMass b t u := by
  obtain ⟨_, _, hl₁, hl₂⟩ :=
    hadj (t - u) u hu (by linarith only [htl]) (by linarith only [htr, hu])
  obtain ⟨_, _, hr₁, hr₂⟩ :=
    hadj (t + u) u hu (by linarith only [htl, hu]) (by linarith only [htr])
  rw [sub_add_cancel, show t - u - u = t - 2 * u by ring] at hl₁ hl₂
  rw [add_sub_cancel_right, show t + u + u = t + 2 * u by ring] at hr₁ hr₂
  have lower :
      K⁻¹ * (b (t + u) - b (t - u)) ≤
        b (t - u) - b (t - 2 * u) + (b (t + 2 * u) - b (t + u)) := by
    rw [inv_mul_eq_div, div_le_iff₀ hK]
    linarith only [hl₂, hr₁]
  unfold regDerivativeMass
  constructor
  · linarith only [lower]
  · linarith only [hl₁, hr₂]

private theorem reg_dyadic_iterate {f : ℝ → ℝ} {A B U : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ x : ℝ, 0 < x → x ≤ U → A * f x ≤ f (2 * x) ∧ f (2 * x) ≤ B * f x)
    {u : ℝ} (hu : 0 < u) (n : ℕ) (hn : (2 : ℝ) ^ n * u ≤ 2 * U) :
    A ^ n * f u ≤ f ((2 : ℝ) ^ n * u) ∧ f ((2 : ℝ) ^ n * u) ≤ B ^ n * f u := by
  induction n with
  | zero => simp only [pow_zero, one_mul, le_refl, and_self]
  | succ n ih =>
    have heq : (2 : ℝ) ^ (n + 1) * u = 2 * ((2 : ℝ) ^ n * u) := by
      rw [pow_succ]
      ring
    rw [heq] at hn ⊢
    have hv : 0 < (2 : ℝ) ^ n * u := by positivity
    have hvU : (2 : ℝ) ^ n * u ≤ U := by linarith only [hn]
    obtain ⟨hlo, hhi⟩ := ih (by linarith only [hvU, hv])
    obtain ⟨hlo', hhi'⟩ := hstep _ hv hvU
    rw [pow_succ, pow_succ, mul_comm (A ^ n) A, mul_comm (B ^ n) B, mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left hlo hA).trans hlo',
      hhi'.trans (mul_le_mul_of_nonneg_left hhi hB)⟩

private theorem reg_rpow_dyadic (x p : ℝ) (n : ℕ) (h : (2 : ℝ) ^ p = x) :
    ((2 : ℝ) ^ n) ^ p = x ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h, Real.rpow_natCast]

/-- Bracket the ratio of radii by consecutive powers of two. At most one
dyadic step reaches past the cutoff, and it starts within the cutoff. -/
private theorem reg_powers_of_doubling {f : ℝ → ℝ} {A B U : ℝ}
    (hA : 2 < A) (hAB : A ≤ B) (hf : MonotoneOn f (Ioi 0))
    (hstep : ∀ x : ℝ, 0 < x → x ≤ U → A * f x ≤ f (2 * x) ∧ f (2 * x) ≤ B * f x) :
    let p := Real.logb 2 A
    let P := Real.logb 2 B
    1 < p ∧ p ≤ P ∧ ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ U → 0 ≤ f u →
      (v / u) ^ p / A * f u ≤ f v ∧ f v ≤ B * (v / u) ^ P * f u := by
  let p := Real.logb 2 A
  let P := Real.logb 2 B
  have hApos : 0 < A := by linarith only [hA]
  have hBpos := hApos.trans_le hAB
  have htwo : (1 : ℝ) < 2 := by norm_num
  have h₂p : (2 : ℝ) ^ p = A := Real.rpow_logb (by norm_num) (by norm_num) hApos
  have h₂P : (2 : ℝ) ^ P = B := Real.rpow_logb (by norm_num) (by norm_num) hBpos
  have hp : 1 < p := (Real.rpow_lt_rpow_left_iff htwo).mp (by rwa [Real.rpow_one, h₂p])
  have hpP : p ≤ P := (Real.rpow_le_rpow_left_iff htwo).mp (by rwa [h₂p, h₂P])
  refine ⟨hp, hpP, fun u v hu huv hvU hfu => ?_⟩
  have hv := hu.trans_le huv
  have hratio : 1 ≤ v / u := (one_le_div₀ hu).mpr huv
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hratio htwo
  have hw : (2 : ℝ) ^ n * u ≤ v := (le_div_iff₀ hu).mp hn
  have hz : v ≤ (2 : ℝ) ^ (n + 1) * u := (div_le_iff₀ hu).mp hn'.le
  have hzu : (2 : ℝ) ^ (n + 1) * u ≤ 2 * U := by
    rw [pow_succ]
    linarith only [hw, hvU]
  have hnU : (2 : ℝ) ^ n * u ≤ 2 * U := by linarith only [hw, hvU, hv]
  have hpnon := (zero_lt_one.trans hp).le
  have hPnon := hpnon.trans hpP
  constructor
  · have he := Real.rpow_le_rpow (by positivity : 0 ≤ v / u) hn'.le hpnon
    rw [reg_rpow_dyadic A p (n + 1) h₂p, pow_succ, mul_comm] at he
    calc
      (v / u) ^ p / A * f u ≤ A ^ n * f u :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hApos).mpr (by simpa only [mul_comm] using he)) hfu
      _ ≤ f ((2 : ℝ) ^ n * u) := (reg_dyadic_iterate hApos.le hBpos.le hstep hu n hnU).1
      _ ≤ f v := hf (by change 0 < _; positivity) hv hw
  · have he := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ n) hn hPnon
    rw [reg_rpow_dyadic B P n h₂P] at he
    calc
      f v ≤ f ((2 : ℝ) ^ (n + 1) * u) := hf hv (by change 0 < _; positivity) hz
      _ ≤ B ^ (n + 1) * f u := (reg_dyadic_iterate hApos.le hBpos.le hstep hu (n + 1) hzu).2
      _ ≤ B * (v / u) ^ P * f u := by
        rw [pow_succ, mul_comm (B ^ n) B]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hBpos.le) hfu

theorem profileScale_secondDiff_bounds_of_adjacent (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) {K : ℝ} (hK : 1 ≤ K)
    (hadj : ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      let b := deriv (slopeCost μ)
      0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
      b t - b (t - u) ≤ K * (b (t + u) - b t) ∧
      b (t + u) - b t ≤ K * (b t - b (t - u))) :
    ∃ p P a c C : ℝ, 1 < p ∧ p ≤ P ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, |t| ≤ 11 / 8 →
        (∀ u : ℝ, 0 < u → u ≤ 1 / 16 →
          let b := deriv (slopeCost μ) t
          0 < secondDiff μ t u ∧
          a * secondDiff μ t u ≤ regTangent μ t b u ∧
          regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
          a * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
          regTangent μ t b (-u) ≤ 2 * secondDiff μ t u ∧
          a * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤ secondDiff μ t u ∧
          secondDiff μ t u ≤ u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 / 16 →
          c * (v / u) ^ p * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ P * secondDiff μ t u) := by
  let b := deriv (slopeCost μ)
  let a := 1 / (2 * (1 + K) ^ 2)
  let A := 2 * (1 + K⁻¹)
  let B := 2 * (1 + K)
  have hKpos := zero_lt_one.trans_le hK
  have ha : 0 < a := div_pos zero_lt_one (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only
  [hK])))
  have hA : 2 < A := by
    dsimp only [A]
    linarith only [inv_pos.mpr hKpos]
  have hAB : A ≤ B := by
    dsimp only [A, B]
    linarith only [(inv_le_one_of_one_le₀ hK : K⁻¹ ≤ 1), hK]
  have hApos : 0 < A := by linarith only [hA]
  have hBpos := hApos.trans_le hAB
  have hb : Monotone b := by
    intro x y hxy
    exact (slopeCost_convexOn μ).monotoneOn_deriv (fun z _ => hd z) (mem_univ _) (mem_univ _) hxy
  let f (t u : ℝ) := u * regDerivativeMass b t u
  have hfmono (t : ℝ) : MonotoneOn (f t) (Ioi 0) := by
    intro u hu v _ huv
    have hm : 0 ≤ regDerivativeMass b t u := sub_nonneg.mpr (hb (by
      have hu' : 0 < u := hu
      linarith only [hu']))
    exact mul_le_mul huv (reg_derivativeMass_mono hb t huv) hm (by exact hu.le.trans huv)
  have hstep (t : ℝ) (ht : |t| ≤ 11 / 8) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 16) :
      A * f t u ≤ f t (2 * u) ∧ f t (2 * u) ≤ B * f t u := by
    obtain ⟨hlt, hrt⟩ := abs_le.mp ht
    obtain ⟨hl, hh⟩ := reg_derivativeMass_double hKpos hadj hu
      (show -(3 / 2 : ℝ) ≤ t - 2 * u by linarith only [hlt, hu'])
      (show t + 2 * u ≤ 3 / 2 by linarith only [hrt, hu'])
    dsimp only [A, B, f]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * u by positivity)],
      by linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * u by positivity)]⟩
  have hboth (t : ℝ) (ht : |t| ≤ 11 / 8) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 16) :
      (a * f t u ≤ regTangent μ t (b t) u ∧ regTangent μ t (b t) u ≤ f t u) ∧
      (a * f t u ≤ regTangent μ t (b t) (-u) ∧ regTangent μ t (b t) (-u) ≤ f t u) := by
    obtain ⟨hlt, hrt⟩ := abs_le.mp ht
    exact reg_tangent_bounds_of_increments μ hd hK hadj hu
      (by linarith only [hlt, hu']) (by linarith only [hrt, hu'])
  have htangent_add (t u : ℝ) :
      regTangent μ t (b t) u + regTangent μ t (b t) (-u) = 2 * secondDiff μ t u := by
    unfold regTangent secondDiff
    rw [← sub_eq_add_neg]
    ring
  have hdiff (t : ℝ) (ht : |t| ≤ 11 / 8) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 16) :
      a * f t u ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ f t u := by
    obtain ⟨⟨hl, hh⟩, ⟨hl', hh'⟩⟩ := hboth t ht u hu hu'
    exact ⟨by linarith only [htangent_add t u, hl, hl'], by linarith only [htangent_add t u, hh,
    hh']⟩
  let p := Real.logb 2 A
  let P := Real.logb 2 B
  obtain ⟨hp, hpP, _⟩ := reg_powers_of_doubling hA hAB (hfmono 0) (hstep 0 (by norm_num))
  refine ⟨p, P, a, a / A, B / a, hp, hpP, ha, div_pos ha hApos, div_pos hBpos ha, ?_⟩
  intro t ht
  constructor
  · intro u hu hu'
    obtain ⟨⟨hl, _⟩, ⟨hl', _⟩⟩ := hboth t ht u hu hu'
    obtain ⟨hlmass, hrmass, _, _⟩ := hadj t u hu
      (by linarith only [(abs_le.mp ht).1, hu']) (by linarith only [(abs_le.mp ht).2, hu'])
    have hm : 0 < f t u := mul_pos hu (by
      change 0 < b (t + u) - b (t - u)
      change 0 < b t - b (t - u) at hlmass
      change 0 < b (t + u) - b t at hrmass
      linarith only [hlmass, hrmass])
    obtain ⟨hfd, hdf⟩ := hdiff t ht u hu hu'
    have h₁ := (mul_le_mul_of_nonneg_left hdf ha.le).trans hl
    have h₂ := (mul_le_mul_of_nonneg_left hdf ha.le).trans hl'
    have hnon := secondDiff_nonneg μ t u
    have hnon' := mul_nonneg ha.le hnon
    exact ⟨(mul_pos ha hm).trans_le hfd, h₁, by linarith only [htangent_add t u, h₂, hnon'], h₂,
      by linarith only [htangent_add t u, h₁, hnon'], hfd, hdf⟩
  · intro u v hu huv hv'
    have hv := hu.trans_le huv
    have hu' := huv.trans hv'
    have hfu : 0 ≤ f t u := (secondDiff_nonneg μ t u).trans (hdiff t ht u hu hu').2
    obtain ⟨hl, hh⟩ :=
      (reg_powers_of_doubling hA hAB (hfmono t) (hstep t ht)).2.2 u v hu huv hv' hfu
    have hpu : 0 ≤ (v / u) ^ p / A := by positivity
    have hPv : 0 ≤ B * (v / u) ^ P := by positivity
    change (v / u) ^ p / A * f t u ≤ f t v at hl
    change f t v ≤ B * (v / u) ^ P * f t u at hh
    constructor
    · calc
        a / A * (v / u) ^ p * secondDiff μ t u = a * ((v / u) ^ p / A * secondDiff μ t u) := by ring
        _ ≤ a * ((v / u) ^ p / A * f t u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiff t ht u hu hu').2 hpu) ha.le
        _ ≤ a * f t v := mul_le_mul_of_nonneg_left hl ha.le
        _ ≤ secondDiff μ t v := (hdiff t ht v hv hv').1
    · calc
        secondDiff μ t v ≤ f t v := (hdiff t ht v hv hv').2
        _ ≤ B * (v / u) ^ P * f t u := hh
        _ ≤ B * (v / u) ^ P * (secondDiff μ t u / a) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mpr (by
            simpa only [mul_comm] using (hdiff t ht u hu hu').1)) hPv
        _ = B / a * (v / u) ^ P * secondDiff μ t u := by ring

end FPPCurvature
