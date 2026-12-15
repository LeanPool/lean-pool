/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent and intrinsic-scale powers

The adjacent derivative increments imply two-sided power bounds in the slope
chart. The scale equation transfers them to powers of the longitudinal length
in the corollary of regularity.tex, lines 226–243.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

section SlopeChart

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

private theorem reg_secondDiff_bounds_of_adjacent (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) {K : ℝ} (hK : 1 ≤ K)
    (hadj : ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      let b := deriv (slopeCost μ)
      0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
      b t - b (t - u) ≤ K * (b (t + u) - b t) ∧
      b (t + u) - b t ≤ K * (b t - b (t - u))) :
    ∃ p P a c C : ℝ, 1 < p ∧ p ≤ P ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, |t| ≤ 1 →
        (∀ u : ℝ, 0 < u → u ≤ 1 / 4 →
          let b := deriv (slopeCost μ) t
          a * secondDiff μ t u ≤ regTangent μ t b u ∧
          regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
          a * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
          regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 / 4 →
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
  have hstep (t : ℝ) (ht : |t| ≤ 1) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 4) :
      A * f t u ≤ f t (2 * u) ∧ f t (2 * u) ≤ B * f t u := by
    obtain ⟨hlt, hrt⟩ := abs_le.mp ht
    obtain ⟨hl, hh⟩ := reg_derivativeMass_double hKpos hadj hu
      (show -(3 / 2 : ℝ) ≤ t - 2 * u by linarith only [hlt, hu'])
      (show t + 2 * u ≤ 3 / 2 by linarith only [hrt, hu'])
    dsimp only [A, B, f]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * u by positivity)],
      by linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * u by positivity)]⟩
  have hboth (t : ℝ) (ht : |t| ≤ 1) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 4) :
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
  have hdiff (t : ℝ) (ht : |t| ≤ 1) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 4) :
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
    have hdf := (hdiff t ht u hu hu').2
    have h₁ := (mul_le_mul_of_nonneg_left hdf ha.le).trans hl
    have h₂ := (mul_le_mul_of_nonneg_left hdf ha.le).trans hl'
    have hnon := secondDiff_nonneg μ t u
    have hnon' := mul_nonneg ha.le hnon
    exact ⟨h₁, by linarith only [htangent_add t u, h₂, hnon'], h₂,
      by linarith only [htangent_add t u, h₁, hnon']⟩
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

end SlopeChart

section LengthScale

private noncomputable def regScaleExponent (p : ℝ) : ℝ := (p - 1) / (2 * p - 1)

private theorem reg_scaleExponent_bounds {p P : ℝ} (hp : 1 < p) (hpP : p ≤ P) :
    0 < regScaleExponent p ∧ regScaleExponent p ≤ regScaleExponent P ∧
      regScaleExponent P < 1 / 2 := by
  have hp' : 0 < 2 * p - 1 := by linarith only [hp]
  have hP' : 0 < 2 * P - 1 := by linarith only [hp, hpP]
  unfold regScaleExponent
  refine ⟨div_pos (sub_pos.mpr hp) hp', (div_le_div_iff₀ hp' hP').mpr ?_, (div_lt_iff₀ hP').mpr ?_⟩
  · linarith only [hpP]
  · linarith only

/-- Solve either orientation of the power inequality obtained from the scale equation. -/
private theorem reg_scale_power_algebra {p c x y : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) :
    let a := c ^ (2 * p - 1)⁻¹
    let β := regScaleExponent p
    (c * (x / y ^ 2) ^ p ≤ x / y ↔ a * x ^ β ≤ y) ∧
    (x / y ≤ c * (x / y ^ 2) ^ p ↔ y ≤ a * x ^ β) := by
  let k := 2 * p - 1
  let a := c ^ k⁻¹
  let β := regScaleExponent p
  have hk : 0 < k := by dsimp only [k]; linarith only [hp]
  have hq : 0 < x / y ^ 2 := div_pos hx (pow_pos hy _)
  have hd : 0 < x / y := div_pos hx hy
  have hqpow := Real.rpow_pos_of_pos hq p
  have hq' := mul_pos hc hqpow
  have ha := Real.rpow_pos_of_pos hc k⁻¹
  have hxp := Real.rpow_pos_of_pos hx β
  have hz := mul_pos ha hxp
  have hlog :
      Real.log (c * (x / y ^ 2) ^ p) - Real.log (x / y) =
        k * (Real.log (a * x ^ β) - Real.log y) := by
    rw [Real.log_mul hc.ne' hqpow.ne', Real.log_rpow hq, Real.log_div hx.ne' (pow_pos hy _).ne',
      Real.log_pow, Real.log_div hx.ne' hy.ne', Real.log_mul ha.ne' hxp.ne', Real.log_rpow hx]
    rw [Real.log_rpow hc]
    have hβ : k * β = p - 1 := by
      unfold β regScaleExponent
      exact mul_div_cancel₀ _ (show 2 * p - 1 ≠ 0 from hk.ne')
    have hk' : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
    simp only [mul_sub, mul_add, ← mul_assoc, hk', hβ, one_mul]
    dsimp only [k]
    push_cast
    ring
  change (_ ↔ a * x ^ β ≤ y) ∧ (_ ↔ y ≤ a * x ^ β)
  constructor
  · rw [← Real.log_le_log_iff hq' hd, ← Real.log_le_log_iff hz hy]
    constructor
    · intro h
      have hh := sub_nonpos.mpr h
      rw [hlog] at hh
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hk)
    · intro h
      exact sub_nonpos.mp (hlog ▸ mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h))
  · rw [← Real.log_le_log_iff hd hq', ← Real.log_le_log_iff hy hz]
    constructor
    · intro h
      have hh := sub_nonneg.mpr h
      rw [hlog] at hh
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hk).mp hh)
    · intro h
      exact sub_nonneg.mp (hlog ▸ mul_nonneg hk.le (sub_nonneg.mpr h))

private theorem reg_displacement_le_of_scale_upper (μ : PtNorm 1) {C ξ : ℝ}
    {s t : ℝ} (hs : 0 < s)
    (hupper : scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ)) :
    scaleR μ s t ^ 2 / s ≤ C ^ 2 * s ^ (-(2 * ξ)) := by
  have hR := (Provider.scaleR_spec μ hs t).1
  calc
    scaleR μ s t ^ 2 / s ≤ (C * s ^ ((1 : ℝ) / 2 - ξ)) ^ 2 / s :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hR.le hupper 2) hs.le
    _ = C ^ 2 * ((s ^ ((1 : ℝ) / 2 - ξ)) ^ 2 / s) := by rw [mul_pow, mul_div_assoc]
    _ = C ^ 2 * s ^ (-(2 * ξ)) := by
      congr 1
      rw [← Real.rpow_natCast (s ^ ((1 : ℝ) / 2 - ξ)) 2, ← Real.rpow_mul hs.le,
        show s ^ (((1 : ℝ) / 2 - ξ) * (2 : ℕ)) / s =
          s ^ (((1 : ℝ) / 2 - ξ) * (2 : ℕ)) / s ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hs]
      congr 1
      norm_num
      ring

/-- The wide-chart upper power bound makes the intrinsic displacement
uniformly small at large lengths. -/
private theorem reg_exists_displacement_cutoff (μ : PtNorm 1) {C ξ U : ℝ}
    (hξ : 0 < ξ) (hU : 0 < U)
    (hupper : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, L ≤ s → scaleR μ s t ^ 2 / s ≤ U := by
  have htend : Tendsto (fun s : ℝ => C ^ 2 * s ^ (-(2 * ξ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) hξ)).const_mul (C ^ 2)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hU))
  refine ⟨max 1 L, le_max_left .., fun t ht s hs => ?_⟩
  have hs₁ := (le_max_left 1 L).trans hs
  have hbound : C ^ 2 * s ^ (-(2 * ξ)) < U := hL s ((le_max_right 1 L).trans hs)
  exact (reg_displacement_le_of_scale_upper μ (zero_lt_one.trans_le hs₁)
    (hupper t ht s hs₁)).trans hbound.le

private theorem reg_scaleR_powers_of_displacement (μ : PtNorm 1) {p P c C r s t U : ℝ}
    (hp : 1 < p) (hP : 1 < P) (hc : 0 < c) (hC : 0 < C) (hr : 0 < r) (hrs : r ≤ s)
    (hru : scaleR μ r t ^ 2 / r ≤ U)
    (hpower : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ U →
      c * (v / u) ^ p * secondDiff μ t u ≤ secondDiff μ t v ∧
      secondDiff μ t v ≤ C * (v / u) ^ P * secondDiff μ t u) :
    c ^ (2 * p - 1)⁻¹ * (s / r) ^ regScaleExponent p * scaleR μ r t ≤ scaleR μ s t ∧
    scaleR μ s t ≤ C ^ (2 * P - 1)⁻¹ * (s / r) ^ regScaleExponent P * scaleR μ r t := by
  let Rr := scaleR μ r t
  let Rs := scaleR μ s t
  let ur := Rr ^ 2 / r
  let us := Rs ^ 2 / s
  have hs := hr.trans_le hrs
  obtain ⟨hRr, heqr⟩ := Provider.scaleR_spec μ hr t
  obtain ⟨hRs, heqs⟩ := Provider.scaleR_spec μ hs t
  change 0 < Rr at hRr
  change 0 < Rs at hRs
  have hUr : secondDiff μ t ur = Rr / r := (eq_div_iff hr.ne').mpr (by simpa only [mul_comm] using
  heqr)
  have hUs : secondDiff μ t us = Rs / s := (eq_div_iff hs.ne').mpr (by simpa only [mul_comm] using
  heqs)
  have husing : us ≤ ur := by
    have hh := pow_le_pow_left₀ hRs.le (scaleR_le_sqrt_mul μ hr hrs t) 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hs.le hr.le)] at hh
    change Rs ^ 2 ≤ s / r * Rr ^ 2 at hh
    change Rs ^ 2 / s ≤ Rr ^ 2 / r
    rw [div_le_iff₀ hs]
    calc
      Rs ^ 2 ≤ s / r * Rr ^ 2 := hh
      _ = (Rr ^ 2 / r) * s := by ring
  have hus : 0 < us := by positivity
  obtain ⟨hl, hh⟩ := hpower us ur hus husing hru
  have hx := div_pos hs hr
  have hy := div_pos hRs hRr
  have hdu : 0 < secondDiff μ t us := hUs ▸ div_pos hRs hs
  rw [← le_div_iff₀ hdu] at hl
  rw [← div_le_iff₀ hdu] at hh
  have hratio : secondDiff μ t ur / secondDiff μ t us = (s / r) / (Rs / Rr) := by
    rw [hUr, hUs]
    field_simp [hr.ne', hs.ne', hRs.ne', hRr.ne']
  have huRatio : ur / us = (s / r) / (Rs / Rr) ^ 2 := by
    dsimp only [ur, us]
    field_simp [hr.ne', hs.ne', hRs.ne', hRr.ne']
  rw [hratio, huRatio] at hl hh
  exact ⟨(le_div_iff₀ hRr).mp ((reg_scale_power_algebra hp hc hx hy).1.mp hl),
    (div_le_iff₀ hRr).mp ((reg_scale_power_algebra hP hC hx hy).2.mp hh)⟩

/-- Split the length comparison at the cutoff clamped to `[r, s]`. On the
initial segment, monotonicity and the square-root bound control the scale.
On the final segment, either the large-length bounds apply or its length
ratio equals one. -/
private theorem reg_scaleR_powers_extend (μ : PtNorm 1) {α β c C L : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hL : 1 ≤ L)
    (htail : ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, L ≤ r → r ≤ s →
      c * (s / r) ^ α * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ C * (s / r) ^ β * scaleR μ r t) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c' * (s / r) ^ α * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ C' * (s / r) ^ β * scaleR μ r t := by
  have hLpos := zero_lt_one.trans_le hL
  let c₀ := min 1 c
  let C₀ := max 1 C
  have hc₀ : 0 < c₀ := lt_min zero_lt_one hc
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left ..)
  have hLα := Real.rpow_pos_of_pos hLpos α
  have hLsq := Real.sqrt_pos.mpr hLpos
  refine ⟨c₀ / L ^ α, C₀ * Real.sqrt L, div_pos hc₀ hLα, mul_pos hC₀ hLsq, ?_⟩
  intro t ht r s hr hrs
  let q := min s (max r L)
  have hrq : r ≤ q := le_min hrs (le_max_left ..)
  have hqs : q ≤ s := min_le_left ..
  have hrpos := zero_lt_one.trans_le hr
  have hqpos := hrpos.trans_le hrq
  have hspos := hqpos.trans_le hqs
  have hRr := (Provider.scaleR_spec μ hrpos t).1
  have hRq := (Provider.scaleR_spec μ hqpos t).1
  have hsq := div_pos hspos hqpos
  have hqr := div_pos hqpos hrpos
  have hqrL : q / r ≤ L := by
    by_cases h : L ≤ r
    · have hq : q = r := by dsimp only [q]; rw [max_eq_left h, min_eq_right hrs]
      rwa [hq, div_self hrpos.ne']
    · exact (div_le_self hqpos.le hr).trans ((min_le_right s (max r L)).trans_eq (max_eq_right
    (le_of_not_ge h)))
  have hshort : scaleR μ q t ≤ Real.sqrt L * scaleR μ r t :=
    (scaleR_le_sqrt_mul μ hrpos hrq t).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqrL) hRr.le)
  have hlong : c₀ * (s / q) ^ α * scaleR μ q t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ C₀ * (s / q) ^ β * scaleR μ q t := by
    by_cases h : L ≤ q
    · obtain ⟨hl, hh⟩ := htail t ht q s h hqs
      exact ⟨(mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right 1 c) (Real.rpow_nonneg hsq.le _)) hRq.le).trans
        hl,
        hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hsq.le _)) hRq.le)⟩
    · have hsL : s < L := lt_of_not_ge (fun h' => h (le_min h' (le_max_right r L)))
      have heq : q = s := min_eq_left (hsL.le.trans (le_max_right r L))
      simp only [← heq, div_self hqpos.ne', Real.one_rpow, mul_one]
      exact ⟨mul_le_of_le_one_left hRq.le (min_le_left 1 c),
        le_mul_of_one_le_left hRq.le (le_max_left 1 C)⟩
  have hprod : s / r = (s / q) * (q / r) := by field_simp [hrpos.ne', hqpos.ne']
  have hsmallα : (q / r) ^ α / L ^ α ≤ 1 :=
    (div_le_one hLα).mpr (Real.rpow_le_rpow hqr.le hqrL hα.le)
  have hlargeβ : (s / q) ^ β ≤ (s / r) ^ β :=
    Real.rpow_le_rpow hsq.le (div_le_div_of_nonneg_left hspos.le hrpos hrq) hβ.le
  constructor
  · calc
      c₀ / L ^ α * (s / r) ^ α * scaleR μ r t =
          c₀ * (s / q) ^ α * ((q / r) ^ α / L ^ α * scaleR μ r t) := by
            rw [hprod, Real.mul_rpow hsq.le hqr.le]
            ring
      _ ≤ c₀ * (s / q) ^ α * scaleR μ q t := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hRr.le hsmallα).trans (scaleR_mono μ hrpos hrq t)) (by positivity)
      _ ≤ scaleR μ s t := hlong.1
  · calc
      scaleR μ s t ≤ C₀ * (s / q) ^ β * scaleR μ q t := hlong.2
      _ ≤ C₀ * (s / r) ^ β * (Real.sqrt L * scaleR μ r t) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlargeβ hC₀.le) hshort hRq.le (by positivity)
      _ = C₀ * Real.sqrt L * (s / r) ^ β * scaleR μ r t := by ring

end LengthScale

/-- Corollary of the adjacent-increment and wide-chart scale estimates. -/
theorem reg_tangent_and_scale_powers_of_atom_lt_half_of_inputs
    (h_exists_reg_adjacent_deriv_increments_of_atom_lt_half : ∀ (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
          ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
            let b := deriv (slopeCost μ)
            0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
            b t - b (t - u) ≤ C * (b (t + u) - b t) ∧
            b (t + u) - b t ≤ C * (b t - b (t - u)))
    (h_reg_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
            ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
              c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
              scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p₀ P₀ β₀ β₁ c C u₀ : ℝ,
      1 < p₀ ∧ p₀ ≤ P₀ ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 1 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          let b := deriv (slopeCost μ) t
          c * secondDiff μ t u ≤ regTangent μ t b u ∧
          regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
          regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ P₀ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t) := by
  obtain ⟨hd, _, K, hK, hadj⟩ :=
    h_exists_reg_adjacent_deriv_increments_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨p, Q, a, c, C, hp, hpQ, ha, hc, hC, hchart⟩ :=
    reg_secondDiff_bounds_of_adjacent μ hd hK hadj
  obtain ⟨_, D, ξ, _, _, hξ, _, hwide⟩ := h_reg_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  have hU : 0 < (1 / 4 : ℝ) := by norm_num
  obtain ⟨L, hL, hcut⟩ := reg_exists_displacement_cutoff μ (C := D) hξ hU
    (fun t ht s hs => (hwide t (ht.trans (by norm_num)) s s hs le_rfl).2.2.2)
  obtain ⟨hβ₀, hβ, hβ₁⟩ := reg_scaleExponent_bounds hp hpQ
  have hβ₁pos := hβ₀.trans_le hβ
  have hcp : 0 < c ^ (2 * p - 1)⁻¹ := Real.rpow_pos_of_pos hc _
  obtain ⟨c', C', hc', hC', hscale⟩ := reg_scaleR_powers_extend μ hβ₀ hβ₁pos hcp hL
    (fun t ht r s hr hrs => reg_scaleR_powers_of_displacement μ hp (hp.trans_le hpQ) hc hC
      (zero_lt_one.trans_le (hL.trans hr)) hrs (hcut t ht r hr) (hchart t ht).2)
  let c₀ := min a (min c c')
  let C₀ := max C C'
  have hc₀a : c₀ ≤ a := min_le_left ..
  have hc₀c : c₀ ≤ c := (min_le_right a (min c c')).trans (min_le_left c c')
  have hc₀c' : c₀ ≤ c' := (min_le_right a (min c c')).trans (min_le_right c c')
  refine ⟨p, Q, regScaleExponent p, regScaleExponent Q, c₀, C₀, 1 / 4,
    hp, hpQ, hβ₀, hβ, hβ₁, lt_min ha (lt_min hc hc'), hC.trans_le (le_max_left ..), hU, ?_⟩
  intro t ht
  obtain ⟨htangent, hpower⟩ := hchart t ht
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hu'
    obtain ⟨hl, hh, hl', hh'⟩ := htangent u hu hu'
    have h := mul_le_mul_of_nonneg_right hc₀a (secondDiff_nonneg μ t u)
    exact ⟨h.trans hl, hh, h.trans hl', hh'⟩
  · intro u v hu huv hv'
    obtain ⟨hl, hh⟩ := hpower u v hu huv hv'
    have hnon := secondDiff_nonneg μ t u
    have hratio : 0 ≤ v / u := div_nonneg (hu.trans_le huv).le hu.le
    exact ⟨(mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₀c (Real.rpow_nonneg hratio _)) hnon).trans hl,
      hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C C') (Real.rpow_nonneg hratio _)) hnon)⟩
  · intro r s hr hrs
    obtain ⟨hl, hh⟩ := hscale t ht r s hr hrs
    have hRr := (Provider.scaleR_spec μ (zero_lt_one.trans_le hr) t).1.le
    have hratio : 0 ≤ s / r := div_nonneg (zero_le_one.trans (hr.trans hrs)) (zero_le_one.trans hr)
    exact ⟨(mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₀c' (Real.rpow_nonneg hratio _)) hRr).trans hl,
      hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C C') (Real.rpow_nonneg hratio _)) hRr)⟩

end FPPLattice
