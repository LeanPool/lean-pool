/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorActivate.Defs
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
public import LeanPool.FPPFluctuations.Lattice.CorFill.Good
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
import LeanPool.FPPFluctuations.Lattice.CorActivate.Core
import LeanPool.FPPFluctuations.Lattice.CorActivate.Geometry
import LeanPool.FPPFluctuations.Lattice.CorActivate.Probability
import LeanPool.FPPFluctuations.Lattice.CorActivate.Tail
import LeanPool.FPPFluctuations.Lattice.CorActivate.Translate
import LeanPool.FPPFluctuations.Lattice.CorActivate.Walk
import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorChart.Tube
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorCross
import LeanPool.FPPFluctuations.Lattice.CorCross.Geometry
import LeanPool.FPPFluctuations.Lattice.CorFill.ChainCount
import LeanPool.FPPFluctuations.Lattice.LocTest.Tail
import LeanPool.FPPFluctuations.Lattice.StrictCmp.Geodesic
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationADH
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.MeasureTheory.Measure.Real
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Activation of a regular contact with a bad-chain tail for the same fine tests
(corridors.tex, lines 332–339 and 405–457), with prescribed short secants
as in power.tex, lines 728–736. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem corActivate_exists_chart_norm_bounds (μ : PtNorm 1) :
    ∃ m B : ℝ, 0 < m ∧ 0 < B ∧ ∀ k : ℤ, |k| ≤ 1 → ∀ z : Vertex 1,
      m * corRadius k z ≤ μ.val (point z) ∧ μ.val (point z) ≤ B * corRadius k z := by
  obtain ⟨a, A, ha, hA, hnorm⟩ := PtNorm.exists_bounds μ
  refine ⟨a / 2, 3 * A, by positivity, by positivity, fun k hk z => ⟨?_, ?_⟩⟩
  · have H := corCross_radius_le_norm hk (point z)
    rw [corPointRadius_point] at H
    nlinarith only [mul_le_mul_of_nonneg_left H ha.le, (hnorm (point z)).1]
  · have H := strictCmp_norm_point_le_l1Dist z
    rw [l1Dist_zero_eq] at H
    have H' : ‖point z‖ ≤ (l1Norm z : ℝ) := H
    have hrad : (l1Norm z : ℝ) ≤ 3 * (corRadius k z : ℝ) := by
      exact_mod_cast cor_l1Norm_le hk z
    exact (hnorm _).2.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left (H'.trans hrad) hA.le])

private theorem corActivate_norm_separation {μ : PtNorm 1} {k : ℤ}
    {m B h : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hnorm : ∀ z : Vertex 1, m * corRadius k z ≤ μ.val (point z) ∧
      μ.val (point z) ≤ B * corRadius k z)
    {K l : ℕ} (_hK : 3 ≤ K) (hKl : 6 * B + 1 < m * ((K : ℝ) - 3))
    (hl : 0 < l) (hh : h ≤ l) {x a b v w : Vertex 1}
    (ha : a ∈ corBox k x (3 * l)) (hb : b ∈ corBox k x (3 * l))
    (hv : v ∈ corBox k x (3 * l)) (hw : corRadius k (w - x) = K * l) :
    μ.val (point (b - a)) < μ.val (point (w - v)) - h := by
  have hrad : (corRadius k (b - a) : ℝ) ≤ 6 * l := by
    exact_mod_cast show corRadius k (b - a) ≤ 6 * l from
      (corCoarse_chord_radius_le ha hb).trans (by omega)
  have Hv : (corRadius k (v - x) : ℝ) ≤ 3 * l := by
    exact_mod_cast (show corRadius k (v - x) ≤ 3 * l from hv)
  have H := corCoarse_radius_sub_le_add k x v w
  rw [hw] at H
  have H' : (K : ℝ) * l ≤ corRadius k (w - v) + corRadius k (v - x) := by exact_mod_cast H
  have hrad' : ((K : ℝ) - 3) * l ≤ corRadius k (w - v) := by linarith only [H', Hv]
  nlinarith only [(hnorm (b - a)).2, (hnorm (w - v)).1, hh,
    mul_le_mul_of_nonneg_left hrad hB, mul_le_mul_of_nonneg_left hrad' hm.le,
    mul_lt_mul_of_pos_right hKl (Nat.cast_pos.mpr hl : 0 < (l : ℝ))]

/-- Upgrade the one-vertex estimate to a chain estimate at its fixed fine-test radii
and threshold. The counting argument is the one in `cor_measure_badChain_le`. -/
private theorem corActivate_badChain_tail_of_not_good_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1)
    {K K' : ℕ} (hKK' : K < K') {U C₀ c₀ D₀ : ℝ}
    (hC₀ : 2 ≤ C₀) (hc₀ : 0 < c₀) (hD₀ : 1 ≤ D₀)
    (hgood : ∀ (k N : ℤ), |k| ≤ 1 → ∀ (L h : ℝ), 2 ≤ L → C₀ * L ^ D₀ ≤ h →
      let ℓ := ⌈L * h⌉₊
      10 * (ℓ : ℤ) ≤ N → ∀ x : Vertex 1, corInStrip k 0 N x →
        P {ω | ¬corGood P μ k N x (K * ℓ) (K' * ℓ) h (U * h) ω} ≤
          ENNReal.ofReal (C₀ * Real.exp (-(c₀ * h / L ^ D₀)))) :
    ∃ C c D : ℝ, 2 ≤ C ∧ 0 < c ∧ 1 ≤ D ∧
      ∀ (k N : ℤ), |k| ≤ 1 → ∀ (L h : ℝ), 2 ≤ L → C * L ^ D ≤ h →
      let ℓ := ⌈L * h⌉₊
      10 * (ℓ : ℤ) ≤ N → ∀ (p : Vertex 1) (R : ℕ), 100 * ℓ ≤ R →
        let A : Set (Config 1) :=
          {ω | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω}
        MeasurableSet A ∧
        (∀ ω ξ : Config 1, (∀ e ∈ corInternalEdges (corBox k p ((K' + 2) * R)),
            ω e = ξ e) → (ω ∈ A ↔ ξ ∈ A)) ∧
        P A ≤ ENNReal.ofReal (C * Real.exp (-(c * R / L ^ D))) := by
  let J := (2 * (K' : ℝ) + 3)^2
  let D := 2 * D₀ + 2
  let c := c₀ / (32 * J)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₄ : 0 < c₀ / 4 := by positivity
  obtain ⟨H, hH⟩ := eventually_atTop.mp
    (locTest_eventually_power_mul_exp_le (q := 1 / 2) (by norm_num) hc₄ 4)
  let a := 4 * Real.log (25 * C₀) / c₀
  let b := 4 * J * Real.log 36 / c₀
  let C := max 361 (max C₀ (max H (max (a^2) (b^2))))
  have hC : 361 ≤ C := le_max_left ..
  have hCC₀ : C₀ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hCH : H ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hCa : a^2 ≤ C := (le_max_left ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hCb : b^2 ≤ C := (le_max_right ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hD : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨C, c, D, by linarith, hc, hD, ?_⟩
  intro k N hk L h hL hh ℓ hN p R hR A
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  have hDpow : 1 ≤ L ^ D := Real.one_le_rpow hL₁ (by linarith)
  have hCh : C ≤ h := (le_mul_of_one_le_right (by linarith) hDpow).trans hh
  have hh₁ : 1 ≤ h := by linarith
  have hh₀ : 0 < h := by linarith
  have hbase : C₀ * L ^ D₀ ≤ h := (mul_le_mul hCC₀ (Real.rpow_le_rpow_of_exponent_le hL₁
    (by dsimp only [D]; linarith)) (by positivity) (by linarith)).trans hh
  have hLh : L ≤ h := by
    have hl := Real.rpow_le_rpow_of_exponent_le hL₁ hD
    rw [Real.rpow_one] at hl
    exact hl.trans ((le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ C)).trans hh)
  have hell : (ℓ : ℝ) ≤ 2 * L * h := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hL₀.le hh₀.le)
    dsimp only [ℓ]
    nlinarith only [hceil, hh₁, le_mul_of_one_le_left hh₀.le hL₁]
  have hℓ : 0 < ℓ := by
    have h := (mul_pos hL₀ hh₀).trans_le (Nat.le_ceil (L * h))
    exact_mod_cast h
  have hsqrtL : L ^ D₀ ≤ Real.sqrt h := by
    apply (Real.le_sqrt (by positivity) hh₀.le).mpr
    rw [sq, ← Real.rpow_add hL₀]
    exact (Real.rpow_le_rpow_of_exponent_le hL₁ (by dsimp only [D]; linarith)).trans
      ((le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ C)).trans hh)
  have hsqrth : Real.sqrt h ≤ h / L ^ D₀ := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _)
      _ = h := Real.mul_self_sqrt hh₀.le
  let v := c₀ / 2 * (h / L ^ D₀)
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hmark t : P (corFillTileMark P μ k N ℓ (K * ℓ) (K' * ℓ) h (U * h) t) ≤
      ENNReal.ofReal (Real.exp (-v)) := by
    refine (corFill_measure_tileMark_le P μ t hℓ fun x hx =>
      hgood k N hk L h hL hbase hN x hx).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpoly : (2 * (ℓ : ℝ) + 1)^2 ≤ 25 * h^4 := by
      rw [show (25 : ℝ) * h^4 = (5 * h^2)^2 by ring]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [hell, mul_le_mul_of_nonneg_right hLh hh₀.le, one_le_pow₀ hh₁ (n := 2)]
    have ha₀ : 0 ≤ a := by
      dsimp only [a]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hc₀.le
    have ha : a ≤ Real.sqrt h := (Real.le_sqrt ha₀ hh₀.le).mpr (hCa.trans hCh)
    have hlog : Real.log (25 * C₀) ≤ c₀ / 4 * Real.sqrt h := by
      have hh' := (div_le_iff₀ hc₀).mp ha
      linarith
    have habs : (25 * C₀) * Real.exp (-(c₀ / 4 * Real.sqrt h)) ≤ 1 := by
      rw [← Real.exp_log (by linarith : 0 < 25 * C₀), ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    have hpolyabs : h^4 * Real.exp (-(c₀ / 4 * Real.sqrt h)) ≤ 1 := by
      rw [Real.sqrt_eq_rpow]
      exact hH h (hCH.trans hCh)
    have hexponent : Real.exp (-(c₀ * h / L ^ D₀)) ≤
        Real.exp (-(c₀ / 4 * Real.sqrt h)) * Real.exp (-(c₀ / 4 * Real.sqrt h)) *
          Real.exp (-v) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh' := mul_le_mul_of_nonneg_left hsqrth hc₀.le
      dsimp only [v]
      rw [mul_div_assoc]
      linarith
    calc
      _ ≤ (25 * h^4) * (C₀ * (Real.exp (-(c₀ / 4 * Real.sqrt h)) *
          Real.exp (-(c₀ / 4 * Real.sqrt h)) * Real.exp (-v))) := by
        exact mul_le_mul hpoly (mul_le_mul_of_nonneg_left hexponent (by linarith))
          (by positivity) (by positivity)
      _ = ((25 * C₀) * Real.exp (-(c₀ / 4 * Real.sqrt h))) *
          (h^4 * Real.exp (-(c₀ / 4 * Real.sqrt h))) * Real.exp (-v) := by ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (mul_le_mul habs hpolyabs (by positivity) zero_le_one) (Real.exp_nonneg (-v))
  refine ⟨measurableSet_corBadChain .., ?_, ?_⟩
  · intro ω ξ he
    apply corBadChain_congr (Nat.mul_le_mul_right ℓ hKK'.le) _ he
    have hℓR : ℓ ≤ R := by omega
    simpa only [Nat.add_mul, add_comm] using Nat.add_le_add_right
      (Nat.mul_le_mul_left K' hℓR) (2 * R)
  have hprob := corFill_measure_badChain_le_of_tileMark F P hP μ hk hℓ hKK'.le hv p R hmark
  refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul hC (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith)
  let q := R / (4 * ℓ)
  change (q : ℝ) * Real.log 36 - v * ((q + 1 : ℝ) / J) ≤ -(c * R / L ^ D)
  have hb₀ : 0 ≤ b := by
    dsimp only [b]
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) hc₀.le
  have hb : b ≤ h / L ^ D₀ :=
    ((Real.le_sqrt hb₀ hh₀.le).mpr (hCb.trans hCh)).trans hsqrth
  have hentropy : Real.log 36 ≤ v / (2 * J) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh' := (div_le_iff₀ hc₀).mp hb
    dsimp only [b, v] at *
    linarith
  have hqR : R < (q + 1) * (4 * ℓ) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self q)
  have hqR' : (R : ℝ) ≤ (q + 1) * (4 * ℓ) := by exact_mod_cast hqR.le
  have hRcap : (R : ℝ) ≤ (q + 1) * (8 * L * h) := by
    refine hqR'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hscale : c * (R : ℝ) / L ^ D ≤ (v / (2 * J)) * (q + 1) := by
    have hD' : D₀ + 1 ≤ D := by dsimp only [D]; linarith
    calc
      _ ≤ c * (R : ℝ) / L ^ (D₀ + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hL₁ hD')
      _ ≤ c * ((q + 1) * (8 * L * h)) / L ^ (D₀ + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRcap hc.le) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hL₀, Real.rpow_one]
        dsimp only [c, v]
        field_simp
        ring
  have hqent := mul_le_mul_of_nonneg_left hentropy (Nat.cast_nonneg (α := ℝ) q)
  have hzero : 0 ≤ v / (2 * J) := by positivity
  rw [show v * ((q + 1 : ℝ) / J) = 2 * (v / (2 * J) * (q + 1)) by ring_nf]
  nlinarith only [hqent, hscale, hzero]

private theorem cor_activate_constant_bounds {Cf Cc cf B K U A C₀ g : ℝ}
    (hCf : 0 < Cf) (hCc : 0 < Cc) (hcf : 0 < cf) (hB : 0 < B) (hK : 0 ≤ K)
    (hU : 0 < U) (hA₀ : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hg₀ : 0 ≤ g) :
    let C := 10 + Cf + Cc + 100 * Cf / cf + 2 * B * K + U + A + (6 * C₀ + 1) + g
    10 ≤ C ∧ Cf ≤ C ∧ Cc ≤ C ∧ 100 * Cf / cf ≤ C ∧ 2 * B * K + U ≤ C ∧
      A ≤ C ∧ 6 * C₀ + 1 ≤ C ∧ g ≤ C := by
  intro C
  have hCf₀ : 0 ≤ Cf := by linarith only [hCf]
  have hCc₀ : 0 ≤ Cc := by linarith only [hCc]
  have hfMass : 0 ≤ 100 * Cf / cf := by positivity
  have hdiam : 0 ≤ 2 * B * K := by positivity
  have ht₀ : 0 ≤ 6 * C₀ := by positivity
  have hC : 10 ≤ C := by
    dsimp only [C]
    linarith only [hCf₀, hCc₀, hfMass, hdiam, hU, hA₀, ht₀, hg₀]
  have hCCf : Cf ≤ C := by
    dsimp only [C]
    linarith only [hCc₀, hfMass, hdiam, hU, hA₀, ht₀, hg₀]
  have hCCc : Cc ≤ C := by
    dsimp only [C]
    linarith only [hCf₀, hfMass, hdiam, hU, hA₀, ht₀, hg₀]
  have hScaleFill : 100 * Cf / cf ≤ C := by
    dsimp only [C]
    linarith only [hCf₀, hCc₀, hdiam, hU, hA₀, ht₀, hg₀]
  have hCerr : 2 * B * K + U ≤ C := by
    dsimp only [C]
    linarith only [hCf₀, hCc₀, hfMass, hA₀, ht₀, hg₀]
  have hCA : A ≤ C := by
    dsimp only [C]
    linarith only [hCf₀, hCc₀, hfMass, hdiam, hU, ht₀, hg₀]
  have hCt : 6 * C₀ + 1 ≤ C := by
    dsimp only [C]
    linarith only [hCf₀, hCc₀, hfMass, hdiam, hU, hA₀, hg₀]
  have hCg : g ≤ C := by
    dsimp only [C]
    linarith only [hCf₀, hCc₀, hfMass, hdiam, hU, hA₀, ht₀]
  exact ⟨hC, hCCf, hCCc, hScaleFill, hCerr, hCA, hCt, hCg⟩

private theorem cor_activate_scale_bounds {C Cf cf Cc Df Dc b L h : ℝ} {R : ℕ}
    (hC : 10 ≤ C) (hDf : 1 ≤ Df) (hcf : 0 < cf)
    (hCCf : Cf ≤ C) (hCCc : Cc ≤ C) (hScaleFill : 100 * Cf / cf ≤ C)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hL : 2 ≤ L)
    (hh : C * (L / b) ^ max Df Dc ≤ h) (hR : C * (⌈L * h⌉₊ : ℝ) ≤ R) :
    let l := ⌈L * h⌉₊
    10 ≤ b * h ∧ 0 < h ∧ 2 ≤ h ∧ 0 < (l : ℝ) ∧ 0 < l ∧ h ≤ l ∧ ⌈h⌉₊ + 1 ≤ l ∧
      3 * l ≤ R ∧ 0 < R ∧ Cc * (L / b) ^ Dc ≤ h ∧ Cf * L ^ Df ≤ h ∧
      Cf * Real.exp (-(cf * h / L ^ Df)) ≤ 1 / 100 := by
  intro l
  let D := max Df Dc
  have hD : 1 ≤ D := hDf.trans (le_max_left ..)
  have hL₀ : 0 < L := by linarith only [hL]
  have hLb : L ≤ L / b := le_div_self hL₀.le hb hb₁
  have hbL : 1 ≤ L / b := by linarith only [hL, hLb]
  have hpD : L / b ≤ (L / b) ^ D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbL hD
  have hhC : C ≤ h := (le_mul_of_one_le_right (by positivity)
    (hbL.trans hpD)).trans hh
  have hq : 10 ≤ b * h := by
    have h₁ := (mul_le_mul_of_nonneg_left hpD (show 0 ≤ C by positivity)).trans hh
    have h₂ := mul_le_mul_of_nonneg_left h₁ hb.le
    rw [mul_left_comm, mul_div_cancel₀ _ hb.ne'] at h₂
    nlinarith only [h₂, mul_le_mul hC hL (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ C)]
  have hh₀ : 0 < h := by linarith only [hC, hhC]
  have hh₂ : 2 ≤ h := by linarith only [hC, hhC]
  have hLh : L * h ≤ (l : ℝ) := Nat.le_ceil _
  have hl₀ : 0 < (l : ℝ) := (mul_pos hL₀ hh₀).trans_le hLh
  have hl : 0 < l := Nat.cast_pos.mp hl₀
  have hhl : h ≤ (l : ℝ) := (le_mul_of_one_le_left hh₀.le (by linarith only [hL])).trans hLh
  have hceil : ⌈h⌉₊ + 1 ≤ l := by
    have H := Nat.ceil_lt_add_one hh₀.le
    exact_mod_cast (show (⌈h⌉₊ : ℝ) + 1 ≤ (l : ℝ) from by
      nlinarith only [H, hh₂, hLh, mul_le_mul_of_nonneg_right hL hh₀.le])
  have hRl : 3 * l ≤ R := by
    exact_mod_cast (show 3 * (l : ℝ) ≤ (R : ℝ) from
      (mul_le_mul_of_nonneg_right (by linarith only [hC] : (3 : ℝ) ≤ C) hl₀.le).trans hR)
  have hR₀ : 0 < R := by omega
  have hcrossSize : Cc * (L / b) ^ Dc ≤ h :=
    (mul_le_mul hCCc (Real.rpow_le_rpow_of_exponent_le hbL (le_max_right ..))
      (Real.rpow_nonneg (by positivity) _) (by positivity)).trans hh
  have hfillSize : Cf * L ^ Df ≤ h := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ L) hLb (by linarith only [hDf] : 0 ≤ Df)
    have H' := Real.rpow_le_rpow_of_exponent_le hbL (le_max_left Df Dc)
    exact (mul_le_mul hCCf (H.trans H') (Real.rpow_nonneg hL₀.le _) (by positivity)).trans hh
  have hiidUpper : Cf * Real.exp (-(cf * h / L ^ Df)) ≤ 1 / 100 := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ L) hLb (by linarith only [hDf] : 0 ≤ Df)
    have H' := Real.rpow_le_rpow_of_exponent_le hbL (le_max_left Df Dc)
    have hfC : (100 * Cf / cf) * L ^ Df ≤ h :=
      (mul_le_mul hScaleFill (H.trans H') (Real.rpow_nonneg hL₀.le _) (by positivity)).trans hh
    have hprice : 100 * Cf ≤ cf * h / L ^ Df := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _)).mpr
      have hh := mul_le_mul_of_nonneg_right hfC hcf.le
      rw [mul_right_comm, div_mul_cancel₀ _ hcf.ne'] at hh
      simpa only [mul_comm h cf] using hh
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [hprice, Real.add_one_le_exp (cf * h / L ^ Df)]
  exact ⟨hq, hh₀, hh₂, hl₀, hl, hhl, hceil, hRl, hR₀, hcrossSize, hfillSize, hiidUpper⟩

private theorem cor_activate_shift_radius_cost {B h r value : ℝ} (hB : 0 ≤ B) (hh : 2 ≤ h)
    (hr : r ≤ (⌈h⌉₊ : ℝ) + 1) (hvalue : value ≤ B * r) :
    value ≤ 2 * B * h := by
  have hceil := Nat.ceil_lt_add_one (zero_le_two.trans hh)
  exact hvalue.trans (by nlinarith only [mul_le_mul_of_nonneg_left hr hB,
    mul_le_mul_of_nonneg_left hceil.le hB, mul_le_mul_of_nonneg_left hh hB])

/-- The conclusion of `ae_cor_exists_activation_with_badChain_tail`. -/
private abbrev AeCorExistsActivationWithBadChainTailConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (κ : ℝ) : Prop :=
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
    ∀ K₀ : ℕ, 2 ≤ K₀ →
    ∃ (K K' : ℕ) (U aMax C D M Cb cb Db : ℝ),
      10 ≤ K ∧ K < K' ∧ 0 < U ∧ 0 < aMax ∧ 2 ≤ C ∧ 1 ≤ D ∧ 1 ≤ M ∧ 2 ≤ Cb ∧ 0 < cb ∧ 1 ≤ Db ∧
      (∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ (b L h : ℝ) (R : ℕ), 0 < b → b ≤ 1 → 2 ≤ L → C * (L / b) ^ D ≤ h →
            let ℓ := ⌈L * h⌉₊
            C * ℓ ≤ (R : ℝ) →
            (∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ℓ →
              ∃ a ∈ Ioo 0 aMax,
                corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
                ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
                  corRate P μ k z t ≤ corRate P μ k z s +
                    ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
            ∀ᵐ ω ∂P, ∀ (c : ℝ) (p : Vertex 1),
              corContact k N S T G H f h c ω p →
              corRegularAbove μ k N ε C₀ K₀ ω p R →
              4 * (R : ℤ) ≤ N - corColumn k p →
              ¬corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω →
              ∃ x ∈ corBox k p (2 * R), ∃ saving : ℝ, 0 < saving ∧
                ENNReal.ofReal (Real.exp (-((6 / 5 : ℝ) * b * h))) ≤
                  P {ξ | corActivated k N S T G H f h c saving (C * ℓ) (C * h) (C * R) p ω
                    (corRefill (corFillEdges k N x (K * ℓ)) ω ξ)}) ∧
      (∀ (k N : ℤ), |k| ≤ 1 → ∀ (L h : ℝ), 2 ≤ L → Cb * L ^ Db ≤ h →
        let ℓ := ⌈L * h⌉₊
        10 * (ℓ : ℤ) ≤ N → ∀ (p : Vertex 1) (R : ℕ), 100 * ℓ ≤ R →
          let A : Set (Config 1) :=
            {ω | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω}
          MeasurableSet A ∧
          (∀ ω ξ : Config 1, (∀ e ∈ corInternalEdges (corBox k p ((K' + 2) * R)),
              ω e = ξ e) → (ω ∈ A ↔ ξ ∈ A)) ∧
          P A ≤ ENNReal.ofReal (Cb * Real.exp (-(cb * R / L ^ Db))))

private theorem ae_cor_exists_activation_with_badChain_tail_core_hDp (μ : PtNorm (1 : ℕ)) (κ : ℝ)
    (_K₀ _J _K' : ℕ) (k N : ℤ) (hk : |k| ≤ (1 : ℤ)) (hN : (2 : ℤ) ≤ N) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (_hST : corOrderedOffers S T G H (corVertical μ k - κ)) (_L h : ℝ) (_R : ℕ)
    (hST' : S.Nonempty ∧ T.Nonempty) (ω : Config (1 : ℕ)) (c : ℝ) (p : Vertex (1 : ℕ))
    (hp : corContact k N S T G H f h c ω p) :
    ∃ (d : ℝ), corArrivalMin k N (↑S : Set ℤ) (↑T : Set ℤ) G H c ω p = (↑d : EReal) := by
  have hfin (I : Finset ℤ) (hI : I.Nonempty) (g : ℤ → ℝ) (lag : ℝ) :
      ∃ d : ℝ, corArrival k N (↑I) g lag ω p = (d : EReal) := by
    obtain ⟨i, _, he⟩ := exists_corArrival_eq_offer k N ω hI g lag p
    have ht := corTime_lt_top hk (by omega : 0 + 2 ≤ N) ω
      (cor_contact_inStrip_left (by omega) i) hp.1
    refine ⟨g i + lag + (corTime k 0 N ω (corVtx k 0 i) p).toReal, ?_⟩
    rw [EReal.coe_add, EReal.coe_ennreal_toReal ht.ne, he]
  obtain ⟨d₁, hd₁⟩ := hfin S hST'.1 G 0
  obtain ⟨d₂, hd₂⟩ := hfin T hST'.2 H c
  exact ⟨min d₁ d₂, by rw [corArrivalMin, hd₁, hd₂,
    Monotone.map_min (f := fun z : ℝ => (z : EReal)) (fun _ _ h => EReal.coe_le_coe_iff.mpr h)]⟩

private theorem ae_cor_exists_activation_with_badChain_tail_core_hgap (m B : ℝ) (hm : (0 : ℝ) < m)
    (hB : (0 : ℝ) < B) (C₀ : ℝ) (J : ℕ) :
    let K : ℕ := max (10 : ℕ) J
    ∀ (_hK : (10 : ℕ) ≤ K) (U : ℝ) (Cf : ℝ) (cf : ℝ) (_hU : (0 : ℝ) < U),
    let g : ℝ := (5 : ℝ) + (2 : ℝ) * U + (4 : ℝ) * B
    ∀ (Cc : ℝ),
    let A : ℝ := (2 : ℝ) / m * (B * (↑K : ℝ) + U + (3 : ℝ))
    let C : ℝ := (10 : ℝ) + Cf + Cc + (100 : ℝ) * Cf / cf + (2 : ℝ) * B * (↑K : ℝ) + U + A + ((6 :
        ℝ) * C₀ + (1 : ℝ)) + g
    ∀
      (_hCA : A ≤ (10 : ℝ) + Cf + Cc + (100 : ℝ) * Cf / cf + (2 : ℝ) * B * (↑K : ℝ) + U + A + ((6
          : ℝ) * C₀ + (1 : ℝ)) + g) (L : ℝ) (h : ℝ) (R : ℕ),
    let l : ℕ := ⌈L * h⌉₊
    ∀ (_hR : C * (↑l : ℝ) ≤ (↑R : ℝ)) (_hl₀ : (0 : ℝ) < (↑⌈L * h⌉₊ : ℝ))
      (_hhl : h ≤ (↑⌈L * h⌉₊ : ℝ)),
    let r : ℕ := K * l
    B * (↑r : ℝ) + U * h + (3 : ℝ) * h ≤ m / (2 : ℝ) * (↑R : ℝ) := by
  intro K hK U Cf cf hU g Cc A C hCA L h R l hR hl₀ hhl r
  have H : B * K + U + 3 ≤ m / 2 * C := by
    have H' := mul_le_mul_of_nonneg_left hCA (show 0 ≤ m / 2 by positivity)
    have He : m / 2 * A = B * K + U + 3 := by dsimp only [A]; field_simp
    rwa [He] at H'
  push_cast [r]
  nlinarith only [mul_le_mul_of_nonneg_left hhl hU.le,
    mul_le_mul_of_nonneg_right H hl₀.le,
    mul_le_mul_of_nonneg_left hR (show 0 ≤ m / 2 by positivity), hhl]

/-- The proof of `ae_cor_exists_activation_with_badChain_tail`, stated with names for its long
hypotheses and its conclusion. -/
private theorem ae_cor_exists_activation_with_badChain_tail_core (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    AeCorExistsActivationWithBadChainTailConclusion P μ κ := by
  unfold AeCorExistsActivationWithBadChainTailConclusion
  obtain ⟨m, B, hm, hB, hnorm⟩ := corActivate_exists_chart_norm_bounds μ
  refine ⟨m / 8, by positivity, ?_⟩
  intro ε C₀ hε hεm hC₀ K₀ hK₀
  obtain ⟨J, hJ⟩ := exists_nat_gt ((6 * B + 1) / m + 3)
  let K := max 10 J
  have hK : 10 ≤ K := le_max_left ..
  have hK' : (6 * B + 1) / m + 3 < (K : ℝ) := hJ.trans_le
    (by exact_mod_cast (le_max_right 10 J))
  have hsepK : 6 * B + 1 < m * ((K : ℝ) - 3) := by
    rw [mul_comm m, ← div_lt_iff₀ hm]
    linarith only [hK']
  obtain ⟨K', U, Cf, cf, Df, hKK', hU, hCf, hcf, hDf, hgood⟩ :=
    cor_measure_not_good_le F hexp hzero P hP μ hμ K hK
  obtain ⟨Cb, cb, Db, hCb, hcb, hDb, htailBound⟩ :=
    corActivate_badChain_tail_of_not_good_le F P hP μ hKK' hCf hcf hDf hgood
  let g := 5 + 2 * U + 4 * B
  let M₀ := g + 7 + 3 * U
  have hM₀ : 1 ≤ M₀ := by dsimp only [M₀, g]; linarith only [hU, hB]
  obtain ⟨Dc, hDc, hcross⟩ := cor_one_vs_two_of_rate_witness F hexp hzero hgap P hP μ hμ
  obtain ⟨aMax, Cc, M, haMax, hCc, hM, hcross⟩ := hcross M₀ hM₀
  let D := max Df Dc
  let A := 2 / m * (B * K + U + 3)
  let C := 10 + Cf + Cc + 100 * Cf / cf + 2 * B * K + U + A + (6 * C₀ + 1) + g
  have hD : 1 ≤ D := hDf.trans (le_max_left ..)
  obtain ⟨hC, hCCf, hCCc, hScaleFill, hCerr, hCA, hCt, hCg⟩ :=
    cor_activate_constant_bounds (by linarith only [hCf] : 0 < Cf) (by linarith only [hCc] : 0 < Cc)
      hcf hB (Nat.cast_nonneg K) hU
      (show 0 ≤ A by dsimp [A]; positivity) hC₀.le (show 0 ≤ g by dsimp [g]; positivity)
  refine ⟨K, K', U, aMax, C, D, M, Cb, cb, Db, hK, hKK', hU, haMax,
    by linarith only [hC], hD, hM₀.trans hM, hCb, hcb, hDb, ?_, htailBound⟩
  intro k N hk hN S T G H f hST hf b L h R hb hb₁ hL hh l hR hrate
  obtain ⟨hq, hh₀, hh₂, hl₀, hl, hhl, hceil, hRl, hR₀, hcrossSize, hfillSize, hiidUpper⟩ :=
    cor_activate_scale_bounds hC hDf hcf hCCf hCCc hScaleFill hb hb₁ hL hh hR
  have hST' := corOrderedOffers_nonempty hST
  filter_upwards [ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN f hf,
    ae_corBest_eq_route_min F hexp hzero P hP μ hμ κ hκ k N hk hN S T (Or.inl hST'.1) G H f hf]
    with ω hExit hOpt
  intro c p hp hreg hfar hbad
  obtain ⟨j, γ, hγ, hγin, hγopt⟩ := hExit p hp.1
  obtain ⟨a, i, j', optWalk, _, _, _, hopt⟩ := hOpt c
  let opt : ℝ := (if a then G i else H i + c) + (walkCost ω optWalk : ℝ) + f j'
  have hexitBot v (hv : corInStrip k 0 N v) : corExit k N f ω v ≠ ⊥ := by
    obtain ⟨_, _, _, _, he⟩ := hExit v hv
    rw [he]
    exact EReal.coe_ne_bot _
  have hDp : ∃ d : ℝ, corArrivalMin k N (↑S) (↑T) G H c ω p = (d : EReal) := by
    exact ae_cor_exists_activation_with_badChain_tail_core_hDp μ κ K₀ J K' k N hk hN S T G H f hST
      L h R hST' ω c p hp
  obtain ⟨d, hd⟩ := hDp
  obtain ⟨x, hxbox, hxp, hxGood, y, α, β, δ, htail, hz⟩ :=
    corActivate_exists_good_chord hk hl (by omega : l ≤ R) γ hγ hγin hp.1 hfar hbad
  have htailStrip : corWalkIn (corStripEdges k 0 N) ((α.append β).append δ) := by rwa [htail]
  obtain ⟨hab, hδ⟩ := (corActivate_walkIn_append_iff _ _).mp htailStrip
  obtain ⟨hα, hβ⟩ := (corActivate_walkIn_append_iff _ _).mp hab
  have hxs := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
    (B := {v | corInStrip k 0 N v}) (fun _ he => he.1) hα hp.1 α.end_mem_support
  have hys := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
    (B := {v | corInStrip k 0 N v}) (fun _ he => he.1) hβ hxs β.end_mem_support
  have hNell : 10 * (l : ℤ) ≤ N := by
    have hr : 3 * (l : ℤ) ≤ (R : ℤ) := by exact_mod_cast hRl
    have hc : 0 ≤ corColumn k p := hp.1.1
    omega
  let z : {z : Vertex 1 // z ≠ 0} := ⟨y - x, by
    intro he
    rw [he] at hz
    have hz0 : corRadius k (0 : Vertex 1) = 0 := by simp [corRadius, corColumn]
    omega⟩
  obtain ⟨ρ, hρ, hprice, hsec⟩ := hrate z hz
  let save := ρ * (l : ℝ)
  obtain ⟨hlarge, _, hFast, hPair⟩ := hcross k hk b L h hb hb₁ hL hcrossSize z hz ρ hρ hprice hsec
  obtain ⟨shift, hshift, hTube⟩ := corActivate_exists_tube_shift hh₀.le hceil
    (by omega : 3 * (l : ℤ) ≤ N) hxs hys hz
  let e := corVtx k shift 0
  let r := K * l
  let s := K' * l
  let Fill := corFillEdges k N x r
  let Tube := {v : Vertex 1 | v - (x + e) ∈ corTube k z.val h}
  have h₃r : 3 * l ≤ r := Nat.mul_le_mul_right l (by omega)
  have hTubeFill v (hv : v ∈ Tube) := hTube v hv
  have hA : corInternalEdges Tube ⊆ Fill :=
    corActivate_internalEdges_subset_fill
      (fun v hv => ⟨(hTubeFill v hv).1, corCoarse_box_mono h₃r (hTubeFill v hv).2⟩)
  have hBsub : Tube ⊆ corBox k x r :=
    fun v hv => corCoarse_box_mono h₃r (hTubeFill v hv).2
  have hBs v (hv : v ∈ Tube) : corInStrip k 0 N v :=
    ⟨(hTubeFill v hv).1.1.le, (hTubeFill v hv).1.2.le⟩
  have hBp : Tube ⊆ corBox k p (3 * R) := by
    intro v hv
    have H := corCoarse_radius_sub_le_add k p x v
    have H' : corRadius k (v - x) ≤ 3 * l := (hTubeFill v hv).2
    have H'' : corRadius k (x - p) ≤ 2 * R := hxbox
    change corRadius k (v - p) ≤ 3 * R
    omega
  have hsep (a : Vertex 1) (ha : a ∈ Tube) (b : Vertex 1) (hb : b ∈ Tube)
      (v : Vertex 1) (hv : v ∈ Tube) (w : Vertex 1) (hw : corRadius k (w - x) = r) :=
    corActivate_norm_separation hm hB.le (hnorm k hk)
      (show 3 ≤ K by omega) hsepK hl hhl
      (hTubeFill a ha).2 (hTubeFill b hb).2 (hTubeFill v hv).2 hw
  obtain ⟨h₀z, hzEnd⟩ := corActivate_tube_zero_right (k := k) (z := z.val) hh₀.le
  have hxe : x + e ∈ Tube := by change x + e - (x + e) ∈ corTube k z.val h; rwa [sub_self]
  have hyShift : z.val + (x + e) = y + e := by change y - x + (x + e) = _; abel
  have hye : y + e ∈ Tube := by
    rw [← hyShift]
    change z.val + (x + e) - (x + e) ∈ corTube k z.val h
    rwa [add_sub_cancel_right]
  have hFastNew : ENNReal.ofReal (Real.exp (-(11 / 10 * (b * h)))) ≤
      P (corCheapPath (corInternalEdges Tube) (x + e) (y + e) (μ.val (point (y - x)) - save + h)) :=
      by
    rw [← hyShift, show -(11 / 10 * (b * h)) = -(11 / 10 * b * h) by ring]
    exact hFast.trans (corActivate_measure_fast_translate hP _ _ h₀z _)
  let Q := corCheapPair μ Fill Tube (save - M₀ * h)
  have hQ : P Q ≤ ENNReal.ofReal (Real.exp (-(17 / 10 * (b * h)))) := by
    rw [show -(17 / 10 * (b * h)) = -(17 / 10 * b * h) by ring]
    exact (corActivate_measure_pair_translate hP μ (x + e) z.val k h _ Fill).trans hPair
  have hUpper : (99 / 100 : ℝ≥0∞) ≤ P {ξ | corFineUpper μ k N x r (U * h) ξ} := by
    have hm := (hgood k N hk L h hL hfillSize hNell x hxs)
    let E := {ξ | corFineUpper μ k N x r (U * h) ξ}
    have hsub : Eᶜ ⊆ {ξ | ¬corGood P μ k N x r s h (U * h) ξ} :=
      fun ξ hξ hg => hξ (show ξ ∈ E from hg.1)
    have hcomp : P Eᶜ ≤ 1 / 100 := by
      refine (measure_mono hsub).trans (hm.trans ?_)
      simpa only [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 100 by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hiidUpper
    have hcomp' : P.real Eᶜ ≤ 1 / 100 := by
      simpa only [Measure.real, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by finiteness) hcomp
    rw [measureReal_compl (measurableSet_corFineUpper ..), probReal_univ] at hcomp'
    apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top P E)).mp
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    exact (by linarith only [hcomp'] : (99 / 100 : ℝ) ≤ P.real E)
  have hmass := corActivate_measure_refill_tests hP hxGood hq
    (measurableSet_corCheapPair μ Fill Tube _) hFastNew hUpper hQ
  let saving := save + (C - g) * h
  have hsaving : 0 < saving := add_pos_of_pos_of_nonneg (mul_pos hρ.1 hl₀)
    (mul_nonneg (sub_nonneg.mpr hCg) hh₀.le)
  refine ⟨x, hxbox, saving, hsaving, ?_⟩
  rw [show -(6 / 5 * b * h) = -(6 / 5 * (b * h)) by ring]
  refine hmass.trans (measure_mono ?_)
  intro ζ hζ
  obtain ⟨⟨⟨fast, _, hfast, hfc⟩, hupper⟩, hlower⟩ := hζ.1
  let ξ := corRefill Fill ω ζ
  have hout : ∀ a ∈ corStripEdges k 0 N \ corInternalEdges (corBox k x r), ω a = ξ a :=
    fun a ha => (corRefill_apply_notMem (A := Fill) ω ζ (fun h => ha.2 h.2)).symm
  have hfill a (ha : a ∈ Fill) : ξ a = ζ a := corRefill_apply_mem ω ζ ha
  have hUnew : corFineUpper μ k N x r (U * h) ξ := (corFineUpper_congr hfill).mpr hupper
  have hfastCost := corActivate_cost_congr (fun a ha => hfill a (hA ha)) hfast
  rw [← hfastCost] at hfc
  have hno : ξ ∉ Q := fun H => hζ.2 (mem_corCheapPair_of_le (fun a ha => (hfill a ha).ge) H)
  have herr : 2 * B * (r : ℝ) + U * h ≤ C * l := by
    push_cast [r]
    nlinarith only [mul_le_mul_of_nonneg_left hhl hU.le,
      mul_le_mul_of_nonneg_right hCerr hl₀.le]
  have htime : 6 * C₀ * R + C * l ≤ C * R := by
    nlinarith only [hR, mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg (α := ℝ) R)]
  have hgap : B * (r : ℝ) + U * h + 3 * h ≤ m / 2 * R := by
    exact ae_cor_exists_activation_with_badChain_tail_core_hgap m B hm hB C₀ J hK U Cf cf hU Cc
      hCA L h R hR hl₀ hhl
  have hshiftCost : μ.val (point e) ≤ 2 * B * h :=
    cor_activate_shift_radius_cost hB.le hh₂
      (by rw [corActivate_radius_horizontal]; exact_mod_cast hshift) (hnorm k hk e).2
  have hxb : x ∈ corBox k x r := by simp [corBox, corRadius, corColumn]
  have hyb : y ∈ corBox k x r := by
    change corRadius k (y - x) ≤ r
    rw [hz]
    omega
  have hMargin : g * h + 5 * h + 3 * (U * h) + 2 * h ≤ M₀ * h := by
    dsimp only [M₀]
    ring_nf
    exact le_rfl
  have hSave : M₀ * h < save := by
    have H := mul_pos (show 0 < M₀ by linarith only [hM₀]) hh₀
    change 2 * M₀ * h ≤ save at hlarge
    nlinarith only [H, hlarge]
  refine corActivate_of_tests hk (by omega) hK₀ hR₀ (Nat.mul_le_mul_right l hKK'.le)
    hε.le (by linarith only [hεm]) hC₀.le hB.le hh₀ (by positivity) herr htime hgap
    hMargin hSave
    (hnorm k hk) hxp hxbox hxb hyb hBsub hBp hsep hxe hye hBs
    (by dsimp only [g]; linarith only [hshiftCost])
    hout hxGood.1 hxGood.2.1 hUnew hlower hno hp hreg hd hopt hexitBot
    α β δ hα hβ hδ (by rwa [htail]) (hfast.mono (hA.trans inter_subset_left))
    hfc (by dsimp only [saving]; ring)

theorem ae_cor_exists_activation_with_badChain_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
        [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
    ∀ K₀ : ℕ, 2 ≤ K₀ →
    ∃ (K K' : ℕ) (U aMax C D M Cb cb Db : ℝ),
      10 ≤ K ∧ K < K' ∧ 0 < U ∧ 0 < aMax ∧ 2 ≤ C ∧ 1 ≤ D ∧ 1 ≤ M ∧ 2 ≤ Cb ∧ 0 < cb ∧ 1 ≤ Db ∧
      (∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ (b L h : ℝ) (R : ℕ), 0 < b → b ≤ 1 → 2 ≤ L → C * (L / b) ^ D ≤ h →
            let ℓ := ⌈L * h⌉₊
            C * ℓ ≤ (R : ℝ) →
            (∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ℓ →
              ∃ a ∈ Ioo 0 aMax,
                corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
                ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
                  corRate P μ k z t ≤ corRate P μ k z s +
                    ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
            ∀ᵐ ω ∂P, ∀ (c : ℝ) (p : Vertex 1),
              corContact k N S T G H f h c ω p →
              corRegularAbove μ k N ε C₀ K₀ ω p R →
              4 * (R : ℤ) ≤ N - corColumn k p →
              ¬corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω →
              ∃ x ∈ corBox k p (2 * R), ∃ saving : ℝ, 0 < saving ∧
                ENNReal.ofReal (Real.exp (-((6 / 5 : ℝ) * b * h))) ≤
                  P {ξ | corActivated k N S T G H f h c saving (C * ℓ) (C * h) (C * R) p ω
                    (corRefill (corFillEdges k N x (K * ℓ)) ω ξ)}) ∧
      (∀ (k N : ℤ), |k| ≤ 1 → ∀ (L h : ℝ), 2 ≤ L → Cb * L ^ Db ≤ h →
        let ℓ := ⌈L * h⌉₊
        10 * (ℓ : ℤ) ≤ N → ∀ (p : Vertex 1) (R : ℕ), 100 * ℓ ≤ R →
          let A : Set (Config 1) :=
            {ω | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω}
          MeasurableSet A ∧
          (∀ ω ξ : Config 1, (∀ e ∈ corInternalEdges (corBox k p ((K' + 2) * R)),
              ω e = ξ e) → (ω ∈ A ↔ ξ ∈ A)) ∧
          P A ≤ ENNReal.ofReal (Cb * Real.exp (-(cb * R / L ^ Db)))) :=
  ae_cor_exists_activation_with_badChain_tail_core F hexp hzero hgap P hP μ hμ κ hκ

end FPPLattice
