/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Marginal stationarity, moments and competition prices for the pinned costs of power.tex. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem pow_gain_measurable_termCost (n : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    Measurable (fun ω => termCost n ω f (vtx 0 k)) := by
  unfold termCost
  exact Measurable.iInf fun y =>
    (measurable_stripTime 0 n (vtx 0 k) (vtx n y)).coe_ereal_ennreal.add_const _

theorem pow_gain_termCost_lipschitz (p lam b : ℝ) (a : ℤ) :
    ∀ x y : ℤ, |(-p * (x : ℝ) + (b + lam * |(x : ℝ) - a|)) -
      (-p * (y : ℝ) + (b + lam * |(y : ℝ) - a|))| ≤
        (|p| + |lam|) * |(x : ℝ) - y| := by
  intro x y
  rw [show -p * (x : ℝ) + (b + lam * |(x : ℝ) - a|) -
      (-p * (y : ℝ) + (b + lam * |(y : ℝ) - a|)) =
      -p * (x - (y : ℝ)) + lam * (|(x : ℝ) - a| - |(y : ℝ) - a|) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_neg, add_mul]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [sub_sub_sub_cancel_right] using
    (abs_abs_sub_abs_le_abs_sub ((x : ℝ) - a) ((y : ℝ) - a))

theorem pow_gain_pin_lipschitz (μ : PtNorm 1) (n : ℕ) (t p lam : ℝ) (k a : ℤ) :
    ∀ x y : ℤ,
      |(-(n * slopeCost μ t) - p * ((x : ℝ) - k - n * t) + lam * |(x : ℝ) - a|) -
        (-(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) + lam * |(y : ℝ) - a|)| ≤
        (|p| + |lam|) * |(x : ℝ) - y| := by
  intro x y
  have he (z : ℤ) :
      -(n * slopeCost μ t) - p * ((z : ℝ) - k - n * t) + lam * |(z : ℝ) - a| =
        -p * z + (-(n * slopeCost μ t) + p * (k + n * t) + lam * |(z : ℝ) - a|) := by
    ring
  rw [he x, he y]
  exact pow_gain_termCost_lipschitz p lam _ a x y

theorem pow_gain_famMin_singleton (n : ℕ) (ω : Config 1) (g f : ℤ → ℝ) (k : ℤ) :
    famMin n ω {k} g f = termCost n ω (fun y => g k + f y) (vtx 0 k) := by
  unfold famMin termCost
  simp only [Finset.mem_singleton, iInf_iInf_eq_left]
  refine iInf_congr fun y => ?_
  rw [EReal.coe_add]
  ac_rfl

theorem pow_gain_famMin_pinCost (μ : PtNorm 1) (n : ℕ) (t p lam : ℝ) (k a : ℤ)
    (ω : Config 1) :
    famMin n ω {k} (fun x => p * x)
      (fun y => -(n * slopeCost μ t) - p * ((y : ℝ) - n * t) + lam * |(y : ℝ) - a|) =
        powPinCost μ n t p lam k a ω := by
  rw [pow_gain_famMin_singleton, powPinCost]
  congr 1
  funext y
  ring

theorem pow_gain_shifted_famMin_pinCost (μ : PtNorm 1) (n m : ℕ) (t p lam : ℝ) (k a : ℤ)
    (ω : Config 1) :
    famMin n ω (({k} : Finset ℤ).image (fun i => i - (m : ℤ))) (fun x => p * ((x + m : ℤ) : ℝ))
      (fun y : ℤ => -(n * slopeCost μ t) - p * (((y + m : ℤ) : ℝ) - n * t) +
        lam * |((y + m : ℤ) : ℝ) - a|) =
        powPinCost μ n t p lam (k - m) (a - m) ω := by
  rw [Finset.image_singleton, pow_gain_famMin_singleton, powPinCost]
  congr 1
  funext y
  push_cast
  ring_nf

theorem pow_gain_termCost_integrable (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {n : ℕ} (f : ℤ → ℝ) (k : ℤ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ u : ℝ, 0 ≤ u →
      P {ω | |(termCost n ω f (vtx 0 k)).toReal - f k| > C * (n + u)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * u)))) :
    Integrable (fun ω => (termCost n ω f (vtx 0 k)).toReal) P := by
  let X := fun ω => |(termCost n ω f (vtx 0 k)).toReal - f k|
  have hm : Measurable fun ω => (termCost n ω f (vtx 0 k)).toReal - f k :=
    (pow_gain_measurable_termCost n f k).ereal_toReal.sub_const _
  have hmX : Measurable X := by
    simpa only [X, ← Real.norm_eq_abs] using hm.norm
  have hI : Integrable X P := by
    simpa only [pow_one] using
      (reg_integrable_pow_of_exp_exception P hmX (fun _ => abs_nonneg _)
        (E := fun l => {ω | C * (n + (l : ℝ)) < X ω})
        (fun _ => measurableSet_lt measurable_const hmX)
        hC.le hc (by positivity : 0 ≤ C * n) hC.le
        (fun l => by simpa only [neg_mul] using htail l (Nat.cast_nonneg l))
        (fun l ω h => by
          have hle : X ω ≤ C * (n + (l : ℝ)) := le_of_not_gt h
          rwa [mul_add] at hle) 1)
  have hsub := (integrable_norm_iff hm.aestronglyMeasurable).mp (by
    simpa only [Real.norm_eq_abs] using hI)
  refine (hsub.add (integrable_const (f k))).congr (ae_of_all _ fun ω => ?_)
  exact sub_add_cancel _ _

private theorem pow_gain_vtx_add_vertical (x y d : ℤ) :
    vtx x y + vtx 0 d = vtx x (y + d) :=
  Prod.ext (add_zero x) rfl

theorem pow_gain_pinCost_translate (μ : PtNorm 1) (n : ℕ) (t p lam : ℝ) (k a d : ℤ)
    (ω : Config 1) :
    powPinCost μ n t p lam k a (translate (vtx 0 d) ω) =
      powPinCost μ n t p lam (k + d) (a + d) ω := by
  unfold powPinCost termCost
  conv_rhs => rw [← (Equiv.addRight d).iInf_comp]
  refine iInf_congr fun y => ?_
  rw [stripTime_translate]
  change ((stripTime (0 + 0) ((n : ℤ) + 0) ω (vtx 0 k + vtx 0 d)
      (vtx n y + vtx 0 d) : EReal) + _) = _
  rw [add_zero, add_zero, pow_gain_vtx_add_vertical, pow_gain_vtx_add_vertical]
  congr 1
  apply EReal.coe_eq_coe_iff.mpr
  change -(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) + lam * |(y : ℝ) - a| =
    -(n * slopeCost μ t) - p * (((y + d : ℤ) : ℝ) - ((k + d : ℤ) : ℝ) - n * t) +
      lam * |((y + d : ℤ) : ℝ) - ((a + d : ℤ) : ℝ)|
  push_cast
  ring_nf

end FPPLattice
