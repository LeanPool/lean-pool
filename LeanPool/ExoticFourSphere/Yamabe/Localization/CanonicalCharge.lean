/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Localization.CanonicalSolution
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.ChargeSplitting
import LeanPool.ExoticFourSphere.Yamabe.Monopole.DualityActionLaws
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.ConnectionRegularity

/-!
# Charge of the canonical bundle
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical
open Monopole Manifolds
open Monopole.CalibratedOrbit (regularOrbit)
open scoped Yamabe.NormedInstances

open MeasureTheory Clutching
open scoped Real

private lemma grade_norm (i : Node) :
    ‖DualityComponents.node i (DualityComponents.single 0 (-regularOrbit.grade))‖ ^ 2
      = -target i := by
  rw [DualityComponents.norm_sq_eq_sum, Fin.sum_univ_three]
  simp +decide only [Fin.isValue, map_neg, DualityComponents.neg_apply, DualityComponents.node_apply,
    DualityComponents.single_apply, ↓reduceIte, norm_neg, one_ne_zero, map_zero, neg_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Fin.reduceEq]
  cases i with
  | none => rw [← GaugeAlgebra.circle_last, last_grade]; simp
  | some i =>
    rw [← GaugeAlgebra.incl_pr, GaugeAlgebra.norm_incl, pr_grade]
    simp [ImaginaryQuaternion.Z]

venue X E4

theorem AlmostKahlerEndpoint.charge [CompactSpace X] [Boundaryless X]
    {P : Bundle X SO4} {q : Equation X} {a : X → TwistedAlmostKahler E4} (h
      : AlmostKahlerEndpoint P q a)
    (vol : (∫ _x, (1 : ℝ) ∂q.solderForm.metric.volumeMeasure) = 8 * π ^ 2) :
    Clutching.charge q.solderForm.orient (B P).adjointGaugeBundle = target := by
  funext i
  have hb : (B P).adjointGaugeBundle.Regular ⊤ := h.good.push SpinGaugeGroup.adj
  have nz : -8 * π ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (by positivity)
  apply mul_left_cancel₀ nz
  rw [mul_charge_energy h.bundle h.theta hb (h.smooth.A.of_le le_top)]
  change
    (∫ x, ‖DualityComponents.node i (q.Fplus (B P) (configuration q a).A x)‖ ^ 2
      ∂q.solderForm.metric.volumeMeasure) -
    (∫ x, ‖DualityComponents.node i (q.Fminus (B P) (configuration q a).A x)‖ ^ 2
      ∂q.solderForm.metric.volumeMeasure) = _
  have hp (x : X) : ‖DualityComponents.node i (q.Fplus (B P) (configuration q a).A x)‖ ^ 2 =
      -target i * 1 := by
    obtain ⟨r, _, he, _⟩ := h.curvature x
    rw [← SpinGaugeGroup.norm_node_selfDual (SpinGaugeGroup.split r)⁻¹, he, grade_norm, mul_one]
  have hm (x : X) : q.Fminus (B P) (configuration q a).A x = 0 :=
    (h.curvature x).choose_spec.2.2
  simp only [hp, hm, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
  rw [integral_const_mul, vol]; ring

end Yamabe.Localization.InitialSolution.Canonical

end

end ExoticFourSphere
