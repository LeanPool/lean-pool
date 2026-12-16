/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Transport.Curves
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.Approximation
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-! # Charging the increased curve cost to a finite family of contact balls -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open IsotropicVariance.Paper.Proofs.Classical
open scoped ENNReal BigOperators

namespace FPPFluctuations.Shift

open Strip

private theorem transport_ball_length_le {m M n : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n)
    (hNear : (γ.cost (transportDensity M n σ)).toReal ≤
      stripDist M σ n (γ.toFun 0) (γ.toFun 1) + 1) (p : Pt 1) :
    γ.arcLengthMeasure (Icc 0 1 ∩ γ.clamped ⁻¹' closedBall p 2) ≤
      ENNReal.ofReal ((M * 4 + 1) / m) := by
  let S := Icc (0 : ℝ) 1 ∩ γ.clamped ⁻¹' closedBall p 2
  by_cases hv : ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ closedBall p 2
  · obtain ⟨a, b, ha, hab, hb, hap, hbp, hVisits⟩ :=
      exists_first_last_visit γ isClosed_closedBall hv
    have hDiam : dist (γ.toFun a) (γ.toFun b) ≤ 4 := by
      have hh := dist_triangle (γ.toFun a) p (γ.toFun b)
      have ha' := mem_closedBall.mp hap
      have hb' := mem_closedBall.mp hbp
      rw [dist_comm p] at hh
      linarith only [hh, ha', hb']
    have hsub : S ⊆ Icc a b := by
      rintro t ⟨ht, hp⟩
      change γ.clamped t ∈ closedBall p 2 at hp
      rw [γ.clamped_eq ht] at hp
      exact hVisits t ht hp
    have hlen := transport_subcurve_length_le hσ γ hS hNear ha hab hb hDiam
    calc
      γ.arcLengthMeasure S ≤ γ.arcLengthMeasure (Icc a b) := measure_mono hsub
      _ = (γ.subcurve a b ha hab hb).length := (γ.length_subcurve ha hab hb).symm
      _ ≤ ENNReal.ofReal ((M * 4 + 1) / m) := by
        rw [← ENNReal.ofReal_toReal (γ.subcurve a b ha hab hb).length_ne_top]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hσ.pos).2 (by simpa only [mul_comm] using
          hlen))
  · have hs : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro t ⟨ht, hp⟩
      apply hv
      refine ⟨t, ht, ?_⟩
      change γ.clamped t ∈ closedBall p 2 at hp
      rwa [γ.clamped_eq ht] at hp
    change γ.arcLengthMeasure S ≤ _
    rw [hs, measure_empty]
    exact zero_le

/-- Each visited radius-two ball costs at most a fixed amount, even when the path returns to it
repeatedly. -/
theorem transport_cost_le_of_ball_cover {m M n : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n)
    (hNear : (γ.cost (transportDensity M n σ)).toReal ≤
      stripDist M σ n (γ.toFun 0) (γ.toFun 1) + 1)
    (s : Finset (ℤ × ℤ)) (ρ' : Pt 1 → ℝ≥0∞) (hρ' : ∀ x, ρ' x ≤ ENNReal.ofReal M)
    (hbad : ∀ t ∈ Icc (0 : ℝ) 1, ρ' (γ.toFun t) ≠ transportDensity M n σ (γ.toFun t) →
      ∃ p ∈ s, γ.toFun t ∈ closedBall (label p) 2) :
    (γ.cost ρ').toReal ≤ (γ.cost (transportDensity M n σ)).toReal +
      (M * ((M * 4 + 1) / m)) * (s.card : ℝ) := by
  classical
  let ρ := transportDensity M n σ
  let B := ENNReal.ofReal M
  let K := ENNReal.ofReal ((M * 4 + 1) / m)
  let S (p : ℤ × ℤ) := Icc (0 : ℝ) 1 ∩ γ.clamped ⁻¹' closedBall (label p) 2
  let f (p : ℤ × ℤ) := (S p).indicator fun _ => B
  have hSm p : MeasurableSet (S p) :=
    measurableSet_Icc.inter (isClosed_closedBall.measurableSet.preimage
    γ.continuous_clamped.measurable)
  have hfm p : Measurable (f p) := measurable_const.indicator (hSm p)
  have hsum : Measurable (fun t => ∑ p ∈ s, f p t) := Finset.measurable_sum _ fun p _ => hfm p
  have hCost : γ.cost ρ' ≤ γ.cost ρ + s.card * (B * K) := by
    calc
      γ.cost ρ' ≤ ∫⁻ t, ρ (γ.toFun t) + ∑ p ∈ s, f p t ∂γ.arcLengthMeasure := by
        apply lintegral_mono_ae
        filter_upwards [γ.ae_mem_Icc] with t ht
        by_cases he : ρ' (γ.toFun t) = ρ (γ.toFun t)
        · rw [he]
          exact le_self_add
        · obtain ⟨p, hp, hpt⟩ := hbad t ht he
          have htS : t ∈ S p := ⟨ht, by simpa only [mem_preimage, γ.clamped_eq ht] using hpt⟩
          have hB : B ≤ ∑ j ∈ s, f j t := by
            rw [← indicator_of_mem htS (fun _ => B)]
            exact Finset.single_le_sum (f := fun j => f j t) (fun _ _ => zero_le) hp
          exact (hρ' _).trans (hB.trans le_add_self)
      _ = γ.cost ρ + ∑ p ∈ s, (∫⁻ t, f p t ∂γ.arcLengthMeasure) := by
        rw [lintegral_add_right _ hsum, lintegral_finsetSum _ (fun p _ => hfm p)]
        rfl
      _ ≤ _ := by
        apply add_le_add_right
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p _
        rw [lintegral_indicator_const (hSm p) B]
        exact mul_le_mul_right (transport_ball_length_le hσ γ hS hNear (label p)) _
  have hprod : B * K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hprod' : (s.card : ℝ≥0∞) * (B * K) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hprod
  have hC := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨transport_cost_finite (n := n) hσ γ,
  hprod'⟩) hCost
  dsimp only [B, K] at hC
  rw [ENNReal.toReal_add (transport_cost_finite (n := n) hσ γ) hprod', ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hσ.upper_pos.le,
    ENNReal.toReal_ofReal (div_nonneg (by linarith only [hσ.upper_pos]) hσ.pos.le)] at hC
  simpa only [mul_comm (s.card : ℝ)] using hC

end FPPFluctuations.Shift
