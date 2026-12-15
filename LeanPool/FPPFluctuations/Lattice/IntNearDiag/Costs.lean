/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.IntNearDiag.Fibers

/-!
The tilted cost along an ordered chain. The Monge inequality splits a finite
outside cost at the zero diagonal. Stationarity transports the resulting costs
between translated endpoint pairs.
-/

public section

open Filter MeasureTheory Set

namespace FPPLattice

/-- The real value of the epigraph cost with the supporting slope subtracted. -/
@[expose] noncomputable def intTiltedCost (γ : ℝ) (E : intEpiSpace) (x y : ℝ) : ℝ :=
  (intEpiCost E x y).toReal - γ * (y - x)

theorem int_measurable_tiltedCost (γ x y : ℝ) :
    Measurable (fun E : intEpiSpace => intTiltedCost γ E x y) :=
  ((int_measurable_epiCost x y).ereal_toReal).sub_const _

private theorem int_nearDiag_attain_of_reach {E : intEpiSpace} {γ x y z : ℝ}
    (hs : ∀ a : ℝ, intEpiReach E x y a → γ * (y - x) ≤ a)
    (hz : intEpiReach E x y z) :
    intEpiCost E x y = ((intEpiCost E x y).toReal : EReal) ∧
      intEpiReach E x y (intEpiCost E x y).toReal ∧
      (intEpiCost E x y).toReal ≤ z := by
  obtain ⟨hm, heq⟩ := int_epiCost_attained ⟨_, hs⟩ ⟨z, hz⟩
  have hle : intEpiCost E x y ≤ (z : EReal) := sInf_le ⟨z, hz, rfl⟩
  rw [heq, EReal.coe_le_coe_iff] at hle
  exact ⟨heq, hm, hle⟩

/-- The supporting slope bounds any finite cost from below. -/
theorem int_tiltedCost_nonneg {E : intEpiSpace} {γ x y : ℝ}
    (hs : ∀ a : ℝ, intEpiReach E x y a → γ * (y - x) ≤ a)
    (hf : ∃ a : ℝ, intEpiCost E x y = (a : EReal)) :
    0 ≤ intTiltedCost γ E x y := by
  have hN : ∃ a : ℝ, intEpiReach E x y a := by
    by_contra hn
    obtain ⟨a, ha⟩ := hf
    exact EReal.coe_ne_top a (ha.symm.trans ((int_epiCost_eq_top_iff E x y).mpr hn))
  have hm := (int_epiCost_attained ⟨_, hs⟩ hN).1
  exact sub_nonneg.mpr (hs _ hm)

private theorem int_nearDiag_split_reach {E : intEpiSpace} {γ v x y z c : ℝ}
    (hm : intEpiMonge E) (hd : ∀ w : ℝ, intEpiReach E w (w + v) (γ * v))
    (horder : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x))
    (hc : intEpiReach E x (z + v) c) :
    ∃ a b : ℝ, intEpiReach E x (y + v) a ∧ intEpiReach E y (z + v) b ∧
      a + b ≤ c + γ * v := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨γ * v, c, hd x, hc, (add_comm _ _).le⟩
  rcases eq_or_ne y z with rfl | hyz
  · exact ⟨c, γ * v, hc, hd y, le_rfl⟩
  rcases horder with ⟨hxy', hyz'⟩ | ⟨hzy', hyx'⟩
  · exact hm x y (y + v) (z + v) c (γ * v) (lt_of_le_of_ne hxy' hxy)
      (add_lt_add_left (lt_of_le_of_ne hyz' hyz) v) hc (hd y)
  · obtain ⟨b, a, hb, ha, hab⟩ :=
      hm y x (z + v) (y + v) (γ * v) c (lt_of_le_of_ne hyx' hxy.symm)
        (add_lt_add_left (lt_of_le_of_ne hzy' hyz.symm) v) (hd y) hc
    exact ⟨a, b, ha, hb, (add_comm a b).le.trans (hab.trans (add_comm _ _).le)⟩

/-- A finite outside cost gives finite inside costs and bounds their tilted sum. -/
theorem int_tiltedCost_split {E : intEpiSpace} {γ v x y z : ℝ}
    (hs : ∀ u w a : ℝ, intEpiReach E u w a → γ * (w - u) ≤ a)
    (hd : ∀ w : ℝ, intEpiReach E w (w + v) (γ * v)) (hm : intEpiMonge E)
    (horder : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x))
    (hf : ∃ c : ℝ, intEpiCost E x (z + v) = (c : EReal)) :
    (∃ a : ℝ, intEpiCost E x (y + v) = (a : EReal)) ∧
    (∃ b : ℝ, intEpiCost E y (z + v) = (b : EReal)) ∧
    intTiltedCost γ E x (y + v) + intTiltedCost γ E y (z + v) ≤
      intTiltedCost γ E x (z + v) := by
  obtain ⟨c, hc⟩ := hf
  have hN : ∃ a, intEpiReach E x (z + v) a := by
    by_contra hn
    exact EReal.coe_ne_top c (hc.symm.trans ((int_epiCost_eq_top_iff E x (z + v)).mpr hn))
  have hreach := (int_epiCost_attained ⟨_, hs x (z + v)⟩ hN).1
  obtain ⟨a, b, ha, hb, hab⟩ := int_nearDiag_split_reach hm hd horder hreach
  obtain ⟨hea, _, hla⟩ := int_nearDiag_attain_of_reach (hs x (y + v)) ha
  obtain ⟨heb, _, hlb⟩ := int_nearDiag_attain_of_reach (hs y (z + v)) hb
  refine ⟨⟨_, hea⟩, ⟨_, heb⟩, ?_⟩
  have htilt : γ * (y + v - x) + γ * (z + v - y) = γ * (z + v - x) + γ * v := by
    ring
  unfold intTiltedCost
  linarith only [hla, hlb, hab, htilt]

private theorem int_nearDiag_measurableSet_finite (x y : ℝ) :
    MeasurableSet {E : intEpiSpace | ∃ a : ℝ, intEpiCost E x y = (a : EReal)} := by
  have heq : {E : intEpiSpace | ∃ a : ℝ, intEpiCost E x y = (a : EReal)} =
      {E | intEpiCost E x y ≠ ⊤ ∧ intEpiCost E x y ≠ ⊥} := by
    ext E
    change (∃ a : ℝ, intEpiCost E x y = (a : EReal)) ↔
      intEpiCost E x y ≠ ⊤ ∧ intEpiCost E x y ≠ ⊥
    constructor
    · rintro ⟨a, ha⟩
      rw [ha]
      exact ⟨EReal.coe_ne_top a, EReal.coe_ne_bot a⟩
    · rintro ⟨ht, hb⟩
      exact ⟨_, (EReal.coe_toReal ht hb).symm⟩
  rw [heq]
  exact ((int_measurable_epiCost x y) (measurableSet_singleton ⊤)).compl.inter
    ((int_measurable_epiCost x y) (measurableSet_singleton ⊥)).compl

/-- Under a stationary law, almost-everywhere finiteness is translation invariant. -/
theorem int_ae_epiCost_finite_translate {μ : Measure intEpiSpace} {d : ℝ}
    (hstat : μ.map (intTranslateEpi d) = μ) (x y : ℝ) :
    (∀ᵐ E ∂μ, ∃ a : ℝ, intEpiCost E (x + d) (y + d) = (a : EReal)) ↔
      (∀ᵐ E ∂μ, ∃ a : ℝ, intEpiCost E x y = (a : EReal)) := by
  conv_lhs => rw [← hstat]
  rw [ae_map_iff (int_continuous_translateEpi d).measurable.aemeasurable
    (int_nearDiag_measurableSet_finite (x + d) (y + d))]
  simp only [int_epiCost_translate]

private theorem int_nearDiag_tiltedCost_translate (γ : ℝ) (E : intEpiSpace) (d x y : ℝ) :
    intTiltedCost γ (intTranslateEpi d E) (x + d) (y + d) = intTiltedCost γ E x y := by
  unfold intTiltedCost
  rw [int_epiCost_translate, add_sub_add_right_eq_sub]

/-- Under a stationary law, integrability of the tilted cost is translation invariant. -/
theorem int_integrable_tiltedCost_translate {μ : Measure intEpiSpace} {d : ℝ}
    (hstat : μ.map (intTranslateEpi d) = μ) (γ x y : ℝ) :
    Integrable (fun E => intTiltedCost γ E (x + d) (y + d)) μ ↔
      Integrable (fun E => intTiltedCost γ E x y) μ := by
  conv_lhs => rw [← hstat]
  rw [integrable_map_measure (int_measurable_tiltedCost γ (x + d) (y + d)).aestronglyMeasurable
    (int_continuous_translateEpi d).measurable.aemeasurable]
  change Integrable (fun E => intTiltedCost γ (intTranslateEpi d E) (x + d) (y + d)) μ ↔ _
  simp only [int_nearDiag_tiltedCost_translate]

/-- Under a stationary law, the mean tilted cost is translation invariant. -/
theorem int_integral_tiltedCost_translate {μ : Measure intEpiSpace} {d : ℝ}
    (hstat : μ.map (intTranslateEpi d) = μ) (γ x y : ℝ) :
    (∫ E, intTiltedCost γ E (x + d) (y + d) ∂μ) =
      ∫ E, intTiltedCost γ E x y ∂μ := by
  conv_lhs => rw [← hstat]
  rw [integral_map (int_continuous_translateEpi d).measurable.aemeasurable
    (int_measurable_tiltedCost γ (x + d) (y + d)).aestronglyMeasurable]
  simp only [int_nearDiag_tiltedCost_translate]

end FPPLattice
