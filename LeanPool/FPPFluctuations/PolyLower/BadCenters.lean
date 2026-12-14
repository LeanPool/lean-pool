/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.LocalizedVersion
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Local events for bad centers

An event defined by all endpoint pairs in a ball has a version measured by
the noise in a deterministic enlargement of that ball. -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Filter Metric
open IsotropicVariance.Paper.Proofs.Classical
open scoped ENNReal

namespace FPPFluctuations.PolyLower

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- A ball is bad if one of its endpoint pairs beats Euclidean distance by
more than the prescribed tolerance. -/
def badCenter (X : Setting.{u} 1) (z : Pt 1) (R η : ℝ) : Set X.Ω :=
  {ω | ∃ x ∈ closedBall z R, ∃ y ∈ closedBall z R, X.passTime ω x y < dist x y - η}

/-- An enlarged ball supporting the bad-center event. -/
noncomputable def badCenterNoiseRadius (m M R : ℝ) : ℝ := R + (M * (2 * R) + 1) / m + 2

/-- The bad-center event has a version measurable for the information in the
enlarged ball. The equivalence holds on one full-measure set of old fields. -/
theorem exists_badCenter_version (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (z : Pt 1) (R η : ℝ) :
    ∃ B : Set X.Ω, MeasurableSet[X.info (closedBall z (badCenterNoiseRadius m M R))] B ∧
      B =ᵐ[X.P] badCenter X z R η := by
  let A := closedBall z R
  let U := closedBall z (badCenterNoiseRadius m M R)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure X.P
  have hM : 0 ≤ M := hm.le.trans ((hX ω₀ z).1.trans (hX ω₀ z).2)
  have hPair (a : A × A) : ∃ V : X.Ω → ℝ, Measurable[X.info U] V ∧
      V =ᵐ[X.P] fun ω => X.passTime ω a.1 a.2 := by
    obtain ⟨V, hV, hEq⟩ := exists_localized_passTime_version X hm hX a.1 a.2
    refine ⟨V, hV.mono (X.info_mono ?_) le_rfl, hEq⟩
    intro x hx
    have ha := a.1.property
    have hb := a.2.property
    change dist (a.1 : Pt 1) z ≤ R at ha
    change dist (a.2 : Pt 1) z ≤ R at hb
    have hdist : dist (a.1 : Pt 1) a.2 ≤ 2 * R := by
      have h := dist_triangle_right (a.1 : Pt 1) a.2 z
      linarith only [h, ha, hb]
    have hD : (M * dist (a.1 : Pt 1) a.2 + 1) / m ≤ (M * (2 * R) + 1) / m :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hdist hM) le_rfl) hm.le
    have hx' := mem_ball.mp hx
    exact mem_closedBall.mpr <| by
      dsimp only [badCenterNoiseRadius]
      linarith only [hx', hD, ha, dist_triangle x (a.1 : Pt 1) z]
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense (A × A)
  let : Countable D := hCount.to_subtype
  choose V hV hEq using fun d : D => hPair d
  let B : Set X.Ω := ⋃ d : D, {ω | V d ω < dist (d.val.1 : Pt 1) d.val.2 - η}
  refine ⟨B, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun d => measurableSet_lt (hV d) measurable_const
  have hAll := ae_all_iff.2 hEq
  filter_upwards [hAll] with ω hω
  constructor
  · intro h
    obtain ⟨d, hd⟩ := mem_iUnion.mp h
    change V d ω < _ at hd
    rw [hω d] at hd
    exact ⟨d.val.1, d.val.1.property, d.val.2, d.val.2.property, hd⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    let W := {a : A × A | X.passTime ω a.1 a.2 < dist (a.1 : Pt 1) a.2 - η}
    have hcoe : Continuous (fun a : A × A => ((a.1 : Pt 1), (a.2 : Pt 1))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
      continuous_snd)
    have hOpen : IsOpen W := isOpen_lt ((Proofs.Profiles.continuous_passTime (fun ω x => (hX ω x).2)
    ω).comp hcoe)
      ((continuous_dist.comp hcoe).sub continuous_const)
    obtain ⟨a, haD, haW⟩ := hDense.exists_mem_open hOpen
      ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
    let d : D := ⟨a, haD⟩
    apply mem_iUnion.mpr
    refine ⟨d, ?_⟩
    change V d ω < _
    rw [hω d]
    exact haW

/-- Closed balls have null boundary in the planar ambient space. -/
theorem poly_volume_frontier_closedBall_eq_zero (z : Pt 1) (R : ℝ) :
    volume (frontier (closedBall z R)) = 0 :=
  measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume z R)

/-- Regional events in pairwise disjoint closed balls are jointly independent. -/
theorem poly_iIndepSet_of_closedBalls {ι : Type} [Countable ι] (X : Setting.{u} 1)
    (z : ι → Pt 1) (R : ℝ) (B : ι → Set X.Ω)
    (hB : ∀ i, MeasurableSet[X.info (closedBall (z i) R)] (B i))
    (hDisj : Pairwise fun i j => Disjoint (closedBall (z i) R) (closedBall (z j) R)) :
    iIndepSet B X.P := by
  have h := X.iIndep_info ι (fun i => closedBall (z i) R) (fun _ => measurableSet_closedBall)
    (fun i => poly_volume_frontier_closedBall_eq_zero (z i) R)
    (fun i j hij => (hDisj hij).mono interior_subset interior_subset)
  exact h.iIndepSets'.iIndepSet_of_mem hB
    (fun i => (X.info_le _) _ (hB i))

end FPPFluctuations.PolyLower
