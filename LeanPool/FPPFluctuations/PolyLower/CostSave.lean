/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.Approximation
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.CostPerturbation
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.RadialHits

/-! # Passage-time saving from replacing the middle of a curve

The unchanged outer arcs of the old near-optimal curve can be combined with a
new passage across the changed region. -/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Infra
open IsotropicVariance.Paper.Proofs.Classical
open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace FPPFluctuations.PolyLower

attribute [local instance] NoiseModel.measurableSpace

private theorem poly_cost_split {d : ℕ} (X : Setting d) (ω : X.Ω)
    (γ : RectifiableCurve (Pt d)) {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hb : b ≤ 1) :
    ((γ.subcurve a t ha hat (htb.trans hb)).cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal +
      ((γ.subcurve t b (ha.trans hat) htb hb).cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal =
      ((γ.subcurve a b ha (hat.trans htb) hb).cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal := by
  have hρ : Measurable (fun x => ENNReal.ofReal (X.ρ ω x)) :=
    (X.measurable_ρ.comp measurable_prodMk_left).ennreal_ofReal
  rw [← ENNReal.toReal_add (setting_curve_cost_ne_top X ω _) (setting_curve_cost_ne_top X ω _),
    γ.cost_subcurve_add hρ]

private theorem poly_cost_eq_on_subcurve {d : ℕ} (X : Setting d) (ω ω' : X.Ω)
    (γ : RectifiableCurve (Pt d)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hAgree : ∀ᵐ t ∂γ.arcLengthMeasure.restrict (Icc a b), X.ρ ω' (γ.toFun t) = X.ρ ω (γ.toFun t)) :
    (γ.subcurve a b ha hab hb).cost (fun x => ENNReal.ofReal (X.ρ ω' x)) =
      (γ.subcurve a b ha hab hb).cost (fun x => ENNReal.ofReal (X.ρ ω x)) := by
  have hρ (s : X.Ω) : Measurable (fun x => ENNReal.ofReal (X.ρ s x)) :=
    (X.measurable_ρ.comp measurable_prodMk_left).ennreal_ofReal
  rw [γ.cost_subcurve (hρ ω'), γ.cost_subcurve (hρ ω)]
  exact lintegral_congr_ae (hAgree.mono fun _ h => congrArg ENNReal.ofReal h)

/-- The change in passage time is bounded by the approximation error plus the
new middle passage time minus the old middle cost. -/
theorem passage_change_le_of_outer_agreement {d : ℕ} (X : Setting d) (ω ω' : X.Ω)
    (γ : RectifiableCurve (Pt d)) {ε a b : ℝ}
    (hNear : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω (γ.toFun 0) (γ.toFun 1) + ε)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hLeft : ∀ᵐ t ∂γ.arcLengthMeasure.restrict (Icc 0 a), X.ρ ω' (γ.toFun t) = X.ρ ω (γ.toFun t))
    (hRight : ∀ᵐ t ∂γ.arcLengthMeasure.restrict (Icc b 1), X.ρ ω' (γ.toFun t) = X.ρ ω (γ.toFun t)) :
    X.passTime ω' (γ.toFun 0) (γ.toFun 1) - X.passTime ω (γ.toFun 0) (γ.toFun 1) ≤
      ε + X.passTime ω' (γ.toFun a) (γ.toFun b) -
        ((γ.subcurve a b ha hab hb).cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal := by
  have hSplit₁ := poly_cost_split X ω γ le_rfl ha hab hb
  have hSplit₂ := poly_cost_split X ω γ le_rfl (ha.trans hab) hb le_rfl
  rw [cost_full_subcurve] at hSplit₂
  have h₀ := passTime_le_curve_cost X ω' (γ.subcurve 0 a le_rfl ha (hab.trans hb))
  have h₁ := passTime_le_curve_cost X ω' (γ.subcurve b 1 (ha.trans hab) hb le_rfl)
  rw [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end,
    poly_cost_eq_on_subcurve X ω ω' γ _ _ _ hLeft] at h₀
  rw [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end,
    poly_cost_eq_on_subcurve X ω ω' γ _ _ _ hRight] at h₁
  have hTriangle₀ := TimeConstant.setting_passTime_triangle X ω' (γ.toFun 0) (γ.toFun a) (γ.toFun 1)
  have hTriangle₁ := TimeConstant.setting_passTime_triangle X ω' (γ.toFun a) (γ.toFun b) (γ.toFun 1)
  linarith only [hNear, hSplit₁, hSplit₂, h₀, h₁, hTriangle₀, hTriangle₁]

private theorem poly_agrees_before_visits {d : ℕ} (X : Setting d) (ω ω' : X.Ω)
    (γ : RectifiableCurve (Pt d)) {K : Set (Pt d)} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hAgree : ∀ x ∉ K, X.ρ ω' x = X.ρ ω x)
    (hVisits : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ K → t ∈ Icc a b) :
    (∀ᵐ t ∂γ.arcLengthMeasure.restrict (Icc 0 a), X.ρ ω' (γ.toFun t) = X.ρ ω (γ.toFun t)) ∧
      (∀ᵐ t ∂γ.arcLengthMeasure.restrict (Icc b 1), X.ρ ω' (γ.toFun t) = X.ρ ω (γ.toFun t)) := by
  constructor
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t ∂γ.arcLengthMeasure, t ∉ ({a} : Set ℝ) from
      ae_iff.mpr (by
        rw [show {t : ℝ | ¬t ∉ ({a} : Set ℝ)} = {a} by ext t; simp only [mem_ofPred_eq, not_not]]
        exact γ.arcLengthMeasure_singleton a)] with t ht ht'
    exact hAgree _ fun h => ht (le_antisymm ht'.2 (hVisits t ⟨ht'.1, ht'.2.trans (hab.trans hb)⟩
    h).1)
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t ∂γ.arcLengthMeasure, t ∉ ({b} : Set ℝ) from
      ae_iff.mpr (by
        rw [show {t : ℝ | ¬t ∉ ({b} : Set ℝ)} = {b} by ext t; simp only [mem_ofPred_eq, not_not]]
        exact γ.arcLengthMeasure_singleton b)] with t ht ht'
    exact hAgree _ fun h => ht (le_antisymm
      (hVisits t ⟨ha.trans (hab.trans ht'.1), ht'.2⟩ h).2 ht'.1)

/-- The good-center cost comparison in `polylower`. The two bounds on the ball
are the original shape estimate and the refreshed fast-event estimate. -/
theorem passage_change_le_of_fast_ball {d : ℕ} (X : Setting d) (ω ω' : X.Ω)
    (γ : RectifiableCurve (Pt d)) {ε κ η radius : ℝ} (z : Pt d)
    (hNear : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω (γ.toFun 0) (γ.toFun 1) + ε)
    (hAgree : ∀ x ∉ closedBall z radius, X.ρ ω' x = X.ρ ω x)
    (hGood : ∀ x ∈ closedBall z radius, ∀ y ∈ closedBall z radius,
      dist x y - η ≤ X.passTime ω x y)
    (hFast : ∀ x ∈ closedBall z radius, ∀ y ∈ closedBall z radius,
      X.passTime ω' x y ≤ (1 - κ) * dist x y + η)
    (hVisit : ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ closedBall z radius) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      γ.toFun a ∈ closedBall z radius ∧ γ.toFun b ∈ closedBall z radius ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ closedBall z radius → t ∈ Icc a b) ∧
      X.passTime ω' (γ.toFun 0) (γ.toFun 1) - X.passTime ω (γ.toFun 0) (γ.toFun 1) ≤
        ε + 2 * η - κ * dist (γ.toFun a) (γ.toFun b) := by
  obtain ⟨a, b, ha, hab, hb, hKa, hKb, hVisits⟩ :=
    exists_first_last_visit γ isClosed_closedBall hVisit
  obtain ⟨hLeft, hRight⟩ := poly_agrees_before_visits X ω ω' γ ha hab hb hAgree hVisits
  refine ⟨a, b, ha, hab, hb, hKa, hKb, hVisits, ?_⟩
  have hChange := passage_change_le_of_outer_agreement X ω ω' γ hNear ha hab hb hLeft hRight
  have hOld := passTime_le_curve_cost X ω (γ.subcurve a b ha hab hb)
  rw [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end] at hOld
  have hLower := hGood _ hKa _ hKb
  have hUpper := hFast _ hKa _ hKb
  linarith only [hChange, hOld, hLower, hUpper]

/-- At a center with a close passage, the entry and exit points are separated
by ellipticity and near-optimality, even if the curve returns to the ball. -/
theorem mul_radius_le_mul_dist_add_of_close_passage {d : ℕ} (X : Setting d) (ω : X.Ω)
    (γ : RectifiableCurve (Pt d)) {m M ε a b t radius inner : ℝ} (z : Pt d)
    (hm : 0 < m) (hBounds : ∀ x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hNear : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω (γ.toFun 0) (γ.toFun 1) + ε)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hKa : γ.toFun a ∈ closedBall z radius)
    (hStart : γ.toFun 0 ∉ closedBall z radius)
    (hVisits : ∀ s ∈ Icc (0 : ℝ) 1, γ.toFun s ∈ closedBall z radius → s ∈ Icc a b)
    (ht : t ∈ Icc (0 : ℝ) 1) (hClose : dist (γ.toFun t) z ≤ inner)
    (hInner : inner ≤ radius) :
    m * (radius - inner) ≤ M * dist (γ.toFun a) (γ.toFun b) + ε := by
  have hc : ContinuousOn (fun s => dist (γ.toFun s) z) (Icc 0 a) :=
    fun s hs => ((γ.continuousOn.mono (Icc_subset_Icc le_rfl (hab.trans hb))) s hs).dist
      continuousWithinAt_const
  have hStart' : radius ≤ dist (γ.toFun 0) z :=
    le_of_lt (lt_of_not_ge (fun h => hStart (mem_closedBall.mpr h)))
  obtain ⟨s, hs, hsEq⟩ :=
    intermediate_value_Icc' ha hc (show radius ∈ Icc (dist (γ.toFun a) z) (dist (γ.toFun 0) z)
      from ⟨mem_closedBall.mp hKa, hStart'⟩)
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hab.trans hb)⟩
  have hsa := le_antisymm hs.2 (hVisits s hsI (mem_closedBall.mpr hsEq.le)).1
  have hRadius : dist (γ.toFun a) z = radius := hsa ▸ hsEq
  have hat := hVisits t ht (mem_closedBall.mpr (hClose.trans hInner))
  have hDist : radius - inner ≤ dist (γ.toFun a) (γ.toFun t) := by
    have hTriangle := dist_triangle (γ.toFun a) (γ.toFun t) z
    linarith only [hTriangle, hRadius, hClose]
  have hLower := (TimeConstant.passage_bounds hm.le hBounds (γ.toFun a) (γ.toFun t)).1
  have hCost := passTime_le_curve_cost X ω (γ.subcurve a t ha hat.1 (hat.2.trans hb))
  rw [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end] at hCost
  have hSplit := poly_cost_split X ω γ ha hat.1 hat.2 hb
  have hMid := nearoptimal_subarc X ω γ hNear ha hab hb
  have hUpper := (TimeConstant.passage_bounds hm.le hBounds (γ.toFun a) (γ.toFun b)).2
  change m * dist (γ.toFun a) (γ.toFun t) ≤ X.passTime ω (γ.toFun a) (γ.toFun t) at hLower
  change X.passTime ω (γ.toFun a) (γ.toFun b) ≤ M * dist (γ.toFun a) (γ.toFun b) at hUpper
  have hNonneg : 0 ≤ ((γ.subcurve t b (ha.trans hat.1) hat.2 hb).cost
      (fun x => ENNReal.ofReal (X.ρ ω x))).toReal := ENNReal.toReal_nonneg
  have hScaled := mul_le_mul_of_nonneg_left hDist hm.le
  linarith only [hLower, hCost, hSplit, hMid, hUpper, hNonneg, hScaled]

end FPPFluctuations.PolyLower
