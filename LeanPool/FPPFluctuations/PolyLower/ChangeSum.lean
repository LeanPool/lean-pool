/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Curves.Natural
import LeanPool.FPPFluctuations.PolyLower.CostSave
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.ReplacementBound

/-! # Summing local changes along the same old curve -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Infra
open IsotropicVariance.Paper.Proofs.Classical
open MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.PolyLower

universe u

/-- A curve visits an enlarged ball. -/
def visitsBall (γ : RectifiableCurve (Pt 1)) (z : Pt 1) (R : ℝ) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, dist (γ.toFun t) z ≤ R

/-- A close visit with the starting point outside the enlarged ball. -/
def closePassage (γ : RectifiableCurve (Pt 1)) (z : Pt 1) (r : ℝ) : Prop :=
  γ.toFun 0 ∉ closedBall z (r + 2) ∧ visitsBall γ z (r / 4)

private theorem poly_dist_le_diameter {z x y : Pt 1} {R : ℝ}
    (hx : x ∈ closedBall z R) (hy : y ∈ closedBall z R) : dist x y ≤ 2 * R := by
  linarith only [dist_triangle_right x y z, mem_closedBall.mp hx, mem_closedBall.mp hy]

/-- The sum of changes is controlled by the number of visits, close passages,
and visited bad centers. Each summand uses the same old near-optimal curve. -/
theorem sum_passage_change_le {ι : Type*} (X : Setting.{u} 1)
    {m M ε r κ δ : ℝ} (hm : 0 < m) (hM : 0 < M) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hr : 2 ≤ r) (hε1 : ε ≤ 1) (hmr : ε ≤ m * r / 4)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (s : Finset ι) (z : ι → Pt 1) (bad : ι → Prop) (ω : X.Ω) (ω' : ι → X.Ω)
    (γ : RectifiableCurve (Pt 1))
    (hNear : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω (γ.toFun 0) (γ.toFun 1) + ε)
    (hAgree : ∀ i ∈ s, ∀ x ∉ closedBall (z i) (r + 2), X.ρ (ω' i) x = X.ρ ω x)
    (hFast : ∀ i ∈ s, ∀ x ∈ closedBall (z i) (r + 2), ∀ y ∈ closedBall (z i) (r + 2),
      X.passTime (ω' i) x y ≤ (1 - κ) * dist x y + δ * r)
    (hGood : ∀ i ∈ s, ¬bad i → ∀ x ∈ closedBall (z i) (r + 2), ∀ y ∈ closedBall (z i) (r + 2),
      dist x y - δ * r ≤ X.passTime ω x y) :
    open scoped Classical in
    let V := s.filter (fun i => visitsBall γ (z i) (r + 2))
    let J := s.filter (fun i => closePassage γ (z i) r)
    let B := V.filter bad
    let A := κ * (m / (2 * M))
    let D := (M / m) * (4 * M + 1)
    (∑ i ∈ s, (X.passTime (ω' i) (γ.toFun 0) (γ.toFun 1) -
      X.passTime ω (γ.toFun 0) (γ.toFun 1))) ≤
        (s.card : ℝ) * ε + (V.card : ℝ) * (2 * δ * r) +
          (B.card : ℝ) * ((D + A) * r) - (J.card : ℝ) * (A * r) := by
  classical
  dsimp only
  let V := s.filter (fun i => visitsBall γ (z i) (r + 2))
  let J := s.filter (fun i => closePassage γ (z i) r)
  let B := V.filter bad
  let A := κ * (m / (2 * M))
  let D := (M / m) * (4 * M + 1)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hδr : 0 ≤ 2 * δ * r := by positivity
  have hUV (i : ι) (hi : i ∈ s) (h : closePassage γ (z i) r) : i ∈ V := by
    obtain ⟨t, ht, htr⟩ := h.2
    exact Finset.mem_filter.mpr ⟨hi, t, ht, htr.trans (by linarith only [hr])⟩
  have hBound (i : ι) (hi : i ∈ s) :
      X.passTime (ω' i) (γ.toFun 0) (γ.toFun 1) - X.passTime ω (γ.toFun 0) (γ.toFun 1) ≤
        ε + (if i ∈ V then 2 * δ * r else 0) + (if i ∈ B then (D + A) * r else 0) -
          (if i ∈ J then A * r else 0) := by
    by_cases hV : i ∈ V
    · have hVisit := (Finset.mem_filter.mp hV).2
      have hVisit' : ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ closedBall (z i) (r + 2) := hVisit
      by_cases hbad : bad i
      · have hB : i ∈ B := Finset.mem_filter.mpr ⟨hV, hbad⟩
        have hChange := passage_change_le_of_visit X hm hX ω (ω' i) γ hNear isClosed_closedBall
          (fun _ hx _ hy => poly_dist_le_diameter hx hy) (hAgree i hi) hVisit'
        have hscale : M * (2 * (r + 2)) + ε ≤ (4 * M + 1) * r := by
          nlinarith only [hr, hε1, hM, mul_nonneg hM.le (sub_nonneg.mpr hr)]
        have hChange' := hChange.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hscale (div_nonneg hM.le hm.le)))
        have hA' : 0 ≤ A * r := by positivity
        have hRearrange : M / m * ((4 * M + 1) * r) = D * r := by simp only [D, mul_assoc]
        rw [hRearrange] at hChange'
        by_cases hJ : i ∈ J <;> simp only [ite_eq_left hV, ite_eq_left hB, hJ, ite_true, ite_false]
        <;>
          nlinarith only [hChange', hδr, hA']
      · have hB : i ∉ B := fun hb => hbad (Finset.mem_filter.mp hb).2
        obtain ⟨a, b, ha, hab, hb, hKa, _hKb, hVisits, hChange⟩ :=
          passage_change_le_of_fast_ball X ω (ω' i) γ (z i) hNear (hAgree i hi)
            (hGood i hi hbad) (hFast i hi) hVisit'
        by_cases hJ : i ∈ J
        · obtain ⟨hStart, t, ht, hClose⟩ := (Finset.mem_filter.mp hJ).2
          have hChord := mul_radius_le_mul_dist_add_of_close_passage X ω γ (z i) hm (hX ω)
            hNear ha hab hb hKa hStart hVisits ht hClose (by linarith only [hr])
          have hD₁ : m / (2 * M) * r ≤ dist (γ.toFun a) (γ.toFun b) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith only [hChord, hmr, hm, hr, mul_nonneg hm.le (sub_nonneg.mpr hr)]
          have hGain := mul_le_mul_of_nonneg_left hD₁ hκ.le
          rw [← mul_assoc, show κ * (m / (2 * M)) = A from rfl] at hGain
          rw [ite_eq_left hV, ite_eq_right hB, ite_eq_left hJ]
          linarith only [hChange, hGain]
        · rw [ite_eq_left hV, ite_eq_right hB, ite_eq_right hJ]
          linarith only [hChange, mul_nonneg hκ.le (dist_nonneg (x := γ.toFun a) (y := γ.toFun b))]
    · have hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∉ closedBall (z i) (r + 2) :=
        fun t ht h => hV (Finset.mem_filter.mpr ⟨hi, t, ht, mem_closedBall.mp h⟩)
      have hB : i ∉ B := fun hb => hV (Finset.mem_filter.mp hb).1
      have hJ : i ∉ J := fun hj => hV (hUV i hi (Finset.mem_filter.mp hj).2)
      simpa only [ite_eq_right hV, ite_eq_right hB, ite_eq_right hJ, add_zero, sub_zero] using
        passage_change_le_of_avoids X ω (ω' i) γ hNear (hAgree i hi) hAvoid
  change _ ≤ (s.card : ℝ) * ε + (V.card : ℝ) * (2 * δ * r) +
    (B.card : ℝ) * ((D + A) * r) - (J.card : ℝ) * (A * r)
  refine (Finset.sum_le_sum hBound).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hSum (t : Finset ι) (ht : t ⊆ s) (a : ℝ) :
      (∑ i ∈ s, if i ∈ t then a else 0) = t.card * a := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ht,
      Finset.sum_const, nsmul_eq_mul]
  rw [hSum V (Finset.filter_subset _ _), hSum J (Finset.filter_subset _ _),
    hSum B ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), Finset.sum_const,
    nsmul_eq_mul]

end FPPFluctuations.PolyLower
