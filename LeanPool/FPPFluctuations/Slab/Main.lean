/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Direction.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Slab.Geometry
import LeanPool.FPPFluctuations.Slab.Surgery
import LeanPool.FPPFluctuations.Tube.Final
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Path
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.ExistsNearOptimal
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SetVersion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The rectangle event at a large record -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Cells
open FPPFluctuations.Exp FPPFluctuations.Direction FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Slab

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem slab_eventually_small_tail {C c σ p : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hp : 0 < p) : ∀ᶠ r : ℝ in atTop, C * Real.exp (-(c * r ^ σ)) < p := by
  have ht := (Real.tendsto_exp_atBot.comp
    ((tendsto_rpow_atTop hσ).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C
  rw [mul_zero] at ht
  simpa only [Function.comp_apply, neg_mul] using ht.eventually_lt_const hp

private theorem slab_axis_infDist_lower (s : ℝ) (x : Pt 1) :
    |trv x| ≤ Metric.infDist x (line[ℝ, pt 0 0, pt s 0] : Set (Pt 1)) := by
  apply (Metric.le_infDist ⟨pt 0 0, left_mem_affineSpan_pair ℝ _ _⟩).mpr
  intro y hy
  change y ∈ line[ℝ, pt 0 0, pt s 0] at hy
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hy
  obtain ⟨t, rfl⟩ := hy
  simpa only [tube_lineMap_pt, mul_zero, add_zero, tube_trv_pt, sub_zero] using
    (tube_dist_bounds x (AffineMap.lineMap (pt 0 0) (pt s 0) t)).2.1

private theorem slab_axis_endpoints (s : ℝ) (W : ℝ) (hW : 0 ≤ W) :
    (0 : Pt 1) ∈ vseg 0 0 W ∧ (s • e₁ : Pt 1) ∈ vseg (0 + s) 0 W := by
  simp [vseg, trv, show 0 ≤ W / 2 by positivity]

/-- Corollary slab conditional on Lemma negative and the free part of Lemma direction. -/
theorem slab_of_neg_of_dir (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
    (hdir : ∃ C c₀ σ R₁ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ R₀ : ℝ, R₁ ≤ R₀ → ∀ n : ℝ, 1 ≤ n →
      X.P {ω | ∃ γ : RectifiableCurve (Pt 1), IsFreeRoute (X.ρ ω) 0 (n • e₁) 1 γ ∧
          ∃ t ∈ Icc (0 : ℝ) 1,
            (R₀ ≤ dist (γ.toFun t) 0 ∧ Pt.lon (γ.toFun t) < dist (γ.toFun t) 0 / 2) ∨
            (R₀ ≤ dist (γ.toFun t) (n • e₁) ∧
              n - Pt.lon (γ.toFun t) < dist (γ.toFun t) (n • e₁) / 2)} ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ * R₀ ^ σ)))) :
    ∃ B₁ c₁ p₁ s₀ : ℝ, 0 < B₁ ∧ 0 < c₁ ∧ 0 < p₁ ∧ ∀ s : ℝ, s₀ ≤ s → IsRecord X s →
      ∃ E : Set X.Ω, MeasurableSet[X.info (rectE1 s (B₁ * wScale X s))] E ∧
        ENNReal.ofReal p₁ ≤ X.P E ∧
        ∀ᵐ ω ∂X.P, ω ∈ E →
          X.setTime M (rectE1 s (B₁ * wScale X s)) ω 0 (s • e₁) ≤ s - c₁ * envelope X s := by
  obtain ⟨c, p, Lneg, hc, hp, hneg⟩ := hneg
  obtain ⟨Cd, cd, σ, R₁, hcd, hσ, hdir⟩ := hdir
  obtain ⟨Ct, ct, ε, Lt, hct, hε, htube⟩ := tube_of_trialScale.{u} m M 1 zero_lt_one le_rfl
  have hp₄ : 0 < p / 4 := by positivity
  obtain ⟨R, hR⟩ := ((slab_eventually_small_tail (C := Cd) hcd hσ hp₄).and
    (eventually_ge_atTop (max 2 R₁))).exists
  obtain ⟨H, hH⟩ := ((slab_eventually_small_tail (C := Ct) hct
    (by norm_num : (0 : ℝ) < 2) hp₄).and (eventually_ge_atTop (2 : ℝ))).exists
  have htailT : Ct * Real.exp (-ct * H ^ 2) ≤ p / 4 := by
    simpa only [Real.rpow_ofNat, neg_mul] using hH.1.le
  have hR₂ : 2 ≤ R := (le_max_left _ _).trans hR.2
  have hR₁ : R₁ ≤ R := (le_max_right _ _).trans hR.2
  have heps : ∀ᶠ s in atTop, envelope X s / s < ε :=
    (tendsto_envelope_div X hnorm hm hX).eventually_lt_const hε
  have hlarge : ∀ᶠ s : ℝ in atTop, (1 + 4 * M * R) / (c / 2) ≤ s ^ rhoExp :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num [rhoExp]))) _
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1
    (heps.and (hlarge.and ((eventually_ge_atTop (max Lneg Lt)).and
      (eventually_gt_atTop (2 * R)))))
  refine ⟨2 * H, c / 2, p / 2, s₀, by linarith [hH.2], by positivity, by positivity, ?_⟩
  intro s hs₀s hsrec
  have ⟨hsε, hsave, hsL, hsR⟩ := hs₀ s hs₀s
  have hs : 1 ≤ s := hsrec.1
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have htrial := trialScale_envelope X hs
  have hAone : 1 ≤ envelope X s :=
    (Real.one_le_rpow hs (by norm_num [rhoExp])).trans htrial.2.1
  have hw : 1 ≤ wScale X s := by
    unfold wScale
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hs hAone)
  have heqW : trialW s (envelope X s) s = wScale X s := by
    simp [trialW, trialQ, wScale, div_self hspos.ne']
  have hb : 2 ≤ (2 * H) * wScale X s := calc
    2 ≤ 2 * H := by linarith [hH.2]
    _ ≤ _ := le_mul_of_one_le_right (by linarith [hH.2]) hw
  have hwidth : H * wScale X s ≤ (2 * H) * wScale X s - 2 := by
    have hh := le_mul_of_one_le_right (show 0 ≤ H by linarith [hH.2]) hw
    linarith [hH.2]
  let y : Pt 1 := s • e₁
  let G : Set X.Ω := {ω | X.TRV s ω ≤ s - c * envelope X s}
  let T : Set X.Ω := {ω | ∃ v ∈ vseg 0 0 (trialW s (envelope X s) s),
    ∃ w ∈ vseg (0 + s) 0 (trialW s (envelope X s) s),
      ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) univ v w γ ∧
        ∃ t ∈ Icc (0 : ℝ) 1, H * trialW s (envelope X s) s <
          Metric.infDist (γ.toFun t) (line[ℝ, pt 0 0, pt (0 + s) 0] : Set (Pt 1))}
  let D : Set X.Ω := {ω | ∃ γ : RectifiableCurve (Pt 1), IsFreeRoute (X.ρ ω) 0 y 1 γ ∧
    ∃ t ∈ Icc (0 : ℝ) 1,
      (R ≤ dist (γ.toFun t) 0 ∧ Pt.lon (γ.toFun t) < dist (γ.toFun t) 0 / 2) ∨
      (R ≤ dist (γ.toFun t) y ∧ s - Pt.lon (γ.toFun t) < dist (γ.toFun t) y / 2)}
  have hT : X.P T ≤ ENNReal.ofReal (p / 4) :=
    (htube X hnorm hm hX s (envelope X s) ((le_max_right _ _).trans hsL) htrial
      ((div_lt_iff₀ hspos).mp hsε).le s (by simp) le_rfl 0 0 0 H
      (by simpa only [sub_self, abs_zero] using hspos.le) (by linarith [hH.2])).trans
        (ENNReal.ofReal_le_ofReal htailT)
  have hD : X.P D ≤ ENNReal.ofReal (p / 4) :=
    (hdir R hR₁ s hs).trans (ENNReal.ofReal_le_ofReal hR.1.le)
  have hbound : X.IsUpperBound M := fun ω z => (hX ω z).2
  obtain ⟨V, _, _, hV, hVae⟩ := Infra.Slab.exists_setTime_version X hbound
    (slab_isClosed_rectE1 s _) (slab_convex_rectE1 s _)
  let E : Set X.Ω := {ω | V ω (0, y) ≤ s - (c / 2) * envelope X s}
  obtain ⟨hstart, hend⟩ := slab_rectE1_endpoints hspos.le (zero_le_two.trans hb)
  refine ⟨E, X.info_mono interior_subset E
    (measurableSet_le ((measurable_pi_apply (0, y)).comp hV) measurable_const), ?_, ?_⟩
  · have hcover : G ≤ᵐ[X.P] E ∪ (T ∪ D) := by
      filter_upwards [hVae] with ω hω hG
      by_cases hbad : ω ∈ T ∪ D
      · exact Or.inr hbad
      have hnT : ω ∉ T := fun ht => hbad (Or.inl ht)
      have hnD : ω ∉ D := fun hd => hbad (Or.inr hd)
      obtain ⟨γ, hγ⟩ := Proofs.SlabComparison.exists_oneOptimal X ω 0 y
      have hfree : IsFreeRoute (X.ρ ω) 0 y 1 γ :=
        ⟨hγ.1, hγ.2.1, by
          simpa only [tube_passTime_eq_restricted_univ, Setting.passTime] using hγ.2.2.2⟩
      have hc₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hr : R ≤ dist (γ.toFun t) 0) :
          dist (γ.toFun t) 0 / 2 ≤ Pt.lon (γ.toFun t) :=
        le_of_not_gt fun h => hnD ⟨γ, hfree, t, ht, Or.inl ⟨hr, h⟩⟩
      have hc₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hr : R ≤ dist (γ.toFun t) y) :
          dist (γ.toFun t) y / 2 ≤ s - Pt.lon (γ.toFun t) :=
        le_of_not_gt fun h => hnD ⟨γ, hfree, t, ht, Or.inr ⟨hr, h⟩⟩
      have hconf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          |trv (γ.toFun t)| ≤ (2 * H) * wScale X s - 2 := by
        obtain ⟨hv, hy⟩ := slab_axis_endpoints s (trialW s (envelope X s) s)
          (Real.sqrt_nonneg _)
        have hdist : Metric.infDist (γ.toFun t)
            (line[ℝ, pt 0 0, pt (0 + s) 0] : Set (Pt 1)) ≤ H * trialW s (envelope X s) s :=
          le_of_not_gt fun h => hnT ⟨0, hv, y, hy, γ, hγ, t, ht, h⟩
        rw [zero_add, heqW] at hdist
        exact (slab_axis_infDist_lower s _).trans (hdist.trans hwidth)
      have hM : 0 ≤ M := hm.le.trans ((hX ω 0).1.trans (hX ω 0).2)
      have hroute := slab_setTime_le_of_confined_route X hM hbound ω hR₂ hsR hb
        hfree hconf hc₀ hc₁
      refine Or.inl ?_
      change V ω (0, y) ≤ s - (c / 2) * envelope X s
      rw [hω 0 hstart y hend]
      have hbudget := (div_le_iff₀ (show 0 < c / 2 by positivity)).mp
        (hsave.trans htrial.2.1)
      change X.TRV s ω ≤ s - c * envelope X s at hG
      linarith only [hroute, hbudget, hG]
    have hG := hneg s ((le_max_left _ _).trans hsL) hsrec
    refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (p / 2)) ENNReal.ofReal_ne_top ?_
    calc
      ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) = ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ X.P G := hG
      _ ≤ X.P (E ∪ (T ∪ D)) := measure_mono_ae hcover
      _ ≤ X.P E + (X.P T + X.P D) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ X.P E + ENNReal.ofReal (p / 2) := by
        apply add_le_add le_rfl
        refine (add_le_add hT hD).trans_eq ?_
        rw [← ENNReal.ofReal_add hp₄.le hp₄.le]
        congr 1
        ring
  · filter_upwards [hVae] with ω hω hE
    exact (hω 0 hstart y hend).symm.le.trans hE

end FPPFluctuations.Slab
