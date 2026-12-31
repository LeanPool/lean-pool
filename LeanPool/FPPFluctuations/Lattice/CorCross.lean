/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorCross.Disjoint
import LeanPool.FPPFluctuations.Lattice.CorCross.Geometry
import LeanPool.FPPFluctuations.Lattice.CorCross.RateComparison
import LeanPool.FPPFluctuations.Lattice.CorCross.Scales
import LeanPool.FPPFluctuations.Lattice.CorSavings
import LeanPool.FPPFluctuations.Lattice.CorTube
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Topology.Order.IntermediateValue
import LeanPool.FPPFluctuations.Lattice.CorRate.Positive
import LeanPool.FPPFluctuations.Lattice.CorRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.StrictCmp

/-!
# One fast crossing versus two edge-disjoint crossings

The comparison with a prescribed free rate is used in power.tex, lines 728–736.
The exponential choice of the corridor aspect ratio is from corridors.tex, lines 273–307.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corCross_real_secant {u v : EReal} {d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u < ⊤) (hv' : v < ⊤) (h : v ≤ u + (d : EReal)) :
    v.toReal ≤ u.toReal + d := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add, EReal.coe_toReal hu'.ne ((EReal.bot_lt_coe 0).trans_le hu).ne',
    EReal.coe_toReal hv'.ne ((EReal.bot_lt_coe 0).trans_le hv).ne']
  exact h

private theorem corCross_exists_small_window (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℤ, |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
      ∀ a ∈ Ioo 0 B, corRate P μ k z a ≤ (r : EReal) := by
  obtain ⟨A, hA, q, hq, hprob⟩ := corRate_exists_positive_budget F hgap P hP μ hμ
  obtain ⟨A', _, hA', _, hprops⟩ := corRate_properties F hexp hzero hgap P hP μ hμ
  let aMax := min A A'
  have haMax : 0 < aMax := lt_min hA hA'
  have hmid : aMax / 2 < aMax := by linarith
  let p := min q 1
  have hp : 0 < p := lt_min hq zero_lt_one
  have hp₁ : p ≤ 1 := min_le_right _ _
  have hpTop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp₁
  let Λ : ℝ := 3 * (-Real.log p.toReal)
  have hΛ : 0 ≤ Λ := mul_nonneg (by norm_num)
    (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
      (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hp₁)))
  let B := min (aMax / 2) (r * aMax / (2 * Λ + 1))
  have hden : 0 < 2 * Λ + 1 := by linarith
  refine ⟨B, lt_min (by positivity) (div_pos (mul_pos hr haMax) hden), ?_⟩
  intro k hk z a ha
  have hA₁ : aMax / 2 < A := hmid.trans_le (min_le_left _ _)
  have hA₂ : aMax / 2 < A' := hmid.trans_le (min_le_right _ _)
  have hboundTerm (n : ℕ) : corRateTerm P μ k z (aMax / 2) n ≤ (Λ : EReal) := by
    let d : ℝ := (n + 1 : ℝ) * corRadius k z.val
    have hd : 0 < d := mul_pos (by positivity) (Nat.cast_pos.mpr (corRadius_pos k z.property))
    have hpow : p ^ (3 * corRadius k z.val * (n + 1)) ≤
        P (corFreeEvent 0 ((n + 1) • z.val)
          (((n + 1 : ℕ) : ℝ) * (μ.val (point z.val) - (aMax / 2) * corRadius k z.val))) :=
      (pow_le_pow_left (min_le_left q 1) _).trans (hprob k hk z.val _ hA₁ (n + 1))
    have hlog := ENNReal.log_monotone hpow
    rw [ENNReal.log_pow, ENNReal.log_pos_real hp.ne' hpTop] at hlog
    have hcost : corFreeCost P z.val (μ.val (point z.val) - (aMax / 2) * corRadius k z.val)
        (n + 1) ≤ ((Λ * d : ℝ) : EReal) := by
      have h := EReal.neg_le_neg_iff.mpr hlog
      rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, ← EReal.coe_neg] at h
      rw [corFreeCost]
      refine h.trans_eq (congrArg (fun x : ℝ => (x : EReal)) ?_)
      push_cast
      dsimp [Λ, d]
      ring
    rw [corRateTerm_eq_freeCost]
    change _ / (d : EReal) ≤ _
    calc
      _ ≤ ((Λ * d : ℝ) : EReal) / (d : EReal) :=
        EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd.le) hcost
      _ = (Λ : EReal) := by rw [← EReal.coe_div, mul_div_cancel_right₀ _ hd.ne']
  have hbound : corRate P μ k z (aMax / 2) ≤ (Λ : EReal) :=
    (iInf_le (fun n => corRateTerm P μ k z (aMax / 2) n) 0).trans (hboundTerm 0)
  obtain ⟨hf, _, hconv, _, hrateZero, _⟩ := hprops k hk z
  have hmidBound := EReal.toReal_le_toReal hbound
    ((EReal.bot_lt_coe 0).trans_le (hf _ hA₂).1).ne' (EReal.coe_ne_top Λ)
  rw [EReal.toReal_coe] at hmidBound
  have haMid : a ≤ aMax / 2 := ha.2.le.trans (min_le_left _ _)
  have haA : a < A' := haMid.trans_lt hA₂
  let t := 2 * a / aMax
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) ha.1.le) haMax.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ haMax).mpr (by linarith)
  have hsum : (1 - t) + t = 1 := sub_add_cancel _ _
  have hcv := hconv.2 (show 0 ∈ Iio A' from hA') hA₂ (sub_nonneg.mpr ht₁) ht hsum
  have hcoord : (1 - t) • (0 : ℝ) + t • (aMax / 2) = a := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    dsimp [t]
    field_simp
  rw [hcoord] at hcv
  dsimp only at hcv
  rw [hrateZero 0 le_rfl, EReal.toReal_zero] at hcv
  simp only [smul_eq_mul, mul_zero, zero_add] at hcv
  have hsmall : a * (2 * Λ + 1) ≤ r * aMax :=
    (le_div_iff₀ hden).mp (ha.2.le.trans (min_le_right _ _))
  have htΛ : t * Λ ≤ r := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ haMax).mpr
    nlinarith only [hsmall, ha.1]
  have hreal := hcv.trans ((mul_le_mul_of_nonneg_left hmidBound ht).trans htΛ)
  rw [← EReal.coe_toReal (hf a haA).2.1.ne
    ((EReal.bot_lt_coe 0).trans_le (hf a haA).1).ne']
  exact EReal.coe_le_coe_iff.mpr hreal

private theorem corCross_endpoint_bound {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {B : ℝ} (hB : 0 ≤ B) (hμ : ∀ x : Pt 1, μ.val x ≤ B * ‖x‖)
    (hzero : ∀ (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ), a < 0 →
      Tendsto (corRateTerm P μ 0 z a) atTop (𝓝 0))
    {k : ℤ} (hk : |k| ≤ 1) (z : {z : Vertex 1 // z ≠ 0})
    {b h S M₀ : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hr : (((99 / 100 : ℝ) * b * h / corRadius k z.val : ℝ) : EReal) ≤
      corRate P μ k z ((S - (M₀ + 12 * B + 2) * h) / corRadius k z.val))
    {u v : Vertex 1} (hu : u ∈ corTube k z.val h) (hv : v ∈ corTube k z.val h) :
    P (corFreeEvent u v (μ.val (point (v - u)) - (S - M₀ * h) + h)) ≤
      ENNReal.ofReal (Real.exp (-((98 / 100 : ℝ) * b * h))) := by
  let ℓ : ℝ := corRadius k z.val
  let a' := (S - (M₀ + 12 * B + 2) * h) / ℓ
  have hℓ : 0 < ℓ := Nat.cast_pos.mpr (corRadius_pos k z.property)
  have hwork (x y : Vertex 1)
      (hg : μ.val (point (y - x)) + μ.val (point (z.val - (y - x))) ≤
        μ.val (point z.val) + (12 * B) * h) :
      P (corFreeEvent x y (μ.val (point (y - x)) - (S - M₀ * h) + h)) ≤
        ENNReal.ofReal (Real.exp (-((98 / 100 : ℝ) * b * h))) := by
    rw [corCross_freeEvent_translate hP]
    have hbudget : μ.val (point (y - x)) - (S - M₀ * h) + h +
        (μ.val (point (z.val - (y - x))) + h) ≤ μ.val (point z.val) - a' * ℓ := by
      dsimp only [a']
      rw [div_mul_cancel₀ _ hℓ.ne']
      linarith only [hg]
    have hp := corCross_measure_free_le hP μ hzero k z (y - x) a' _ _ hh
      (show 0 < b * h / 100 by positivity) hbudget hr
    convert hp using 3
    ring
  rcases corCross_chord_cost μ hB hμ hk hu hv with hg | hg
  · exact hwork u v hg
  · rw [corCross_freeEvent_reverse u v]
    have he : μ.val (point (v - u)) = μ.val (point (u - v)) := by
      have E : point (v - u) = -point (u - v) := by
        rw [point_sub, point_sub, neg_sub]
      rw [E, map_neg_eq_map]
    rw [he]
    exact hwork v u hg

theorem cor_one_vs_two_of_rate_witness (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ M₀ : ℝ, 1 ≤ M₀ →
    ∃ aMax C M : ℝ, 0 < aMax ∧ 2 ≤ C ∧ M₀ ≤ M ∧
      ∀ k : ℤ, |k| ≤ 1 → ∀ (b L h : ℝ), 0 < b → b ≤ 1 → 2 ≤ L →
      C * (L / b) ^ D ≤ h →
      ∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ⌈L * h⌉₊ →
      ∀ a ∈ Ioo 0 aMax,
        corRate P μ k z a = ((b * h / ⌈L * h⌉₊ : ℝ) : EReal) →
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
          corRate P μ k z t ≤ corRate P μ k z s +
            ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
        let S : ℝ := a * ⌈L * h⌉₊
        2 * M₀ * h ≤ S ∧ S ≤ μ.val (point z.val) / 2 ∧
        ENNReal.ofReal (Real.exp (-((11 / 10 : ℝ) * b * h))) ≤
          P (corCheapPath (corInternalEdges (corTube k z.val h)) 0 z.val
            (μ.val (point z.val) - S + h)) ∧
        P (corCheapPair μ univ (corTube k z.val h) (S - M₀ * h)) ≤
          ENNReal.ofReal (Real.exp (-((17 / 10 : ℝ) * b * h))) := by
  obtain ⟨At, rMax, Ct, Dt, hAt, hrMax, _, _, htube⟩ :=
    corCheapPath_tube_lower F hexp hzero hgap P hP μ hμ
  obtain ⟨Aw, hAw, hwindow⟩ := corCross_exists_small_window F hexp hzero hgap P hP μ hμ hrMax
  obtain ⟨Ar, _, hAr, _, hprops⟩ := corRate_properties F hexp hzero hgap P hP μ hμ
  obtain ⟨lo, B, hlo, hB, hnorm⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  let D := max 2 Dt
  let C := max 40000 (Ct * 100 ^ Dt)
  let A := min Ar (min At (min Aw (lo / 4)))
  have hA : 0 < A := lt_min hAr (lt_min hAt (lt_min hAw (by positivity)))
  have hD : 2 ≤ D := le_max_left _ _
  have hC : 2 ≤ C := (by norm_num : (2 : ℝ) ≤ 40000).trans (le_max_left _ _)
  refine ⟨D, by linarith only [hD], fun M₀ hM₀ => ?_⟩
  -- The budget includes endpoint geometry, strict BK thresholds, and the ordinary connection.
  let K := M₀ + 12 * B + 2
  let M := K
  have hK : 0 < K := by dsimp [K]; linarith only [hM₀, hB]
  have hMK : M₀ ≤ M := by dsimp [M, K]; linarith only [hB]
  refine ⟨A, C, M, hA, hC, hMK, ?_⟩
  intro k hk b L h hb hb₁ hL hh z hz a ha haRate hsec S
  let ℓ : ℝ := corRadius k z.val
  have hℓ : 0 < ℓ := Nat.cast_pos.mpr (corRadius_pos k z.property)
  have hz' : ℓ = (⌈L * h⌉₊ : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) hz
  have hS : S = a * ℓ := by dsimp only [S]; rw [hz']
  have hr : corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) := by rwa [hz']
  obtain ⟨hh₁, hhℓ, hδℓ, hwidth, hentropy⟩ :=
    corCross_scale_estimates hD (le_max_right _ _) le_rfl hb hb₁ hL hh
  have hh₀ : 0 < h := zero_lt_one.trans_le hh₁
  rw [← hz'] at hhℓ hδℓ hentropy
  have haAr : a < Ar := ha.2.trans_le (min_le_left _ _)
  have hfin (s : ℝ) (hs : s ≤ a) := (hprops k hk z).1 s (hs.trans_lt haAr)
  have hzrate := (hprops k hk z).2.2.2.2.1
  have hzero (v : {z : Vertex 1 // z ≠ 0}) (t : ℝ) (ht : t < 0) :
      Tendsto (corRateTerm P μ 0 v t) atTop (𝓝 0) := by
    have H := hprops 0 (by norm_num) v
    simpa only [H.2.2.2.2.1 t ht.le] using (H.1 t (ht.trans hAr)).2.2
  have hlarge : 100 * M * h ≤ S := by
    have H := hsec 0 a le_rfl ha.1.le le_rfl
    rw [hzrate 0 le_rfl, zero_add, sub_zero, hr, EReal.coe_le_coe_iff] at H
    have H' := (div_le_iff₀ hℓ).mp H
    rw [mul_assoc, ← hS, div_mul_eq_mul_div] at H'
    have hm : 0 < 100 * M := by positivity
    have H'' := (le_div_iff₀ hm).mp H'
    exact (le_of_mul_le_mul_left (by nlinarith only [H'']) hb)
  have hs₀ : 2 * M₀ * h ≤ S := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hh₀.le) hlarge
    linarith only [hMK, hM₀]
  have hs₁ : S ≤ μ.val (point z.val) / 2 := by
    have hrad := corCross_radius_le_norm hk (point z.val)
    rw [corPointRadius_point] at hrad
    have hnorm' := (hnorm (point z.val)).1
    have ha' : a ≤ lo / 4 := ha.2.le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hS]
    exact (mul_le_mul_of_nonneg_right ha' hℓ.le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hrad hlo.le, hnorm'])
  refine ⟨hs₀, hs₁, ?_, ?_⟩
  · let δ := b / (100 * L)
    have hδ : δ ∈ Ioo (0 : ℝ) (1 / 10) := by
      have hden : 0 < 100 * L := by positivity
      exact ⟨div_pos hb hden, (div_lt_iff₀ hden).mpr (by linarith only [hb₁, hL])⟩
    have haAt : a ∈ Ioo 0 At :=
      ⟨ha.1, ha.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have haAw : a ∈ Ioo 0 Aw := ⟨ha.1, ha.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have hlow := htube k hk z a haAt δ hδ h hwidth hhℓ (hwindow k hk z a haAw)
    change ENNReal.ofReal (Real.exp (-ℓ * ((corRate P μ k z a).toReal + δ))) ≤
      P (corCheapPath (corInternalEdges (corTube k z.val h)) 0 z.val
        (μ.val (point z.val) - a * ℓ + δ * ℓ)) at hlow
    have hprice : -ℓ * ((corRate P μ k z a).toReal + δ) = -(b * h) - δ * ℓ := by
      rw [hr, EReal.toReal_coe]
      field_simp
      ring
    rw [hprice, ← hS] at hlow
    have hδℓ' : δ * ℓ ≤ b * h / 50 := hδℓ
    have hd : δ * ℓ ≤ h := hδℓ'.trans ((div_le_iff₀ (by norm_num : (0 : ℝ) < 50)).mpr
      ((mul_le_mul_of_nonneg_right hb₁ hh₀.le).trans (by linarith only [hh₀])))
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (hlow.trans (measure_mono ?_))
    · linarith only [hδℓ', mul_pos hb hh₀]
    · rintro ω ⟨γ, hγ, hγA, hγcost⟩
      exact ⟨γ, hγ, hγA, hγcost.trans (add_le_add le_rfl hd)⟩
  · let s := (S - K * h) / ℓ
    have hs : 0 ≤ s := by
      apply div_nonneg _ hℓ.le
      dsimp only [M] at hlarge
      nlinarith only [hlarge, mul_pos hK hh₀]
    have hs' : s * ℓ = S - K * h := div_mul_cancel₀ _ hℓ.ne'
    have hsa : s ≤ a := (div_le_iff₀ hℓ).mpr (by rw [← hS]; linarith only [mul_pos hK hh₀])
    have hdif : a - s = K * h / ℓ := (eq_div_iff hℓ.ne').mpr (by
      rw [sub_mul, ← hS, hs']; ring)
    have hsec' := corCross_real_secant (hfin s hsa).1 (hfin a le_rfl).1
      (hfin s hsa).2.1 (hfin a le_rfl).2.1 (hsec s a hs hsa le_rfl)
    rw [hr, EReal.toReal_coe, hdif] at hsec'
    have hmul : b / (100 * M) * (K * h / ℓ) = b * h / ℓ / 100 := by
      dsimp only [M]
      field_simp
    rw [hmul] at hsec'
    have hrate : (((99 / 100 : ℝ) * b * h / ℓ : ℝ) : EReal) ≤ corRate P μ k z s := by
      rw [← EReal.coe_toReal (hfin s hsa).2.1.ne
        ((EReal.bot_lt_coe 0).trans_le (hfin s hsa).1).ne', EReal.coe_le_coe_iff]
      linarith only [hsec', show (99 / 100 : ℝ) * b * h / ℓ =
        b * h / ℓ - (b * h / ℓ) / 100 by ring]
    let T := corTube k z.val h
    let p := ENNReal.ofReal (Real.exp (-((98 / 100 : ℝ) * b * h)))
    have hsub : T ⊆ corBox k 0 (2 * corRadius k z.val) := corCross_tube_subset_box hhℓ
    have hT : T.Finite := (corBox_finite _ _ _).subset hsub
    have hp (u v : T) : P (corFreeEvent u.val v.val
        (μ.val (point (v.val - u.val)) - (S - M₀ * h) + h)) ≤ p :=
      corCross_endpoint_bound hP μ hB.le (fun x => (hnorm x).2) hzero hk z hh₀ hb
        hrate u.property v.property
    have hcard : T.ncard ≤ (4 * corRadius k z.val + 1) ^ 2 := by
      apply (Set.ncard_le_ncard hsub (corBox_finite _ _ _)).trans
      convert corBox_ncard_le k 0 (2 * corRadius k z.val) using 2
      ring
    have hcount : (T.ncard : ℝ≥0∞) ^ 4 ≤ ENNReal.ofReal ((4 * ℓ + 1) ^ 8) := by
      calc
        _ ≤ ((((4 * corRadius k z.val + 1) ^ 2 : ℕ) : ℝ≥0∞)) ^ 4 :=
          pow_le_pow_left (by exact_mod_cast hcard) _
        _ = _ := by
          rw [← Nat.cast_pow, ← ENNReal.ofReal_natCast]
          push_cast
          congr 1
          ring
    exact (corCross_measure_pair_le hP μ hT _ hh₀ hp).trans
      ((mul_le_mul' hcount le_rfl).trans (corCross_exp_absorb hℓ.le hentropy))

theorem cor_exists_one_vs_two (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioo 0 b₀,
        let L := Real.exp (b ^ (-D))
        ∀ h : ℝ, L ^ E ≤ h → ∀ k : ℤ, |k| ≤ 1 →
        ∀ z : Vertex 1, corRadius k z = ⌈L * h⌉₊ →
          ∃ S : ℝ, 2 * M * h ≤ S ∧ S ≤ μ.val (point z) / 2 ∧
            ENNReal.ofReal (Real.exp (-((11 / 10 : ℝ) * b * h))) ≤
              P (corCheapPath (corInternalEdges (corTube k z h)) 0 z
                (μ.val (point z) - S + h)) ∧
            P (corCheapPair μ univ (corTube k z h) (S - M * h)) ≤
              ENNReal.ofReal (Real.exp (-((17 / 10 : ℝ) * b * h))) := by
  obtain ⟨A, d₀, hA, hd₀, hsec⟩ := corRate_small_secants F hexp hatom P hP μ hμ
  obtain ⟨Ar, c, hAr, hc, hproperties⟩ := corRate_properties F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) (exists_gap_of_atom_lt_half F hatom) P hP μ
    hμ
  obtain ⟨Dc, hDc, hcompare⟩ := cor_one_vs_two_of_rate_witness F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) (exists_gap_of_atom_lt_half F hatom) P hP μ
    hμ
  refine ⟨A + 1, 2 * Dc + 1, by linarith, by linarith, ?_⟩
  intro M₀ hM₀
  obtain ⟨aMax, C, M, haMax, hC, hM, hcross⟩ := hcompare M₀ hM₀
  -- The cutoff and the smallness threshold may depend on the requested saving loss.
  let cap := min (aMax / 2) (Ar / 2)
  have hcap : 0 < cap := lt_min (by positivity) (by positivity)
  have hK : 1 ≤ 100 * M := by linarith only [hM, hM₀]
  obtain ⟨b₀, hb₀, hparameters⟩ := corCross_original_parameters hA hDc hC hK hd₀ hc hcap
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb L h hh k hk z hz
  let d := b / (100 * M)
  let w := min cap (Real.exp (-(d ^ (-A))))
  obtain ⟨hb₁, hL, hd, hw, hscale, htarget⟩ := hparameters b hb
  have hh₀ : 0 < h := (Real.rpow_pos_of_pos (show 0 < L by linarith) _).trans_le hh
  have hLh : 0 < L * h := mul_pos (by linarith) hh₀
  let ℓ : ℝ := ⌈L * h⌉₊
  have hLℓ : L * h ≤ ℓ := Nat.le_ceil _
  have hℓ : 0 < ℓ := hLh.trans_le hLℓ
  have hz₀ : z ≠ 0 := by
    intro he
    subst z
    have H : ℓ = 0 := by
      change ((⌈L * h⌉₊ : ℕ) : ℝ) = 0
      rw [← hz]
      simp [corRadius, corColumn]
    linarith only [H, hℓ]
  let z' : {z : Vertex 1 // z ≠ 0} := ⟨z, hz₀⟩
  obtain ⟨hf, _, _, hcont, hzero, hquad⟩ := hproperties k hk z'
  let r := b * h / ℓ
  let I (a : ℝ) := (corRate P μ k z' a).toReal
  have hr₀ : 0 < r := div_pos (mul_pos hb.1 hh₀) hℓ
  have hrL : r ≤ b / L := by
    apply (div_le_div_iff₀ hℓ (by linarith : 0 < L)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hLℓ hb.1.le]
  have hwAr : w ≤ Ar / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hw' : w < Ar := hwAr.trans_lt (by linarith)
  have hIw : r < I w := (hrL.trans_lt htarget).trans_le (hquad w ⟨hw.le, hwAr⟩)
  have hI0 : I 0 = 0 := by
    change (corRate P μ k z' 0).toReal = 0
    rw [hzero 0 le_rfl, EReal.toReal_zero]
  have hcont' : ContinuousOn I (Icc 0 w) :=
    hcont.mono fun _ hx => hx.2.trans_lt hw'
  have hrmem : r ∈ Icc (I 0) (I w) := ⟨by rw [hI0]; exact hr₀.le, hIw.le⟩
  obtain ⟨a, ha, hea⟩ := intermediate_value_Icc hw.le hcont' hrmem
  have ha₀ : 0 < a := ha.1.lt_of_ne' (by
    intro he
    rw [he, hI0] at hea
    exact hr₀.ne' hea.symm)
  have haMax' : a < aMax := ha.2.trans_lt
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith))
  have haAr : a < Ar := ha.2.trans_lt hw'
  have hr' : corRate P μ k z' a = (r : EReal) := by
    have H := hf a haAr
    rw [← EReal.coe_toReal H.2.1.ne ((EReal.bot_lt_coe 0).trans_le H.1).ne']
    exact congrArg (fun t : ℝ => (t : EReal)) hea
  have hsec' (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hta : t ≤ a) :
      corRate P μ k z' t ≤ corRate P μ k z' s + ((b / (100 * M) * (t - s) : ℝ) : EReal) :=
    (hsec d hd k hk z' s t hs hst
      (hta.trans (ha.2.trans (min_le_right _ _)))).2.2.2
  exact ⟨a * ℓ, hcross k hk b L h hb.1 hb₁ hL (hscale.trans hh) z' hz a
    ⟨ha₀, haMax'⟩ hr' hsec'⟩

end FPPLattice
