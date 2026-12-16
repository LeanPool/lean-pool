/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Initial
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The measurable event excluding an initial-cut contribution (pl:4297). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem mass_initial_tail_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G H : Set Ω} {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (htG : P Gᶜ ≤ ENNReal.ofReal (a * r)) (htH : P Hᶜ ≤ ENNReal.ofReal (b * r)) :
    MeasurableSet (G ∩ H) ∧ P (G ∩ H)ᶜ ≤ ENNReal.ofReal ((a + b) * r) := by
  rw [add_mul]
  exact repair_measurableWitness_inter (mul_nonneg ha hr) (mul_nonneg hb hr) hG hH htG htH

private theorem mass_initial_budget {l A : ℝ} (hl : 2 ≤ l) (hA : 0 < A) :
    2 * l ^ A + 1 ≤ l ^ (A + 2) := by
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hp := Real.one_le_rpow hl₁ hA.le
  rw [Real.rpow_add (zero_lt_one.trans_le hl₁), Real.rpow_two]
  have hs : 3 ≤ l ^ 2 := by nlinarith only [hl, sq_nonneg (l - 2)]
  have hm := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (zero_le_one.trans hl₁) A)
  linarith only [hm, hp]

private theorem mass_initial_radius_eventually {a c C : ℝ} (ha : a < 1 / 200)
    (hc : 0 < c) (hC : 0 < C) (Br : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ Q QL W WL : ℝ, 0 ≤ QL →
      W = Q ^ 2 → WL = QL ^ 2 →
      QL ≤ C * n ^ (-(1 / 200 : ℝ)) * Q →
      c * n ^ (1 / 2 : ℝ) ≤ W →
      2 * (Real.log n ^ Br * WL) + 1 < (n ^ (-a) * W) / 2 - 1 := by
  have hpow' : 0 < 1 / 2 - a := by linarith only [ha]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    repair_eventually_log_rpow_le Br (by norm_num : (0 : ℝ) < 1 / 200)
      (show 0 < 1 / (16 * C ^ 2) by positivity),
    (tendsto_rpow_atTop hpow').eventually_ge_atTop (16 / c)] with n hn hlog hlarge
  intro Q QL W WL hQL hW hWL hratio hlower
  have hn' := zero_lt_one.trans_le hn
  have hna := Real.rpow_nonneg hn'.le (-a)
  have hcW := mul_le_mul_of_nonneg_right hlower hna
  rw [mul_assoc, ← Real.rpow_add hn'] at hcW
  have hS : 16 ≤ n ^ (-a) * W := by
    have hh := (div_le_iff₀ hc).1 hlarge
    rw [mul_comm] at hh
    exact hh.trans (by simpa only [add_comm (1 / 2 : ℝ), sub_eq_add_neg, mul_comm W] using hcW)
  have hl : 0 ≤ Real.log n ^ Br := Real.rpow_nonneg (Real.log_nonneg hn) _
  have hw : 0 ≤ W := by rw [hW]; positivity
  have hsq := pow_le_pow_left₀ hQL hratio 2
  rw [← hWL, mul_pow, mul_pow, ← hW, ← Real.rpow_mul_natCast hn'.le] at hsq
  norm_num at hsq
  have hdecay : n ^ (-(1 / 200 : ℝ)) ≤ n ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith only [ha])
  have hcomp : Real.log n ^ Br * WL ≤ n ^ (-a) * W / 16 := by
    calc
      _ ≤ Real.log n ^ Br * (C ^ 2 * n ^ (-(1 / 100 : ℝ)) * W) :=
        mul_le_mul_of_nonneg_left hsq hl
      _ ≤ (1 / (16 * C ^ 2) * n ^ (1 / 200 : ℝ)) *
          (C ^ 2 * n ^ (-(1 / 100 : ℝ)) * W) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = n ^ (-(1 / 200 : ℝ)) * W / 16 := by
        rw [show -(1 / 200 : ℝ) = 1 / 200 + -(1 / 100 : ℝ) by norm_num,
          Real.rpow_add hn']
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdecay hw) (by norm_num)
  linarith only [hS, hcomp]

/-- At the initial cut the midpoint of the start groups separates all short options,
so the two displaced values coincide on a measurable overwhelming-probability event. -/
theorem mass_initial_dStar_zero_of_inputs
    (h_lagValues_near_lagMin : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ b : ℝ, ∃ vp vm v : ℝ,
          vPlus μ t (k ^ 19) (respShift μ k t) pr ω i b = (vp : EReal) ∧
          vMinus μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b = (vm : EReal) ∧
          lagMin μ t (k ^ 19) pr (primaryField ω) b = (v : EReal) ∧
          |vp - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t ∧ |vm - v| ≤ Real.log
          ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t)
    (h_optionWalk_repair : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₁ : ℝ) (_hB₁ : 0 < B₁),
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v M : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W = (v :
          EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ B₁ * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t) κ.dispCut))|
            ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁)
              (cutSite (k ^ 19) (i + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal))
    (h_continuation_shift_near : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ w : ℤ, |(w : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 → ∃ a c : ℝ,
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) w = (a : EReal) ∧
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) (w + ((respShift μ k t) : ℤ)) = (c :
          EReal) ∧
          |a - c| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t)
    (h_ae_levelMin_eq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)))
    (h_resp_units_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      1 ≤ respShift μ k t ∧
      (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20) t ∧
      c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
      scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^ 20) t
      ∧
      |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.1 (pt2 0 1) - c)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ b : ℝ, dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω 0 b = 0 := by
  obtain ⟨Bv, hBv, hvals⟩ := h_lagValues_near_lagMin F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Bs, _, hshift⟩ := h_continuation_shift_near F hU P hP μ hμ h₀ hh₀ hh₀'
  let A := max Bv Bs
  have hA₀ : 0 < A := hBv.trans_le (le_max_left _ _)
  have hA₂ : 0 < A + 2 := by positivity
  obtain ⟨Br, _, hshort⟩ := h_optionWalk_repair F hU P hP μ hμ h₀ hh₀ hh₀' (A + 2) hA₂
  obtain ⟨c, C, hc, hC, ku, hu⟩ := h_resp_units_of_useful F hU P hP μ hμ
  obtain ⟨ka, hae⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨kl, hkl⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ))
  have ha : h₀ / 20000 < (1 / 200 : ℝ) := by linarith only [hh₀']
  obtain ⟨kr, hkr⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (mass_initial_radius_eventually ha hc hC Br)
  intro D hD
  obtain ⟨Cv, hCv, kv, hvals⟩ := hvals D hD
  obtain ⟨Cs, hCs, ks, hshift⟩ := hshift D hD
  obtain ⟨Cr, hCr, kR, hshort⟩ := hshort D hD
  refine ⟨Cv + (Cs + Cr), by positivity,
    max 2 (max ku (max ka (max kl (max kr (max kv (max ks kR)))))), ?_⟩
  intro k hk t ht x hx pr hq hm₀ hm₁ hgrp hheight hspacing hprice hzero
  simp only [max_le_iff] at hk
  rcases hk with ⟨hk₂, hku, hka, hkl', hkr', hkv, hks, hkR⟩
  have hm : 0 < pr.m := (Nat.ceil_pos.mpr (by positivity)).trans_le hm₀
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let d := respShift μ k t
  let Q := scaleR μ ((k : ℝ) ^ 20) t
  let QL := scaleR μ ((k : ℝ) ^ 19) t
  let ℓ := Real.log ((k : ℝ) ^ 20)
  let R := ℓ ^ Br * scaleW μ ((k : ℝ) ^ 19) t
  let E := ℓ ^ Bs * QL
  let r := ((k : ℝ) ^ 20) ^ (-D)
  have hℓ : 2 ≤ ℓ := hkl k hkl'
  have hℓ₁ : 1 ≤ ℓ := (by norm_num : (1 : ℝ) ≤ 2).trans hℓ
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ₁
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hQL : 0 < QL := (FPPLattice.Provider.scaleR_spec μ (pow_pos hkpos 19) t).1
  have hR : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hℓ₀ _) (sq_nonneg _)
  have hE : 0 ≤ E := mul_nonneg (Real.rpow_nonneg hℓ₀ _) hQL.le
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn : 1 ≤ n := one_le_pow₀ (by omega)
  obtain ⟨_, _, hW, hratio, _⟩ := hu k hku t ht
  have hs := hkr k hkr' Q QL _ _ hQL.le rfl rfl hratio hW
  obtain ⟨hleft, hright⟩ := mass_initial_spacing pr R _ hgrp hspacing hs
  obtain ⟨Gv, hGv, htGv, hgGv⟩ :=
    hvals k hkv t ht x hx pr hq hm₀ hm₁ hgrp hheight hspacing hprice hzero
  obtain ⟨Gs, hGs, htGs, hgGs⟩ :=
    hshift k hks t ht x hx pr hq hm₀ hm₁ hgrp hheight hspacing hprice hzero
  obtain ⟨Gr, hGr, htGr, hgGr⟩ :=
    hshort k hkR t ht x hx pr hq hm₀ hm₁ hgrp hheight hspacing hprice hzero
  have haes := (measurePreserving_primaryField F hP).quasiMeasurePreserving.ae
    (hae k hka t ht x hx pr hq hm hgrp)
  obtain ⟨Ga, hGa, htGa, hgGa⟩ := repair_measurableWitness_of_ae haes
  obtain ⟨hsr, htsr⟩ := mass_initial_tail_inter hr hCs.le hCr.le hGs hGr htGs htGr
  obtain ⟨hvsr, htvsr⟩ :=
    mass_initial_tail_inter hr hCv.le (add_nonneg hCs.le hCr.le) hGv hsr htGv htsr
  have htail : sampleLaw F ((Gv ∩ (Gs ∩ Gr)) ∩ Ga)ᶜ ≤
      ENNReal.ofReal ((Cv + (Cs + Cr)) * r) := by
    rw [compl_inter]
    exact (measure_union_le _ _).trans (by rw [htGa, add_zero]; exact htvsr)
  refine ⟨_, hvsr.inter hGa, htail, ?_⟩
  rintro ω ⟨⟨hωv, hωs, hωr⟩, hωa⟩ b
  obtain ⟨_, hH, _, hM⟩ := hgGa ω hωa
  obtain ⟨vp, vm, V, hvp, hvm, hV, hvpb, hvmb⟩ := hgGv ω hωv 0 hm b
  let u := V + ℓ ^ Bv * QL + QL
  have hpu : vp < u := by dsimp [u]; linarith only [(abs_le.mp hvpb).2, hQL]
  have hmu : vm < u := by dsimp [u]; linarith only [(abs_le.mp hvmb).2, hQL]
  have hbudget : u + E ≤ V + ℓ ^ (A + 2) * QL := by
    have hv := Real.rpow_le_rpow_of_exponent_le hℓ₁ (le_max_left Bv Bs)
    have hs := Real.rpow_le_rpow_of_exponent_le hℓ₁ (le_max_right Bv Bs)
    have hb := mass_initial_budget hℓ hA₀
    have h := mul_le_mul_of_nonneg_right
      (show ℓ ^ Bv + ℓ ^ Bs + 1 ≤ ℓ ^ (A + 2) by linarith only [hv, hs, hb]) hQL.le
    rw [add_mul, add_mul, one_mul] at h
    dsimp only [u, E]
    linarith only [h]
  apply mass_dStar_initial_eq_zero hm hn hR hE hleft hright hvp hvm hpu hmu
    (hH 1 hm)
  · intro w hw
    have hw' : |(w : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 := by
      push_cast [n] at hw
      linarith only [hw, sq_nonneg (((k : ℝ) ^ 20))]
    obtain ⟨a, c, ha, hc, hac⟩ := hgGs ω hωs 0 hm w hw'
    change continuation μ t L pr (primaryField ω) 1 (w + d) ≤ _
    rw [ha, hc, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [(abs_le.mp hac).1]
  · intro J κ hκ W v hv hval
    let M := groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 (primaryField ω) -
      pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t)
    have hMJ : levelMin μ t L pr J (primaryField ω) = (M : EReal) := hM J
    have hVM : V ≤ M + strictCharge b J := by
      have hh : lagMin μ t L pr (primaryField ω) b ≤
          levelMin μ t L pr J (primaryField ω) + (strictCharge b J : EReal) := by
        cases J with
        | A => simpa only [strictCharge, EReal.coe_zero, add_zero, lagMin] using
            (min_le_left (levelMin μ t L pr .A (primaryField ω))
              (levelMin μ t L pr .B (primaryField ω) + (b : EReal)))
        | B => exact min_le_right ..
      rw [hV, hMJ, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
      exact hh
    have hvM : v ≤ M + ℓ ^ (A + 2) * QL := by linarith only [hVM, hbudget, hval]
    obtain ⟨hpre, hmid, _, hmoving, _⟩ := hgGr ω hωr 0 hm J κ hκ W v M hv hMJ hvM
    refine ⟨?_, ?_, hmoving⟩
    · simpa only [n, Nat.cast_pow, cutSite, vtx, Pi.single_eq_same] using
        hpre _ W.pre.end_mem_support
    · simpa only [n, Nat.cast_pow, cutSite, vtx, Pi.single_eq_same] using
        hmid _ W.mid.end_mem_support

end FPPCurvature
