/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Pairs
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Mass
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Motion
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Wop
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! No early mark has positive mass, and interior positive marks are encounters (pl:4333–4341). -/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem ends_scaleW_shrink {μ : PtNorm 1} {t g n s ρ : ℝ}
    (hg : 0 < g) (hn : 1 ≤ n) (hs : 0 < s) (hsmall : s ≤ n ^ (1 - ρ))
    (hRs : 0 ≤ scaleR μ s t)
    (hlower : g * (n / s) ^ (1 / 10 : ℝ) * scaleR μ s t ≤ scaleR μ n t) :
    scaleW μ s t ≤ g⁻¹ ^ 2 * n ^ (-ρ / 5) * scaleW μ n t := by
  have hnpos := zero_lt_one.trans_le hn
  have he : n ^ ρ ≤ n / s := by
    apply (le_div_iff₀ hs).2
    exact (mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hnpos.le _)).trans_eq (by
      rw [← Real.rpow_add hnpos, show ρ + (1 - ρ) = 1 by ring, Real.rpow_one])
  have he' : n ^ (ρ / 10) ≤ (n / s) ^ (1 / 10 : ℝ) := by
    rw [show ρ / 10 = ρ * (1 / 10) by ring, Real.rpow_mul hnpos.le]
    exact Real.rpow_le_rpow (by positivity) he (by norm_num)
  have hlo : g * n ^ (ρ / 10) * scaleR μ s t ≤ scaleR μ n t :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' hg.le) hRs).trans hlower
  have hp := Real.rpow_pos_of_pos hnpos (ρ / 10)
  have hr : scaleR μ s t ≤ (g * n ^ (ρ / 10))⁻¹ * scaleR μ n t :=
    (le_div_iff₀ (mul_pos hg hp)).2 (by simpa only [mul_comm] using hlo)
      |>.trans_eq (by rw [div_eq_mul_inv, mul_comm])
  have hp2 : (n ^ (ρ / 10))⁻¹ ^ (2 : ℕ) = n ^ (-ρ / 5) := by
    rw [← Real.rpow_neg hnpos.le, ← Real.rpow_natCast (n ^ (-(ρ / 10))) 2,
      ← Real.rpow_mul hnpos.le, Nat.cast_ofNat]
    congr 1
    ring
  have hh := pow_le_pow_left₀ hRs hr 2
  rw [mul_pow, mul_inv, mul_pow, hp2] at hh
  exact hh

private theorem ends_cut_zero_offset (t : ℝ) (L : ℕ) (y : ℤ) :
    lineOffset t 0 (cutSite L 0 y) = (y : ℝ) := by
  simp only [lineOffset, cutSite, vtx, zero_mul, Int.cast_zero, mul_zero, sub_zero]

/-- The statement assumed as `h_ae_levelMin_eq` in `siteLambda_early_eq_zero_of_inputs`. -/
private abbrev AeLevelMinEqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal))

/-- The statement assumed as `h_ae_existsUnique_isLexOptimal` in
`siteLambda_early_eq_zero_of_inputs`. -/
private abbrev AeExistsUniqueIsLexOptimalInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in
`siteLambda_early_eq_zero_of_inputs`. -/
private abbrev RespTiltSlopeScalesOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t)

/-- The statement assumed as `h_scaleR_growth` in `siteLambda_early_eq_zero_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_whole_holdsWOP` in `siteLambda_early_eq_zero_of_inputs`. -/
private abbrev WholeHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)}

/-- The statement assumed as `h_strict_labels` in `siteLambda_early_eq_zero_of_inputs`. -/
private abbrev StrictLabelsInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
        ∀ i : ℕ, i < pr.m → ∀ b : ℝ,
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) i y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) i y + (b : EReal)) →
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) (i + 1) y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) (i + 1) y + (b : EReal)) →
          dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b ≠ 0 →
          1 ≤ i ∧ ∃ z : ℤ, cutoff μ t (k ^ 19) pr (primaryField ω) i b = ((z : ℝ) : EReal) ∧
            |(z : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 ∧
            |b - levelGap μ t (k ^ 19) pr (primaryField ω)| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR
              μ ((k : ℝ) ^ 19) t ∧
            arrival μ t (k ^ 19) pr .A (primaryField ω) i z + continuation μ t (k ^ 19) pr
              (primaryField ω) i z ≤
              levelMin μ t (k ^ 19) pr .A (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' *
                scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) +
                continuation μ t (k ^ 19) pr (primaryField ω) i (z + 1) ≤
              levelMin μ t (k ^ 19) pr .B (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' *
                scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            ∀ (a a' : ℤ) (πA : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) i z))
              (πB : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) i (z + 1))),
              IsLayeredWalk (k ^ 19) 0 i πA → IsLayeredWalk (k ^ 19) 0 i πB →
              arrival μ t (k ^ 19) pr .A (primaryField ω) 0 a +
                  ((kernelCost μ t (primaryField ω) πA : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .A (primaryField ω) i z →
              arrival μ t (k ^ 19) pr .B (primaryField ω) 0 a' +
                  ((kernelCost μ t (primaryField ω) πB : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) →
              ∀ e ∈ πA.edges, e ∉ πB.edges

/-- The proof of `siteLambda_early_eq_zero_of_inputs`, stated with names for its long hypotheses.
-/
private theorem siteLambda_early_eq_zero_of_inputs_core (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_ae_existsUnique_isLexOptimal : AeExistsUniqueIsLexOptimalInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (h_whole_holdsWOP : WholeHoldsWOPInput)
    (h_strict_labels : StrictLabelsInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (hB₀ : 0 < B₀) :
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
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          ((o.1 * k ^ 19 : ℕ) : ℝ) < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) →
          siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o = 0 := by
  obtain ⟨B, hB, hpair⟩ := ends_pair_exists_of_holdsWOP_inputs h_ae_levelMin_eq
    h_ae_existsUnique_isLexOptimal h_respTilt_slope_scales_of_useful h_scaleR_growth
      h_whole_holdsWOP
    h_strict_labels F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB₀
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  let a := h₀ / 20000
  let ρ := h₀ / 16
  have hρa : 0 < ρ / 5 - a := by dsimp [ρ, a]; linarith
  obtain ⟨k₁, hsmall⟩ := ends_eventually_pow_nat (p := 20) (by decide)
    (ends_eventually_log_rpow_le B hρa (show 0 < g^2 / 8 by positivity))
  intro D hD
  obtain ⟨C, hC, k₀, hgood⟩ := hpair D hD
  refine ⟨C, hC, max 2 (max k₀ k₁), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero
  simp only [max_le_iff] at hk
  obtain ⟨G, hG, htG, hGsub⟩ := hgood k hk.2.1 t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero
  refine ⟨G, hG, htG, ?_⟩
  intro ω hω o ho _hbox htime
  let n := (k : ℝ)^20
  let L : ℕ := k^19
  let d := respShift μ k t
  let b := lagWindow μ t B₀ (k^20) L
  let V := Real.log n ^ B
  let Wn := scaleW μ n t
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkone : (1 : ℝ) ≤ k := by linarith
  have hn : 1 < n := one_lt_pow₀ (by linarith) (by decide)
  have hn₀ := zero_lt_one.trans hn
  have hL : 1 ≤ L := one_le_pow₀ (show 1 ≤ k by omega)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLn : (L : ℝ) = n ^ (19 / 20 : ℝ) := by
    dsimp only [L, n]
    rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul (by positivity)]
    norm_num
  have hLearly : (L : ℝ) ≤ n ^ (1 - ρ) := by
    rw [hLn]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by dsimp [ρ]; linarith)
  have hearly : n ^ (1 - ρ) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn.le (show 1 - ρ ≤ 1 by dsimp [ρ]; linarith)).trans_eq
      (Real.rpow_one n)
  have hV : 0 ≤ V := Real.rpow_nonneg (Real.log_nonneg hn.le) _
  have hncast : ((k ^ 20 : ℕ) : ℝ) = n := by simp only [Nat.cast_pow, n]
  have hR (s : ℝ) (hs : 1 ≤ s) : 0 < scaleR μ s t :=
    (mul_pos hg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _)).trans_le
      (hgrowth t ht s s hs le_rfl).2.2
  have hb : 0 ≤ b := by
    dsimp only [b, lagWindow]
    rw [hncast]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn.le) _) (hR L hL₁).le
  apply le_antisymm _ (ends_siteLambda_nonneg μ t L d (k^20) pr b hb ω o)
  apply le_of_not_gt
  intro hp
  obtain ⟨W, hnear, hmotion⟩ := hGsub ω hω o ho hp
  let h := ((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)
  let T := V * (g⁻¹ ^ 2 * n ^ (-ρ / 5) * Wn)
  have hT : 0 ≤ T := by dsimp [T, Wn, scaleW]; positivity
  have hshrink {s : ℝ} (hs : 1 ≤ s) (he : s ≤ n ^ (1 - ρ)) :
      V * scaleW μ s t ≤ T :=
    mul_le_mul_of_nonneg_left
      (ends_scaleW_shrink hg hn.le (zero_lt_one.trans_le hs) he (hR s hs).le
        (hgrowth t ht s n hs (he.trans hearly)).1) hV
  have hclose (J : Fin 2) : |(W.start J : ℝ) - h| ≤ 2 * T := by
    let B := W.walk ho.le J
    have hc : walkCutHeight L o.1 B.walk = W.height J := ends_pair_walkCutHeight W hL ho.le J
    have ho₀ : walkCutHeight L 0 B.walk = W.start J := ends_walkCutHeight_start B
    have hline : |lineOffset t 0 (cutSite L o.1 (W.height J)) - h| ≤ T := by
      have hnear' : |(W.height J : ℝ) - ((o.2 * d : ℤ) : ℝ)| ≤ V * scaleW μ L t := by
        simpa only [L, Nat.cast_pow] using hnear J
      have hh := hnear'.trans (hshrink hL₁ hLearly)
      simpa only [h, lineOffset, cutSite, vtx, sub_zero, Int.cast_mul, Int.cast_natCast,
        sub_sub_sub_cancel_right] using hh
    by_cases h0 : o.1 = 0
    · have hhh : W.height J = W.start J := by simpa only [h0, Nat.cast_zero, ho₀] using hc.symm
      simpa only [h0, Nat.cast_zero, ends_cut_zero_offset, hhh] using
        hline.trans (show T ≤ 2 * T by linarith only [hT])
    · let s := ((o.1 * L : ℕ) : ℝ)
      have hs : 1 ≤ s := by dsimp only [s]; exact_mod_cast (one_le_mul_of_one_le_of_one_le (by
        omega : 1 ≤ o.1) hL)
      have he : s ≤ n ^ (1 - ρ) := htime.le
      have heq : (((((o.1 : ℤ) - 0) * L : ℤ)) : ℝ) = s := by rw [sub_zero, ← Int.natCast_mul,
        Int.cast_natCast]
      have hp := hmotion J 0 o.1 le_rfl (by omega) (by exact_mod_cast ho.le)
        (heq.trans_le (he.trans hearly))
      rw [heq, hc, ho₀, ← lineOffset_sub, ends_cut_zero_offset] at hp
      have hp' := hp.trans (hshrink hs he)
      exact (abs_sub_le (W.start J : ℝ) (lineOffset t 0 (cutSite L o.1 (W.height J))) h).trans
        (by rw [abs_sub_comm (W.start J : ℝ)]; linarith only [hp', hline])
  have hsep' := hsep (W.start 0) (W.start_mem 0) (W.start 1) (W.start_mem 1)
  have hupper : (W.start 1 : ℝ) - W.start 0 ≤ 4 * T := by
    linarith only [(abs_le.mp (hclose 0)).1, (abs_le.mp (hclose 1)).2]
  have hv : V ≤ g^2 / 8 * n ^ (ρ / 5 - a) := hsmall k hk.2.2
  have hwpos : 0 < Wn := scaleW_pos μ hn₀ t
  have hmul := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ 4 * (g⁻¹ ^ 2 * n ^ (-ρ / 5) * Wn) by dsimp [Wn, scaleW]; positivity)
  have ht : 4 * T ≤ (n ^ (-a) * Wn) / 2 := by
    calc
      _ = Real.log n ^ B * (4 * (g⁻¹ ^ 2 * n ^ (-ρ / 5) * Wn)) := by dsimp only [T, V]; ring
      _ ≤ _ := hmul.trans_eq (calc
        _ = (n ^ (ρ / 5 - a) * n ^ (-ρ / 5)) * Wn / 2 := by field_simp [hg.ne']; ring
        _ = _ := by rw [← Real.rpow_add hn₀, show ρ / 5 - a + -ρ / 5 = -a by ring])
  have hpos : 0 < n ^ (-a) * Wn := mul_pos (Real.rpow_pos_of_pos hn₀ _) hwpos
  exact (not_le_of_gt (show (n ^ (-a) * Wn) / 2 < n ^ (-a) * Wn by linarith only [hpos]))
    (hsep'.trans (hupper.trans ht))

/-- Sufficiently early sites have zero mark mass with overwhelming probability. -/
theorem siteLambda_early_eq_zero_of_inputs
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
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (h_strict_labels : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
        ∀ i : ℕ, i < pr.m → ∀ b : ℝ,
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) i y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) i y + (b : EReal)) →
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) (i + 1) y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) (i + 1) y + (b : EReal)) →
          dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b ≠ 0 →
          1 ≤ i ∧ ∃ z : ℤ, cutoff μ t (k ^ 19) pr (primaryField ω) i b = ((z : ℝ) : EReal) ∧
            |(z : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 ∧
            |b - levelGap μ t (k ^ 19) pr (primaryField ω)| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR
              μ ((k : ℝ) ^ 19) t ∧
            arrival μ t (k ^ 19) pr .A (primaryField ω) i z + continuation μ t (k ^ 19) pr
              (primaryField ω) i z ≤
              levelMin μ t (k ^ 19) pr .A (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' *
                scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) +
                continuation μ t (k ^ 19) pr (primaryField ω) i (z + 1) ≤
              levelMin μ t (k ^ 19) pr .B (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' *
                scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            ∀ (a a' : ℤ) (πA : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) i z))
              (πB : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) i (z + 1))),
              IsLayeredWalk (k ^ 19) 0 i πA → IsLayeredWalk (k ^ 19) 0 i πB →
              arrival μ t (k ^ 19) pr .A (primaryField ω) 0 a +
                  ((kernelCost μ t (primaryField ω) πA : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .A (primaryField ω) i z →
              arrival μ t (k ^ 19) pr .B (primaryField ω) 0 a' +
                  ((kernelCost μ t (primaryField ω) πB : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) →
              ∀ e ∈ πA.edges, e ∉ πB.edges)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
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
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          ((o.1 * k ^ 19 : ℕ) : ℝ) < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) →
          siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o = 0 :=
  siteLambda_early_eq_zero_of_inputs_core h_ae_levelMin_eq h_ae_existsUnique_isLexOptimal
    h_respTilt_slope_scales_of_useful h_scaleR_growth h_whole_holdsWOP h_strict_labels F hU P hP μ
    hμ h₀ hh₀ hh₀' B₀ hB₀

private theorem ends_scaleW_le_of_growth {μ : PtNorm 1} {t g L s : ℝ} (hg : 0 < g)
    (hL : 0 < L) (hLs : L ≤ s) (hR : 0 ≤ scaleR μ L t)
    (h : g * (s / L) ^ (1 / 10 : ℝ) * scaleR μ L t ≤ scaleR μ s t) :
    scaleW μ L t ≤ g⁻¹ ^ 2 * scaleW μ s t := by
  have hr : 1 ≤ (s / L) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow ((one_le_div hL).2 hLs) (by norm_num)
  have hlo : g * scaleR μ L t ≤ scaleR μ s t :=
    (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hg.le)
      hR).trans h
  have hr' : scaleR μ L t ≤ g⁻¹ * scaleR μ s t := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀' hg).2 hlo
  simpa only [scaleW, mul_pow] using pow_le_pow_left₀ hR hr' 2

private theorem ends_shift_pos_of_siteLambda_pos (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (b : ℝ) (ω : RSample) (o : Site) (h : 0 < siteLambda μ t L d n pr b ω o) :
    1 ≤ d := by
  classical
  by_contra! hd
  have he : d = 0 := by omega
  subst d
  simp only [siteLambda, siteXabs, Nat.cast_zero, inv_zero, zero_mul, zero_add, siteY] at h
  split_ifs at h with hy
  · obtain ⟨_, _, _, _, _, _, hz⟩ := hy
    simp only [siteCell, Nat.cast_zero, mul_zero, Finset.Ico_self, Finset.notMem_empty] at hz
  · exact lt_irrefl _ h

private theorem ends_same_cut_offset' (t : ℝ) (L : ℕ) (i y z : ℤ) :
    lineOffset t 0 (cutSite L i y - cutSite L i z) = (y : ℝ) - z := by
  simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
    sub_self, Int.cast_zero, mul_zero, sub_zero]

/-- The statement assumed as `h_kernelPrice_eq_tangentLine` in
`siteLambda_pos_mem_encounterSet_of_inputs`. -/
private abbrev KernelPriceEqTangentLineInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z

/-- The proof of `siteLambda_pos_mem_encounterSet_of_inputs`, stated with names for its long
hypotheses. -/
private theorem siteLambda_pos_mem_encounterSet_of_inputs_core
    (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_ae_existsUnique_isLexOptimal : AeExistsUniqueIsLexOptimalInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (h_whole_holdsWOP : WholeHoldsWOPInput)
    (h_strict_labels : StrictLabelsInput)
    (h_kernelPrice_eq_tangentLine : KernelPriceEqTangentLineInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀)
    (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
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
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω) := by
  classical
  obtain ⟨B, hB, hpair⟩ := ends_pair_exists_of_holdsWOP_inputs h_ae_levelMin_eq
    h_ae_existsUnique_isLexOptimal h_respTilt_slope_scales_of_useful h_scaleR_growth
      h_whole_holdsWOP
    h_strict_labels F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB₀
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  let A := max B B₀ + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hB, le_max_left B B₀]
  refine ⟨A, hA, fun lam υ hlam hlam' hυ hυ' D hD => ?_⟩
  let U := max 2 (1 + g⁻¹ ^ 2)
  have hU₀ : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hgap : 0 < lam - υ := by linarith
  have hevent : ∀ᶠ n : ℝ in atTop,
      U * Real.log n ^ (max B B₀) ≤ Real.log n ^ A ∧
        2 ≤ n ^ (lam - υ) ∧ 1 ≤ Real.log n := by
    filter_upwards [ends_eventually_mul_log_rpow_le (A := max B B₀) (B := A) (C := U)
        (by dsimp [A]; linarith), (tendsto_rpow_atTop hgap).eventually_ge_atTop 2,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with _ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨k₁, hbig⟩ := ends_eventually_pow_nat (p := 20) (by decide) hevent
  obtain ⟨C, hC, k₀, hgood⟩ := hpair D hD
  refine ⟨C, hC, max 2 (max k₀ k₁), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero
  simp only [max_le_iff] at hk
  obtain ⟨G, hG, htG, hGsub⟩ := hgood k hk.2.1 t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero
  refine ⟨G, hG, htG, ?_⟩
  intro ω hω o ho hbox htime₀ htime₁ hpos
  let n := (k : ℝ)^20
  let L : ℕ := k^19
  let d := respShift μ k t
  let R := 2 * n ^ (1 - lam + υ)
  let b := lagWindow μ t B₀ (k^20) L
  let V := Real.log n ^ B
  let V' := Real.log n ^ A
  let η := primaryField ω
  let h := o.2 * (d : ℤ)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hn : 1 < n := one_lt_pow₀ (by linarith) (by decide)
  have hn₀ := zero_lt_one.trans hn
  have hL : 1 ≤ L := one_le_pow₀ (show 1 ≤ k by omega)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hncast : ((k ^ 20 : ℕ) : ℝ) = n := by simp only [Nat.cast_pow, n]
  have hRbound : R ≤ n := by
    obtain ⟨_, hpow, _⟩ := hbig k hk.2.2
    have hh := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn₀.le (1 - lam + υ))
    rwa [← Real.rpow_add hn₀, show lam - υ + (1 - lam + υ) = 1 by ring, Real.rpow_one] at hh
  obtain ⟨hpoly, _, hlog⟩ := hbig k hk.2.2
  have hV : 0 ≤ V := Real.rpow_nonneg (Real.log_nonneg hn.le) _
  have hVB : V ≤ Real.log n ^ (max B B₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hVB₀ : Real.log n ^ B₀ ≤ Real.log n ^ (max B B₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  have hVle : V ≤ V' := by
    have hu : 1 ≤ U := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
    have hp : Real.log n ^ (max B B₀) ≤ U * Real.log n ^ (max B B₀) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg (Real.log_nonneg hn.le) (max B B₀)))
    exact hVB.trans (hp.trans hpoly)
  have hslack : 2 * b ≤ V' * scaleR μ L t := by
    have hposL := (mul_pos hg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL₁) (1 / 4))).trans_le
      (hgrowth t ht L L hL₁ le_rfl).2.2
    dsimp only [b, lagWindow]
    rw [hncast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (le_max_left _ _) hVB₀
      (Real.rpow_nonneg (Real.log_nonneg hn.le) _) hU₀).trans hpoly) hposL.le
  obtain ⟨W, hclose, hmotion⟩ := hGsub ω hω o ho hpos
  have hclose' (J : Fin 2) : |(W.height J : ℝ) - (h : ℝ)| ≤ V * scaleW μ L t := by
    simpa only [L, Nat.cast_pow] using hclose J
  have hdpos : 1 ≤ d := ends_shift_pos_of_siteLambda_pos μ t L d (k^20) pr b ω o hpos
  have hd : d = ⌊scaleW μ L t⌋₊ := by simp only [d, respShift, L, Nat.cast_pow]
  have hidx : |o.2| ≤ ((k^20 : ℕ) : ℤ)^3 := by
    have h₁ : |(o.2 : ℝ)| ≤ |(h : ℝ)| := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
      rw [show (h : ℝ) = (o.2 : ℝ) * (d : ℝ) by simp only [h, Int.cast_mul, Int.cast_natCast],
        abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg d)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd' (abs_nonneg (o.2 : ℝ))
    have h₂ : |(h : ℝ)| ≤ n ^ (3 : ℕ) := hbox.trans (by linarith only [pow_nonneg hn₀.le 3])
    exact_mod_cast (show |(o.2 : ℝ)| ≤ (((k^20 : ℕ) : ℝ)^3) by rw [hncast]; exact h₁.trans h₂)
  have hbox' : |h| ≤ ((k^20 : ℕ) : ℤ)^3 := by
    have h₂ : |(h : ℝ)| ≤ n ^ (3 : ℕ) := hbox.trans (by linarith only [pow_nonneg hn₀.le 3])
    exact_mod_cast (show |(h : ℝ)| ≤ (((k^20 : ℕ) : ℝ)^3) by rw [hncast]; exact h₂)
  change ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k^20) L 0 pr.m _ _ _ _ η
  rw [encounterSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, abs_le.mp hidx⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [hncast, sub_zero, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using htime₀
  · have hh : (((pr.m - o.1 : ℕ) * L : ℕ) : ℝ) =
        (((((pr.m : ℤ) - o.1) * L : ℤ)) : ℝ) := by
      exact_mod_cast (show (((pr.m - o.1 : ℕ) * L : ℕ) : ℤ) =
        ((pr.m : ℤ) - o.1) * L by rw [Int.natCast_mul, Int.ofNat_sub ho.le])
    rw [← hh]
    exact htime₁
  · rw [← hd]
    exact hbox'
  · rw [← hd, hncast]
    change IsEncounter μ t L 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
      V' R o.1 h η
    refine ⟨W.start, W.finish, W.height, W.pre, W.post, ?_, W.disjoint⟩
    intro J
    have hker := h_kernelPrice_eq_tangentLine F hU P hP μ hμ t (ht.trans (by norm_num))
    have hcost (W' : FullWalk L pr.m) :
        pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) η W'.walk =
        fullValue μ t L pr (problemCls J) η W' := by
      simp only [pricedCost, reducedCost, fullValue, kernelCost, hker, problemFinalPrice,
        problemInitPrice, arrival]
    have hmin : levelMin μ t L pr (problemCls J) η ≤
        layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) η := by
      unfold layeredValue
      refine le_iInf fun a => le_iInf fun b => le_iInf₂ fun p hp => ?_
      let X : FullWalk L pr.m := ⟨a, b, p, hp⟩
      exact (ends_levelMin_le_fullValue μ t pr (problemCls J) η X).trans_eq (hcost X).symm
    let WJ := W.walk ho.le J
    have he := hcost WJ
    have hreal : ∃ r : ℝ, fullValue μ t L pr (problemCls J) η WJ = (r : EReal) := by
      have hy : WJ.y₀ ∈ pr.grp (problemCls J) := W.start_mem J
      rw [ends_fullValue_eq, ite_eq_left hy]
      exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := hreal
    refine ⟨W.pre_layered J, W.post_layered J, (he.trans hr).symm ▸ EReal.coe_ne_top _,
      (he.trans hr).symm ▸ EReal.coe_ne_bot _, ?_, ?_, ?_⟩
    · change pricedCost μ t L 0 pr.m _ _ η WJ.walk ≤ _
      rw [he]
      exact (W.slack J ho.le).trans (add_le_add hmin (EReal.coe_le_coe_iff.mpr (by simpa only
        [two_mul] using hslack)))
    · rw [ends_same_cut_offset']
      exact (hclose' J).trans (mul_le_mul_of_nonneg_right hVle (sq_nonneg _))
    · intro c hc hc' hLs hR
      let s := |(((c - (o.1 : ℤ)) * L : ℤ) : ℝ)|
      have hs : 1 ≤ s := hL₁.trans hLs
      have hsn : s ≤ n := hR.trans hRbound
      have hWcomp := ends_scaleW_le_of_growth hg (zero_lt_one.trans_le hL₁) hLs
        ((mul_pos hg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL₁) (1 / 4))).trans_le
          (hgrowth t ht L L hL₁ le_rfl).2.2).le (hgrowth t ht L s hL₁ hLs).1
      have hcne : c ≠ o.1 := by
        intro heq
        have hbad : s = 0 := by simp only [s, heq, sub_self, zero_mul, Int.cast_zero, abs_zero]
        linarith only [hs, hbad]
      have hmove :
          |lineOffset t 0 (cutSite L c (walkCutHeight L c WJ.walk) -
            cutSite L o.1 (W.height J))| ≤ V * scaleW μ s t := by
        rcases lt_or_gt_of_ne hcne with hlo | hhi
        · have hs' : (((((o.1 : ℤ) - c) * L : ℤ)) : ℝ) = s := by
            dsimp only [s]
            rw [show ((o.1 : ℤ) - c) * L = -((c - o.1) * L) by ring, Int.cast_neg]
            exact (abs_of_nonpos (by exact_mod_cast
              (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo.le) (Int.natCast_nonneg L)))).symm
          have hm := hmotion J c o.1 hc hlo (by exact_mod_cast ho.le) (hs'.trans_le hsn)
          rw [hs', ends_pair_walkCutHeight W hL ho.le, ← lineOffset_sub t 0, abs_sub_comm] at hm
          simpa only [lineOffset_sub] using hm
        · have hs' : ((((c - (o.1 : ℤ)) * L : ℤ)) : ℝ) = s :=
            (abs_of_nonneg (by exact_mod_cast
              (mul_nonneg (sub_nonneg.mpr hhi.le) (Int.natCast_nonneg L)))).symm
          have hm := hmotion J o.1 c (Int.natCast_nonneg _) hhi hc' (hs'.trans_le hsn)
          rw [hs', ends_pair_walkCutHeight W hL ho.le] at hm
          exact hm
      have hnear : |lineOffset t 0 (cutSite L o.1 (W.height J) - cutSite L o.1 h)| ≤
          V * scaleW μ L t := by simpa only [ends_same_cut_offset'] using hclose' J
      rw [← lineOffset_sub t 0] at hmove hnear ⊢
      refine (abs_sub_le _ (lineOffset t 0 (cutSite L o.1 (W.height J))) _).trans ?_
      calc
        _ ≤ V * scaleW μ s t + V * scaleW μ L t := add_le_add hmove hnear
        _ ≤ (1 + g⁻¹ ^ 2) * V * scaleW μ s t := by
          have hh := mul_le_mul_of_nonneg_left hWcomp hV
          linarith only [hh, show (1 + g⁻¹ ^ 2) * V * scaleW μ s t =
            V * scaleW μ s t + V * (g⁻¹ ^ 2 * scaleW μ s t) by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul (le_max_right _ _) hVB hV hU₀).trans hpoly) (sq_nonneg _)

/-- An interior site of positive mass meets the encounter tests with overwhelming probability. -/
theorem siteLambda_pos_mem_encounterSet_of_inputs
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
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (h_strict_labels : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
        ∀ i : ℕ, i < pr.m → ∀ b : ℝ,
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) i y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) i y + (b : EReal)) →
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) (i + 1) y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) (i + 1) y + (b : EReal)) →
          dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b ≠ 0 →
          1 ≤ i ∧ ∃ z : ℤ, cutoff μ t (k ^ 19) pr (primaryField ω) i b = ((z : ℝ) : EReal) ∧
            |(z : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 ∧
            |b - levelGap μ t (k ^ 19) pr (primaryField ω)| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR
              μ ((k : ℝ) ^ 19) t ∧
            arrival μ t (k ^ 19) pr .A (primaryField ω) i z + continuation μ t (k ^ 19) pr
              (primaryField ω) i z ≤
              levelMin μ t (k ^ 19) pr .A (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' *
                scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) +
                continuation μ t (k ^ 19) pr (primaryField ω) i (z + 1) ≤
              levelMin μ t (k ^ 19) pr .B (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' *
                scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            ∀ (a a' : ℤ) (πA : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) i z))
              (πB : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) i (z + 1))),
              IsLayeredWalk (k ^ 19) 0 i πA → IsLayeredWalk (k ^ 19) 0 i πB →
              arrival μ t (k ^ 19) pr .A (primaryField ω) 0 a +
                  ((kernelCost μ t (primaryField ω) πA : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .A (primaryField ω) i z →
              arrival μ t (k ^ 19) pr .B (primaryField ω) 0 a' +
                  ((kernelCost μ t (primaryField ω) πB : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) →
              ∀ e ∈ πA.edges, e ∉ πB.edges)
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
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
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω) :=
  siteLambda_pos_mem_encounterSet_of_inputs_core h_ae_levelMin_eq h_ae_existsUnique_isLexOptimal
    h_respTilt_slope_scales_of_useful h_scaleR_growth h_whole_holdsWOP h_strict_labels
    h_kernelPrice_eq_tangentLine F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB₀

end FPPCurvature
