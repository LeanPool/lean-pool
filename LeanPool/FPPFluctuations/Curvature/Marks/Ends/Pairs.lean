/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Ends.MarkWalks
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import Mathlib.Tactic.FinCases
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Mass
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Motion
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Attainment
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Wop
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Ordinary-walk witnesses at sites of positive mark mass (pl:4333–4335). -/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem ends_start_height_bound (μ : PtNorm 1) {t n Q U a : ℝ}
    (hn : 1 ≤ n) (hQ : Q = scaleR μ n t) (hQ₀ : 0 ≤ Q) (hUn : U ^ 2 ≤ n)
    (hQa : scaleR μ n t ≤ Real.sqrt n * U) (ha : a ≤ 1) {y : ℤ}
    (hy : |(y : ℝ)| ≤ n ^ a * scaleW μ n t) :
    |(y : ℝ)| ≤ n ^ (3 : ℕ) := by
  have hnpos := zero_lt_one.trans_le hn
  have hW : scaleW μ n t ≤ n * U ^ 2 := by
    unfold scaleW
    rw [← hQ]
    calc
      Q ^ 2 ≤ (Real.sqrt n * U) ^ 2 := pow_le_pow_left₀ hQ₀ (hQ ▸ hQa) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hnpos.le]
  calc
    _ ≤ n ^ a * scaleW μ n t := hy
    _ ≤ n ^ a * (n * n) :=
      mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_left hUn hnpos.le)) (by positivity)
    _ ≤ _ := by
      rw [← pow_two n, ← Real.rpow_natCast n 2, ← Real.rpow_add hnpos, ← Real.rpow_natCast n 3]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [ha])

private theorem ends_abs_height_diff_le {t H : ℝ} {L : ℕ} (i : ℕ) (u v w : ℤ)
    (hu : |lineOffset t 0 (cutSite L (i + 1) w - cutSite L i u)| ≤ H)
    (hv : |lineOffset t 0 (cutSite L (i + 1) w - cutSite L i v)| ≤ H) :
    |(v : ℝ) - u| ≤ 2 * H := by
  have h : (v : ℝ) - u =
      lineOffset t 0 (cutSite L (i + 1) w - cutSite L i u) -
        lineOffset t 0 (cutSite L (i + 1) w - cutSite L i v) := by
    simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  exact h ▸ (abs_sub _ _).trans (by linarith only [hu, hv])

private theorem ends_two_height_bound {W H : ℝ} {y z target : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hy : |y - target| ≤ W) (hzy : |z - y| ≤ 2 * (H * W)) :
    |y - target| ≤ (2 * H + 1) * W ∧ |z - target| ≤ (2 * H + 1) * W := by
  refine ⟨hy.trans ?_, (abs_sub_le z y target).trans ?_⟩
  · nlinarith only [mul_nonneg hH hW]
  · linarith only [hy, hzy, show (2 * H + 1) * W = 2 * (H * W) + W by ring]

private theorem ends_large_parameters (U cl Cp K B : ℝ) :
    ∀ᶠ n : ℝ in atTop, U ^ 2 ≤ n ∧ max 1 (2 / cl) ≤ Real.log n ∧
      (2 * (Cp * K ^ 2 + K) + 1) * Real.log n ^ B ≤ Real.log n ^ (B + 1) := by
  filter_upwards [eventually_ge_atTop (U ^ 2),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 / cl)),
    ends_eventually_mul_log_rpow_le (A := B) (B := B + 1)
      (C := 2 * (Cp * K^2 + K) + 1) (by linarith)] with n h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

private theorem ends_log_slack {n B₀ cl R Rt : ℝ} (hlog : 1 ≤ Real.log n) (hcl : 0 < cl)
    (hbound : 2 / cl ≤ Real.log n) (hR : 0 ≤ R) (hcomp : cl * R ≤ Rt) :
    Real.log n ^ B₀ * R + Real.log n ^ B₀ * R ≤ Real.log n ^ (B₀ + 1) * Rt := by
  have hlogp := zero_lt_one.trans_le hlog
  have hl := (div_le_iff₀ hcl).mp hbound
  rw [Real.rpow_add hlogp, Real.rpow_one]
  calc
    _ = Real.log n ^ B₀ * (2 * R) := by ring
    _ ≤ Real.log n ^ B₀ * ((Real.log n * cl) * R) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hl hR) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp hlogp.le) (by positivity)

private theorem ends_log_height_budget {n Cp K B : ℝ}
    (hCp : 0 < Cp) (hK : 0 < K) (hlog : 1 ≤ Real.log n) (hB : 0 < B)
    (hlarge : (2 * (Cp * K ^ 2 + K) + 1) * Real.log n ^ B ≤ Real.log n ^ (B + 1)) :
    let H := Cp * Real.log n ^ B * K ^ 2 + K
    2 * H + 1 ≤ Real.log n ^ (B + 1) ∧ H ≤ Real.log n ^ (B + 1) ∧
      1 ≤ Real.log n ^ (B + 1) := by
  let H := Cp * Real.log n ^ B * K ^ 2 + K
  have hH : 0 ≤ H := by positivity
  have hHbig : 2 * H + 1 ≤ Real.log n ^ (B + 1) := by
    have hlogB : 1 ≤ Real.log n ^ B := Real.one_le_rpow hlog hB.le
    calc
      _ ≤ (2 * (Cp * K^2 + K) + 1) * Real.log n ^ B := by
        dsimp only [H]
        nlinarith only [mul_le_mul_of_nonneg_left hlogB
          (show 0 ≤ 2 * K + 1 by positivity)]
      _ ≤ _ := hlarge
  exact ⟨hHbig, by linarith only [hHbig, hH], by linarith only [hHbig, hH]⟩

private theorem ends_intersect_event {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f μ ν)
    {Gw : Set Ω'} {Gs Gae : Set Ω} {Cw Cs x : ℝ}
    (hGw : MeasurableSet Gw) (hGs : MeasurableSet Gs) (hGae : MeasurableSet Gae)
    (hw : ν Gwᶜ ≤ ENNReal.ofReal (Cw * x)) (hs : μ Gsᶜ ≤ ENNReal.ofReal (Cs * x))
    (hae : μ Gaeᶜ = 0) (hCw : 0 ≤ Cw * x) (hCs : 0 ≤ Cs * x) :
    MeasurableSet (((f ⁻¹' Gw) ∩ Gs) ∩ Gae) ∧
    μ (((f ⁻¹' Gw) ∩ Gs) ∩ Gae)ᶜ ≤ ENNReal.ofReal ((Cw + Cs) * x) := by
  have hw' : μ (f ⁻¹' Gw)ᶜ ≤ ENNReal.ofReal (Cw * x) := by
    rw [← preimage_compl, hf.measure_preimage hGw.compl.nullMeasurableSet]
    exact hw
  obtain ⟨hI, hIbound⟩ := ends_measurableWitness_inter hCw hCs
    (hGw.preimage hf.measurable) hGs hw' hs
  refine ⟨hI.inter hGae, ?_⟩
  rw [compl_inter]
  exact (measure_union_le _ _).trans (by rw [hae, add_zero, add_mul]; exact hIbound)

/-- The statement assumed as `h_ae_levelMin_eq` in `ends_pair_exists_of_holdsWOP_inputs`. -/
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
`ends_pair_exists_of_holdsWOP_inputs`. -/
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
`ends_pair_exists_of_holdsWOP_inputs`. -/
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

/-- The statement assumed as `h_scaleR_growth` in `ends_pair_exists_of_holdsWOP_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_whole_holdsWOP` in `ends_pair_exists_of_holdsWOP_inputs`. -/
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

/-- The statement assumed as `h_strict_labels` in `ends_pair_exists_of_holdsWOP_inputs`. -/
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

/-- The conclusion of `ends_pair_exists_of_holdsWOP_inputs`. -/
private abbrev EndsPairExistsOfHoldsWOPInputsConclusion (F : Measure ℝ≥0) (μ : PtNorm 1)
    (h₀ : ℝ) (B₀ : ℝ) : Prop :=
    ∃ B : ℝ, 0 < B ∧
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
        ∀ (o : Site) (ho : o.1 < pr.m),
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
            (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o →
          ∃ W : EndsPair μ t (k ^ 19) pr (primaryField ω) o.1
              (lagWindow μ t B₀ (k ^ 20) (k ^ 19) + lagWindow μ t B₀ (k ^ 20) (k ^ 19)),
            (∀ J, |(W.height J : ℝ) - ((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤
              Real.log ((k : ℝ) ^ 20) ^ B * scaleW μ ((k : ℝ) ^ 19) t) ∧
            ∀ (J : Fin 2) (c c' : ℤ), 0 ≤ c → c < c' → c' ≤ pr.m →
              (((c' - c) * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤ (k : ℝ) ^ 20 →
              |lineOffset t 0
                (cutSite (k ^ 19) c' (walkCutHeight (k ^ 19) c' (W.walk ho.le J).walk) -
                  cutSite (k ^ 19) c (walkCutHeight (k ^ 19) c (W.walk ho.le J).walk))| ≤
                Real.log ((k : ℝ) ^ 20) ^ B *
                  scaleW μ (((c' - c) * (k ^ 19 : ℕ) : ℤ) : ℝ) t

/-- The growth estimate makes `scaleR` positive at lengths at least one. -/
private theorem ends_scaleR_pos_of_growth {μ : PtNorm 1} {c K : ℝ} (hc : 0 < c)
    (hgrowth : ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧ c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    {t s : ℝ} (ht : |t| ≤ K) (hs : 1 ≤ s) : 0 < scaleR μ s t :=
  (mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _)).trans_le
    (hgrowth t ht s s hs le_rfl).2.2

/-- The proof of `ends_pair_exists_of_holdsWOP_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem ends_pair_exists_of_holdsWOP_inputs_core (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_ae_existsUnique_isLexOptimal : AeExistsUniqueIsLexOptimalInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (h_whole_holdsWOP : WholeHoldsWOPInput)
    (h_strict_labels : StrictLabelsInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (hB₀ : 0 < B₀) :
    EndsPairExistsOfHoldsWOPInputsConclusion F μ h₀ B₀ := by
  unfold EndsPairExistsOfHoldsWOPInputsConclusion
  obtain ⟨cl, K, hcl, hK, k₁, htq⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨k₂, hlevel⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨k₃, hlex⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨U, hUpos, hu⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨Bp, _, hs⟩ := h_strict_labels F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Cp, B, hCp, hB, hwhole⟩ := h_whole_holdsWOP F hU P hP μ hμ (B₀ + 1)
    (by positivity) (h₀ / 100) (by positivity) (by linarith)
  refine ⟨B + 1, by positivity, fun D hD => ?_⟩
  obtain ⟨Cw, hCw, hWhole⟩ := ends_measurableWitness_of_holdsWOP hwhole D hD
  obtain ⟨Cs, hCs, k₄, hStrict⟩ := hs D hD
  obtain ⟨k₅, hlarge⟩ :=
    ends_eventually_pow_nat (p := 20) (by decide) (ends_large_parameters U cl Cp K B)
  refine ⟨Cw + Cs, add_pos hCw hCs, max 2 (max k₁ (max k₂ (max k₃ (max k₄ k₅)))), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero
  simp only [max_le_iff] at hk
  let n := (k : ℝ) ^ 20
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let b := lagWindow μ t B₀ (k ^ 20) L
  let a := h₀ / 20000
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkone : (1 : ℝ) ≤ k := by linarith
  have hn : 1 ≤ n := one_le_pow₀ hkone
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hL : 1 ≤ L := one_le_pow₀ (show 1 ≤ k by omega)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLn : (L : ℝ) ≤ n := by
    simpa only [L, n, Nat.cast_pow] using pow_le_pow_right₀ hkone (by decide : 19 ≤ 20)
  have hm₁ : 1 ≤ pr.m := by
    apply le_trans _ hm
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
      (div_pos (Real.rpow_pos_of_pos hnpos _) (by positivity))).ne'
  obtain ⟨hUn, hlog', hlarge⟩ := hlarge k hk.2.2.2.2.2
  have hlog : 1 ≤ Real.log n := (le_max_left _ _).trans hlog'
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hR (s : ℝ) (hs : 1 ≤ s) := ends_scaleR_pos_of_growth hg hgrowth ht' hs
  have hWL : 0 ≤ scaleW μ L t := sq_nonneg _
  have hb : 0 < b := by
    dsimp only [b, lagWindow]
    rw [Nat.cast_pow]
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _) (hR L hLR)
  have hd : (d : ℝ) ≤ scaleW μ L t := by
    dsimp only [d, respShift]
    rw [← show (L : ℝ) = (k : ℝ) ^ 19 by simp only [L, Nat.cast_pow]]
    exact Nat.floor_le hWL
  have hs' (J : Cls) {y : ℤ} (hy : y ∈ pr.grp J) : |(y : ℝ)| ≤ n ^ (3 : ℕ) := by
    have hu' := (hgrowth t ht' 1 n le_rfl hn).2.1
    rw [div_one] at hu'
    exact ends_start_height_bound μ (a := a) hn rfl (hR n hn).le hUn
      (hu'.trans (mul_le_mul_of_nonneg_left (hu t ht') (Real.sqrt_nonneg _)))
      (by dsimp [a]; linarith) (hsize J y hy)
  obtain ⟨tq, htq', _, hslope, htqBound, hcompare, _⟩ := htq k hk.2.1 t ht x hx
  have htilt : deriv (slopeCost μ) tq = pr.q := htq'.trans hq.symm
  have hR' (s : ℝ) (hs : 1 ≤ s) := ends_scaleR_pos_of_growth hg hgrowth htqBound hs
  have hbSlack : b + b ≤ Real.log n ^ (B₀ + 1) * scaleR μ L tq := by
    simpa only [b, lagWindow, Nat.cast_pow, n] using ends_log_slack hlog hcl
      ((le_max_right _ _).trans hlog') (hR L hLR).le (hcompare L hLR hLn).1
  let H := Cp * Real.log n ^ B * K^2 + K
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨hHbig, hH', h1H⟩ := ends_log_height_budget hCp hK hlog hB hlarge
  obtain ⟨Gw, hGw, hw, hwsub⟩ := hWhole ⟨(k, tq), hk.1, htqBound⟩
  obtain ⟨Gs, hGs, hs, hstrict⟩ :=
    hStrict k hk.2.2.2.2.1 t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero
  have hMP := measurePreserving_primaryField F hP
  have hlevels := hMP.quasiMeasurePreserving.ae (hlevel k hk.2.2.1 t ht x hx pr hq hm₁ hgrp)
  have hlexs := hlex k hk.2.2.2.1 t ht x hx pr hq hm₁ hgrp
  obtain ⟨Gae, hGae, hae, hsubae⟩ := ends_measurableWitness_of_ae
    (hlevels.and (hlexs.and (ae_finite_isPath_walkCost_le F hU.assumptionW)))
  have hw' : P Gwᶜ ≤ ENNReal.ofReal (Cw * n ^ (-D)) := by simpa only [n, Nat.cast_pow] using hw
  obtain ⟨hI, htail⟩ := ends_intersect_event hMP hGw hGs hGae hw' hs hae
    (by positivity) (by positivity)
  refine ⟨_, hI, htail, ?_⟩
  intro ω hω o ho hpos
  obtain ⟨hlevel, hlex, hfinite⟩ := hsubae ω hω.2
  have hwgood := hwsub hω.1.1
  let η := primaryField ω
  have hmotion (J : Cls) (W : FullWalk L pr.m) (hsW : W.y₀ ∈ pr.grp J)
      (hvW : fullValue μ t L pr J η W ≤ levelMin μ t L pr J η + ((b + b : ℝ) : EReal)) (c c' : ℤ)
      (hc : 0 ≤ c) (hcc : c < c') (hc' : c' ≤ pr.m) (hcut : (((c' - c) * L : ℤ) : ℝ) ≤ n) :
      |lineOffset t 0 (cutSite L c' (walkCutHeight L c' W.walk) -
        cutSite L c (walkCutHeight L c W.walk))| ≤ H * scaleW μ (((c' - c) * L : ℤ) : ℝ) t := by
    let s := (((c' - c) * L : ℤ) : ℝ)
    have hLs : (L : ℝ) ≤ s := by
      dsimp only [s]
      have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ c' - c by omega) (Int.natCast_nonneg L)
      rw [one_mul] at h
      exact_mod_cast h
    have hs₁ := hLR.trans hLs
    have hbm : ((pr.m : ℤ) * (k ^ 19 : ℕ) : ℝ) ≤ 2 * respLayers (h₀ / 100) k * (k : ℝ) ^ 19 := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm'.le) (by positivity)
    have hsm : (k : ℝ) ^ 19 ≤ (pr.m : ℝ) * (k : ℝ) ^ 19 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ pr.m by exact_mod_cast hm₁) (by positivity : 0 ≤ (k : ℝ) ^ 19)
    have hWhole' := hwgood 0 pr.m le_rfl (by exact_mod_cast hm₁)
      (by simpa only [Nat.cast_pow, Int.cast_natCast] using hbm) W.y₀ (hs' J hsW) ((k : ℝ) ^ 19)
      le_rfl (by simpa only [Int.cast_sub, Int.cast_zero, sub_zero, Int.cast_natCast, Nat.cast_pow]
        using hsm)
      W.y₁ W.walk W.layered
    have hcomp (w' : ℤ) (p' : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m w'))
      (hp' : IsLayeredWalk L 0 pr.m p') : reducedCost μ tq (deriv (slopeCost μ) tq) η W.walk ≤
      reducedCost μ tq (deriv (slopeCost μ) tq) η p' + Real.log n ^ (B₀ + 1) * scaleR μ L tq :=
      (ends_reducedCost_le_of_fullValue_le μ t tq pr J η W ⟨W.y₀, w', p', hp'⟩ rfl hsW htilt
      (b + b) hvW).trans (add_le_add_right hbSlack _)
    have hport := (hWhole' (by simpa only [L, n, Nat.cast_pow] using hcomp)).1
    have hmove := ends_motion_at_ordered_cuts hL μ tq W (Cp * Real.log n ^ B)
      (fun i j hij hj hi hj' hd => (hport i j hij hj (by
        simpa only [L, Nat.cast_pow] using hi) (by simpa only [L, Nat.cast_pow] using hj')
        (by simpa only [L, Nat.cast_pow] using hd)).1) hc hcc hc'
    let z := cutSite L c' (walkCutHeight L c' W.walk) - cutSite L c (walkCutHeight L c W.walk)
    have hz : |(z.1 : ℝ)| = s := by
      change |(((c' * L - c * L : ℤ)) : ℝ)| = _
      rw [← sub_mul, abs_of_nonneg (zero_le_one.trans hs₁)]
    exact ends_motion_change_slope μ (zero_lt_one.trans_le hs₁) hcut hK.le (by positivity)
      (hgrowth t ht' s n hs₁ hcut).2.1 (hR n hn).le (hR' s hs₁).le (hcompare s hs₁ hcut).2
      hslope z hz hmove
  have hmotion' (W : EndsPair μ t L pr η o.1 (b + b)) (J : Fin 2) (c c' : ℤ)
      (hc : 0 ≤ c) (hcc : c < c') (hc' : c' ≤ pr.m) (hcut : (((c' - c) * L : ℤ) : ℝ) ≤ n) :
      |lineOffset t 0 (cutSite L c' (walkCutHeight L c' (W.walk ho.le J).walk) -
        cutSite L c (walkCutHeight L c (W.walk ho.le J).walk))| ≤
        Real.log n ^ (B + 1) * scaleW μ (((c' - c) * L : ℤ) : ℝ) t :=
    (hmotion (problemCls J) (W.walk ho.le J) (W.start_mem J) (W.slack J ho.le) c c' hc hcc hc'
      hcut).trans (mul_le_mul_of_nonneg_right hH' (sq_nonneg _))
  rcases ends_siteLambda_pos_cases μ t L d (k ^ 20) pr b ω o hpos with hxpos | hypos
  · obtain ⟨v, _, hcon, hdstar⟩ :=
      ends_exists_contribOK_of_siteXabs_pos μ t L d (k ^ 20) pr b hb.le ω o hxpos
    obtain ⟨⟨z, hz, hzcut, hst, hst', hva, hvb⟩, _⟩ := hcon
    obtain ⟨hi, z', hz', _, _, _, _, hdisj⟩ :=
      hstrict ω hω.1.2 o.1 ho (levelGap μ t L pr η + v) hst hst' hdstar
    have hzz : z' = z := by exact_mod_cast EReal.coe_eq_coe_iff.mp (hz'.symm.trans hzcut)
    subst z'
    obtain ⟨A⟩ := ends_nonempty_cutWalk_of_near μ t L pr .A η o.1 ho.le z b hb hfinite
      (hlevel.1 .A o.1 hi ho.le z) (hlevel.2.1 o.1 ho.le z) hva
    obtain ⟨WB⟩ := ends_nonempty_cutWalk_of_near μ t L pr .B η o.1 ho.le (z + 1) b hb hfinite
      (hlevel.1 .B o.1 hi ho.le (z + 1)) (hlevel.2.1 o.1 ho.le (z + 1)) hvb
    have hdis : Disjoint (walkEdgeSet A.pre) (walkEdgeSet WB.pre) := by
      rw [Set.disjoint_left]
      exact fun _ he => hdisj A.start WB.start A.pre WB.pre A.prefix_layered WB.prefix_layered
        A.prefix_min WB.prefix_min _ he
    obtain ⟨W, hW₀, hW₁⟩ := ends_pair_of_cutWalks A WB hdis
    have hm₀ (J : Fin 2) : |(W.height J : ℝ) - ((o.2 * d : ℤ) : ℝ)| ≤ d := by
      fin_cases J
      · change |(W.height 0 : ℝ) - _| ≤ _
        rw [hW₀]
        exact (ends_siteCell_adjacent_bounds hz).1
      · change |(W.height 1 : ℝ) - _| ≤ _
        rw [hW₁]
        exact (ends_siteCell_adjacent_bounds hz).2
    have hp₀ (J : Fin 2) : |(W.height J : ℝ) - ((o.2 * d : ℤ) : ℝ)| ≤
        Real.log n ^ (B + 1) * scaleW μ L t :=
      (hm₀ J).trans (hd.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1H hWL))
    exact ⟨W, fun J => by simpa only [L, Nat.cast_pow] using hp₀ J, hmotion' W⟩
  · obtain ⟨WA, WB, hA, hB, hne, hcomm, hcell⟩ := hypos
    obtain ⟨W, hWA, hWB⟩ := ends_pair_of_lex μ t pr ω hL ho.le WA WB hA hB
      (hlex .A).1 (fun J => (hlex J).2.2) (hne _ le_rfl) (b + b) (by positivity)
    have hWA' : W.height 0 = walkCutHeight L o.1 WA.walk := by
      rw [← hWA, ends_pair_walkCutHeight W hL]
    have hWB' : W.height 1 = walkCutHeight L o.1 WB.walk := by
      rw [← hWB, ends_pair_walkCutHeight W hL]
    have hcostA : fullValue μ t L pr .A η WA ≤ levelMin μ t L pr .A η + ((b + b : ℝ) : EReal) := by
      rw [← hWA]
      exact W.slack 0 ho.le
    have hcostB : fullValue μ t L pr .B η WB ≤ levelMin μ t L pr .B η + ((b + b : ℝ) : EReal) := by
      rw [← hWB]
      exact W.slack 1 ho.le
    have hdst : (((((o.1 + 1 : ℕ) : ℤ) - o.1) * L : ℤ) : ℝ) = L := by
      rw [show (((o.1 + 1 : ℕ) : ℤ) - o.1) = 1 by omega, one_mul, Int.cast_natCast]
    have hmoveA := hmotion .A WA (by rw [← hWA]; exact W.start_mem 0) hcostA o.1 (o.1 + 1 : ℕ)
      (by omega) (by omega) (by omega) (hdst.trans_le hLn)
    have hmoveB := hmotion .B WB (by rw [← hWB]; exact W.start_mem 1) hcostB o.1 (o.1 + 1 : ℕ)
      (by omega) (by omega) (by omega) (hdst.trans_le hLn)
    rw [hdst] at hmoveA hmoveB
    simp only [Nat.cast_add, Nat.cast_one, hcomm] at hmoveA
    simp only [Nat.cast_add, Nat.cast_one] at hmoveB
    have hdiff := ends_abs_height_diff_le (t := t) (L := L) (H := H * scaleW μ L t) o.1
      (walkCutHeight L o.1 WA.walk) (walkCutHeight L o.1 WB.walk)
      (walkCutHeight L (o.1 + 1) WB.walk) hmoveA hmoveB
    have hcell' := (ends_siteCell_adjacent_bounds hcell).1
    obtain ⟨hy₀, hy₁⟩ := ends_two_height_bound hWL hH (hcell'.trans hd) hdiff
    rw [← hWA'] at hy₀
    rw [← hWB'] at hy₁
    refine ⟨W, fun J => ?_, hmotion' W⟩
    have hh : |(W.height J : ℝ) - ((o.2 * d : ℤ) : ℝ)| ≤ (2 * H + 1) * scaleW μ L t := by
      fin_cases J
      · exact hy₀
      · exact hy₁
    simpa only [L, Nat.cast_pow] using hh.trans (mul_le_mul_of_nonneg_right hHbig hWL)

/-- A positive mark supplies two full walks with controlled cut motion. -/
theorem ends_pair_exists_of_holdsWOP_inputs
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
    ∃ B : ℝ, 0 < B ∧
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
        ∀ (o : Site) (ho : o.1 < pr.m),
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
            (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o →
          ∃ W : EndsPair μ t (k ^ 19) pr (primaryField ω) o.1
              (lagWindow μ t B₀ (k ^ 20) (k ^ 19) + lagWindow μ t B₀ (k ^ 20) (k ^ 19)),
            (∀ J, |(W.height J : ℝ) - ((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤
              Real.log ((k : ℝ) ^ 20) ^ B * scaleW μ ((k : ℝ) ^ 19) t) ∧
            ∀ (J : Fin 2) (c c' : ℤ), 0 ≤ c → c < c' → c' ≤ pr.m →
              (((c' - c) * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤ (k : ℝ) ^ 20 →
              |lineOffset t 0
                (cutSite (k ^ 19) c' (walkCutHeight (k ^ 19) c' (W.walk ho.le J).walk) -
                  cutSite (k ^ 19) c (walkCutHeight (k ^ 19) c (W.walk ho.le J).walk))| ≤
                Real.log ((k : ℝ) ^ 20) ^ B *
                  scaleW μ (((c' - c) * (k ^ 19 : ℕ) : ℤ) : ℝ) t :=
  ends_pair_exists_of_holdsWOP_inputs_core h_ae_levelMin_eq h_ae_existsUnique_isLexOptimal
    h_respTilt_slope_scales_of_useful h_scaleR_growth h_whole_holdsWOP h_strict_labels F hU P hP μ
    hμ h₀ hh₀ hh₀' B₀ hB₀

end FPPCurvature
