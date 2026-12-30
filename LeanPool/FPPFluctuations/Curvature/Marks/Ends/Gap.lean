/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Wop
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings

/-! The gap between the two initial-price minima (pl:4328–4332). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem ends_groupMin_abs_sub {I J : Finset ℤ} {f g G : ℤ → ℝ} {M : ℝ}
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hf : ∀ y ∈ I, 0 ≤ f y) (hg : ∀ y ∈ J, 0 ≤ g y)
    (hf₀ : ∃ y ∈ I, f y = 0) (hg₀ : ∃ y ∈ J, g y = 0)
    (hG : ∀ y ∈ I, ∀ z ∈ J, |G y - G z| ≤ M) :
    |groupMin I f G - groupMin J g G| ≤ M := by
  obtain ⟨yi, hyi, hi⟩ := exists_eq_groupMin hI f G
  obtain ⟨yj, hyj, hj⟩ := exists_eq_groupMin hJ g G
  obtain ⟨zi, hzi, hfi⟩ := hf₀
  obtain ⟨zj, hzj, hgj⟩ := hg₀
  have hui := groupMin_le f G hzi
  have huj := groupMin_le g G hzj
  rw [hfi, zero_add] at hui
  rw [hgj, zero_add] at huj
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := (abs_le.mp (hG yi hyi zj hzj)).1
    rw [hi]
    linarith only [h, huj, hf yi hyi]
  · have h := (abs_le.mp (hG zi hzi yj hyj)).2
    rw [hj]
    linarith only [h, hui, hg yj hyj]

private theorem ends_markov_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {a b C r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hC : 0 ≤ C) (hr : 0 < r)
    (hi : Integrable (fun ω => X ω ^ r) P) (h : ∫ ω, X ω ^ r ∂P ≤ C * b ^ r) :
    P {ω | a < X ω} ≤ ENNReal.ofReal (C * (b / a) ^ r) := by
  have hsub : {ω | a < X ω} ⊆ {ω | a ^ r ≤ X ω ^ r} :=
    fun ω hω => Real.rpow_le_rpow ha.le hω.le hr.le
  refine (measure_mono hsub).trans ?_
  have hmark := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => Real.rpow_nonneg (hX ω) _) hi (a ^ r)).trans h
  have hreal := (le_div_iff₀' (Real.rpow_pos_of_pos ha r)).2 hmark
  rw [mul_div_assoc, ← Real.div_rpow hb.le ha.le] at hreal
  exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def] using hreal))

private theorem ends_abs_interp_le {f : ℤ → ℝ} {a w v : ℝ}
    (hw : 0 ≤ w) (hv : 0 ≤ v) {y z : ℤ}
    (hy : (y : ℝ) ∈ Icc a (a + w)) (hz : (z : ℝ) ∈ Icc a (a + w))
    (h : ∀ x ∈ Icc a (a + w), ∀ y ∈ Icc a (a + w), x ≠ y →
      |linInterp f x - linInterp f y| ≤
        v * w ^ ((1 : ℝ) / 2 - 1 / 4) * |x - y| ^ (1 / 4 : ℝ)) :
    |f y - f z| ≤ v * Real.sqrt w := by
  by_cases he : (y : ℝ) = (z : ℝ)
  · have he' : y = z := by exact_mod_cast he
    subst z
    rw [sub_self, abs_zero]
    positivity
  have hdist : |(y : ℝ) - z| ≤ w := abs_le.mpr
    ⟨by linarith only [hy.1, hz.2], by linarith only [hy.2, hz.1]⟩
  calc
    |f y - f z| = |linInterp f y - linInterp f z| := by rw [linInterp_intCast, linInterp_intCast]
    _ ≤ _ := h y hy z hz he
    _ ≤ v * w ^ ((1 : ℝ) / 2 - 1 / 4) * w ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)) (by
        positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add' hw (by norm_num : (1 / 2 - 1 / 4 : ℝ) + 1 / 4 ≠ 0),
        sub_add_cancel, Real.sqrt_eq_rpow]

private theorem ends_gap_logarithmic_bound {h₀ n Q A g : ℝ}
    (hh₀ : 0 < h₀) (hn : 1 ≤ n) (hQ : 0 < Q)
    (hlogbig : max 1 (2 + Real.sqrt 2) ≤ Real.log n)
    (hgbig : 1 ≤ g * n ^ (1 / 12 : ℝ)) (hQlower : g * n ^ (1 / 4 : ℝ) ≤ Q)
    (hA : 0 ≤ A) :
    let v := Real.log n ^ A
    let w := 2 * n ^ (h₀ / 20000) * Q ^ 2
    2 * n ^ (1 / 6 : ℝ) + v * Real.sqrt w ≤ Real.log n ^ (A + 1) * n ^ (h₀ / 40000) * Q := by
  intro v w
  let a := h₀ / 20000
  have hnpos := zero_lt_one.trans_le hn
  have hlog : 1 ≤ Real.log n := (le_max_left _ _).trans hlogbig
  have hv : 1 ≤ v := Real.one_le_rpow hlog hA
  have hsqrt : Real.sqrt w = Real.sqrt 2 * n ^ (h₀ / 40000) * Q := by
    dsimp only [w]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * n ^ a), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hQ.le, Real.sqrt_eq_rpow (n ^ a), ← Real.rpow_mul hnpos.le]
    congr 3
    dsimp [a]
    ring
  have herr : n ^ (1 / 6 : ℝ) ≤ Q := calc
    _ ≤ (g * n ^ (1 / 12 : ℝ)) * n ^ (1 / 6 : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hgbig
        (Real.rpow_nonneg hnpos.le (1 / 6))
    _ = g * n ^ (1 / 4 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos]
      norm_num
    _ ≤ _ := hQlower
  have hfactor : Q ≤ v * n ^ (h₀ / 40000) * Q := by
    have hpow : 1 ≤ n ^ (h₀ / 40000) := Real.one_le_rpow hn (by positivity)
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (mul_le_mul hv hpow zero_le_one (zero_le_one.trans hv)) hQ.le)
  have hbiglog : 2 + Real.sqrt 2 ≤ Real.log n := (le_max_right _ _).trans hlogbig
  rw [hsqrt]
  calc
    _ ≤ (2 + Real.sqrt 2) * (v * n ^ (h₀ / 40000) * Q) := by
      have h := herr.trans hfactor
      linarith only [h, show v * (Real.sqrt 2 * n ^ (h₀ / 40000) * Q) =
        Real.sqrt 2 * (v * n ^ (h₀ / 40000) * Q) by ring]
    _ ≤ Real.log n * (v * n ^ (h₀ / 40000) * Q) := mul_le_mul_of_nonneg_right hbiglog (by
      positivity)
    _ = _ := by
      rw [show Real.log n ^ (A + 1) = Real.log n * v by
        rw [Real.rpow_add (zero_lt_one.trans_le hlog), Real.rpow_one, mul_comm]]
      ring

/-- The statement assumed as `h_ae_levelMin_eq` in `levelGap_le_holdsWOP_of_inputs`. -/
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

/-- The statement assumed as `h_layeredProfile_sub_linearExit_of_useful` in
`levelGap_le_holdsWOP_of_inputs`. -/
private abbrev LayeredProfileSubLinearExitOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (ζ : ℝ) (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100) (B r : ℝ) (_hB : 0 < B) (_hr : 1 ≤ r),
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      let G := fun (ω : Config 1) (y : ℤ) =>
        |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal -
          (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y ω).toReal|
      let Y := ⌊((k : ℝ) ^ 20) ^ B⌋
      Integrable (fun ω => (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r) P ∧
      ∫ ω, (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r ∂P ≤
        C * (((k : ℝ) ^ 20) ^ (1 / 12 : ℝ)) ^ r

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in
`levelGap_le_holdsWOP_of_inputs`. -/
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

/-- The statement assumed as `h_profile_holder_of_useful` in `levelGap_le_holdsWOP_of_inputs`. -/
private abbrev ProfileHolderOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (α : ℝ) (_hα : 0 < α) (_hα' : α < 1 / 2),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ a w : ℝ, 0 < w → ∀ v : ℝ, 1 ≤ v →
      MeasurableSet {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ∧
      P {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_scaleR_growth` in `levelGap_le_holdsWOP_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_layeredProfile_finite_groupValue_eq_of_useful` in
`levelGap_le_holdsWOP_of_inputs`. -/
private abbrev LayeredProfileFiniteGroupValueEqOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      ∀ᵐ ω ∂P,
        (∀ y : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊥ ∧
          layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊤) ∧
        ∀ I : Finset ℤ, I.Nonempty → ∀ (f : ℤ → ℝ) (s : ℤ),
          ((groupValue (k ^ 19) m (respTilt μ k t x) I f s ω : ℝ) : EReal) =
            ⨅ y ∈ I, (((f y : ℝ) : EReal) +
              layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y - s))

/-- The statement assumed as `h_exists_abs_deriv_slopeCost_le_of_useful` in
`levelGap_le_holdsWOP_of_inputs`. -/
private abbrev ExistsAbsDerivSlopeCostLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ

/-- The conclusion of `levelGap_le_holdsWOP_of_inputs`. -/
private abbrev LevelGapLeHoldsWOPOfInputsConclusion (F : Measure ℝ≥0) (μ : PtNorm 1)
    (h₀ : ℝ) : Prop :=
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
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((k : ℝ) ^ 20) ^ B' * ((k : ℝ) ^ 20) ^ (h₀ / 40000) * scaleR μ ((k : ℝ) ^ 20) t


private theorem levelGap_le_holdsWOP_of_inputs_core_hbound (μ : PtNorm (1 : ℕ)) (h₀ : ℝ)
    (hh₀ : (0 : ℝ) < h₀) (hh₀' : h₀ < (1 / 10000 : ℝ)) (k₁ k₂ k₃ : ℕ) (g : ℝ) (_hg : (0 : ℝ) < g)
    (hgrowth : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → g * (s / r) ^ (1
        / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ g * s ^
        (1 / 4 : ℝ) ≤ scaleR μ s t) (U : ℝ)
    (hupper : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → scaleR μ (1 : ℝ) t ≤ U) (k₄ k₅ k : ℕ) (t : ℝ)
    (_ht : |t| ≤ (1 : ℝ)) (pr : LayerProblem)
    (hsize : ∀ (J : Cls), ∀ y ∈ pr.grp J, |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (h₀ / (20000 : ℝ))
        * scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t)
    (_hk : (2 : ℕ) ≤ k ∧ k₁ ≤ k ∧ k₂ ≤ k ∧ k₃ ≤ k ∧ k₄ ≤ k ∧ k₅ ≤ k) :
    let n : ℝ := (↑k : ℝ) ^ (20 : ℕ)
    let Q : ℝ := scaleR μ n t
    let _a : ℝ := h₀ / (20000 : ℝ)
    ∀ (_hkR : (2 : ℝ) ≤ (↑k : ℝ)) (_hkone : (1 : ℝ) ≤ (↑k : ℝ)) (_hn : (1 : ℝ) ≤ n)
      (_hnpos : (0 : ℝ) < n) (_ht' : |t| ≤ (5 / 4 : ℝ)) (_hQlower : g * n ^ (1 / 4 : ℝ) ≤ Q)
      (_hQ : (0 : ℝ) < Q) (_hUbig : U ^ (2 : ℕ) ≤ (↑k : ℝ) ^ (20 : ℕ)) (Jc : Cls) (y : ℤ)
      (_hy : y ∈ pr.grp Jc),
    y ∈ Finset.Icc (-⌊n ^ (3 : ℝ)⌋) ⌊n ^ (3 : ℝ)⌋ := by
  intro n Q a hkR hkone hn hnpos ht' hQlower hQ hUbig Jc y hy
  have hQup := (hgrowth t ht' 1 n le_rfl hn).2.1
  rw [div_one] at hQup
  have hW : scaleW μ n t ≤ n * U ^ 2 := by
    unfold scaleW
    calc
      Q ^ 2 ≤ (Real.sqrt n * U) ^ 2 :=
        pow_le_pow_left₀ hQ.le (hQup.trans
          (mul_le_mul_of_nonneg_left (hupper t ht') (Real.sqrt_nonneg _))) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hnpos.le]
  have h := calc
    |(y : ℝ)| ≤ n ^ a * scaleW μ n t := hsize Jc y hy
    _ ≤ n ^ a * (n * n) :=
      mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_left hUbig hnpos.le)) (by
        positivity)
    _ ≤ n ^ (3 : ℝ) := by
      rw [← pow_two n, ← Real.rpow_natCast n 2, ← Real.rpow_add hnpos]
      exact Real.rpow_le_rpow_of_exponent_le hn (by dsimp [a]; linarith)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [Finset.mem_Icc, neg_le]
  exact ⟨Int.le_floor.mpr (by rw [Int.cast_neg]; linarith only [hl]),
    Int.le_floor.mpr hu⟩

/-- The proof of `levelGap_le_holdsWOP_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem levelGap_le_holdsWOP_of_inputs_core (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_layeredProfile_sub_linearExit_of_useful : LayeredProfileSubLinearExitOfUsefulInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_profile_holder_of_useful : ProfileHolderOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_layeredProfile_finite_groupValue_eq_of_useful :
      LayeredProfileFiniteGroupValueEqOfUsefulInput)
    (h_exists_abs_deriv_slopeCost_le_of_useful : ExistsAbsDerivSlopeCostLeOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    LevelGapLeHoldsWOPOfInputsConclusion F μ h₀ := by
  unfold LevelGapLeHoldsWOPOfInputsConclusion
  obtain ⟨k₁, hlevel⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨k₂, hprof⟩ := h_layeredProfile_finite_groupValue_eq_of_useful F hU P hP μ hμ
  obtain ⟨_, K, _, hK, k₃, htilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨c, C, θ, hc, hC, hθ, hholder⟩ :=
    h_profile_holder_of_useful F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨U, hUpos, hupper⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨κ, hκ, hsl⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  have hζ : 0 < h₀ / 100 := by positivity
  have hζ' : h₀ / 100 < 1 / 100 := by linarith
  let A := 2 / θ
  refine ⟨A + 1, by dsimp [A]; positivity, fun D hD => ?_⟩
  let r := max 1 (12 * D)
  have hr : 1 ≤ r := le_max_left _ _
  obtain ⟨J, hJ, k₄, hjoin⟩ :=
    h_layeredProfile_sub_linearExit_of_useful F hU P hP μ hμ
      (h₀ / 100) hζ hζ' 3 r (by norm_num) hr
  have hbig : ∀ᶠ n : ℝ in atTop,
      U ^ 2 ≤ n ∧ Real.log n ≥ max 1 (2 + Real.sqrt 2) ∧
      1 ≤ g * n ^ (1 / 12 : ℝ) ∧
      Real.exp (-c * (Real.log n ^ A) ^ θ) ≤ n ^ (-D) := by
    have hexp : ∀ᶠ n : ℝ in atTop,
        Real.exp (-c * (Real.log n ^ A) ^ θ) ≤ n ^ (-D) := by
      simpa only [A, neg_mul] using
        (ends_eventually_stretchedExp_log_le_rpow (D := D) hc hθ)
    filter_upwards [eventually_ge_atTop (U ^ 2),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 + Real.sqrt 2)),
      (tendsto_rpow_atTop (show 0 < (1 / 12 : ℝ) by norm_num)).eventually_ge_atTop (1 / g),
      hexp] with n hn hlog hpow hexp
    exact ⟨hn, hlog, (div_le_iff₀ hg).mp hpow |>.trans_eq (mul_comm _ _), hexp⟩
  obtain ⟨k₅, hlarge⟩ := ends_eventually_pow_nat (p := 20) (by decide) hbig
  refine ⟨C + J, add_pos hC hJ, max 2 (max k₁ (max k₂ (max k₃ (max k₄ k₅)))), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hsize _hsep hprice hzero
  simp only [max_le_iff] at hk
  let n := (k : ℝ) ^ 20
  let N := pr.m * k ^ 19
  let Q := scaleR μ n t
  let a := h₀ / 20000
  let w := 2 * n ^ a * scaleW μ n t
  let v := Real.log n ^ A
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkone : (1 : ℝ) ≤ k := by linarith
  have hn : 1 ≤ n := one_le_pow₀ hkone
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hL : 2 ≤ k ^ 19 := hk.1.trans (Nat.le_self_pow (by decide) _)
  have hm₁ : 1 ≤ pr.m := by
    apply le_trans _ hm
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
      (div_pos (Real.rpow_pos_of_pos hnpos _) (by positivity))).ne'
  have hN : 2 ≤ N := by simpa only [one_mul] using Nat.mul_le_mul hm₁ hL
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hQlower : g * n ^ (1 / 4 : ℝ) ≤ Q := (hgrowth t ht' 1 n le_rfl hn).2.2
  have hQ : 0 < Q := (mul_pos hg (Real.rpow_pos_of_pos hnpos _)).trans_le hQlower
  have hw : 0 < w := by dsimp [w, scaleW]; positivity
  obtain ⟨hUbig, hlogbig, hgbig, hexp⟩ := hlarge k hk.2.2.2.2.2
  have hlog : 1 ≤ Real.log n := (le_max_left _ _).trans hlogbig
  have hv : 1 ≤ v := Real.one_le_rpow hlog (by dsimp [A]; positivity)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdomain (Jc : Cls) {y : ℤ} (hy : y ∈ pr.grp Jc) :
      (y : ℝ) ∈ Icc (-w/2) (-w/2 + w) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hsize Jc y hy)
    dsimp [w]
    constructor <;> linarith only [hl, hu]
  have hbound (Jc : Cls) {y : ℤ} (hy : y ∈ pr.grp Jc) :
      y ∈ Finset.Icc (-⌊n ^ (3 : ℝ)⌋) ⌊n ^ (3 : ℝ)⌋ := by
    exact levelGap_le_holdsWOP_of_inputs_core_hbound μ h₀ hh₀ hh₀' k₁ k₂ k₃ g hg hgrowth U hupper
      k₄ k₅ k t ht pr hsize hk hkR hkone hn hnpos ht' hQlower hQ hUbig Jc y hy
  obtain ⟨tq, htq, _, _, htq', _, _⟩ := htilt k hk.2.2.2.1 t ht x hx
  obtain ⟨hmH, hH⟩ := hholder tq htq' N (by omega) (-w / 2) w hw v hv
  let H : Set (Config 1) := {ω | ∃ x ∈ Icc (-w / 2) (-w / 2 + w),
      ∃ y ∈ Icc (-w / 2) (-w / 2 + w), x ≠ y ∧
        v * w ^ ((1 : ℝ) / 2 - 1 / 4) * |x - y| ^ (1 / 4 : ℝ) <
        |linInterp (fun i => (regFlat μ tq (deriv (slopeCost μ) tq) 0 N i ω).toReal) x -
          linInterp (fun i => (regFlat μ tq (deriv (slopeCost μ) tq) 0 N i ω).toReal) y|}
  have htailH : P H ≤ ENNReal.ofReal (C * n ^ (-D)) :=
    hH.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by simpa only [v, n,
      neg_mul] using hexp) hC.le))
  let err (ω : Config 1) (y : ℤ) := |(layeredProfile (k ^ 19) pr.m (respTilt μ k t x) ω y).toReal -
    (corLinearExit 0 (N : ℤ) (respTilt μ k t x) y ω).toReal|
  let Z := Finset.Icc (-⌊n ^ (3 : ℝ)⌋) ⌊n ^ (3 : ℝ)⌋
  let X (ω : Config 1) := ⨆ y : Z, err ω y
  have hX (ω : Config 1) : 0 ≤ X ω := Real.iSup_nonneg fun _ => abs_nonneg _
  obtain ⟨hi, hint⟩ := hjoin k hk.2.2.2.2.1 t ht pr.m hm hm' x hx
  let E : Set (Config 1) := {ω | n ^ (1 / 6 : ℝ) < X ω}
  have htailE : P E ≤ ENNReal.ofReal (J * n ^ (-D)) := by
    refine (ends_markov_rpow X hX (Real.rpow_pos_of_pos hnpos _) (Real.rpow_pos_of_pos hnpos _)
      hJ.le (zero_lt_one.trans_le hr) hi hint).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hJ.le
    rw [← Real.rpow_sub hnpos, ← Real.rpow_mul hnpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hn
    have := le_max_right 1 (12 * D)
    dsimp [r]
    linarith
  have hfin : ∀ᵐ ω ∂P, ∀ y : ℤ, ∃ z : ℝ, regFlat μ tq (deriv (slopeCost μ) tq) 0 N y ω = z := by
    rw [ae_all_iff]
    intro y
    filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ tq _ κ hκ (hsl tq htq') N hN y]
      with ω hω
    exact ⟨_, EReal.coe_toReal hω.2.1.ne hω.1.ne' |>.symm⟩
  have hgood := hlevel k hk.2.1 t ht x hx pr hq hm₁ hgrp
  have hprof' := hprof k hk.2.2.1 t ht x hx pr.m hm₁
  obtain ⟨S, hS, hSnull, hSsub⟩ :=
    ends_measurableWitness_of_ae (hgood.and (hprof'.and hfin))
  have hMP := measurePreserving_primaryField F hP
  have hboundP : P {ω | |levelGap μ t (k ^ 19) pr ω| > Real.log n ^ (A + 1) *
      n ^ (h₀ / 40000) * Q} ≤ ENNReal.ofReal ((C + J) * n ^ (-D)) := by
    have hsub : {ω | |levelGap μ t (k ^ 19) pr ω| > Real.log n ^ (A + 1) *
        n ^ (h₀ / 40000) * Q} ⊆ H ∪ E ∪ Sᶜ := by
      intro ω hω
      by_contra hb
      have hnoH : ω ∉ H := fun h => hb (Or.inl (Or.inl h))
      have hnoE : ω ∉ E := fun h => hb (Or.inl (Or.inr h))
      have hs : ω ∈ S := by simpa only [mem_union, mem_compl_iff, not_or, not_not] using (not_or.mp
        hb).2
      obtain ⟨hlvl, hpf, hf⟩ := hSsub ω hs
      let f (y : ℤ) := (layeredProfile (k ^ 19) pr.m pr.q ω y).toReal
      let g₀ (y : ℤ) := (regFlat μ tq (deriv (slopeCost μ) tq) 0 N y ω).toReal
      let K₀ := (N : ℝ) * (slopeCost μ tq - deriv (slopeCost μ) tq * tq)
      have herror (Jc : Cls) {y : ℤ} (hy : y ∈ pr.grp Jc) :
          |f y - (g₀ y + K₀)| ≤ n ^ (1 / 6 : ℝ) := by
        have hωerr : err ω y ≤ X ω :=
          le_ciSup (Finite.bddAbove_range fun z : Z => err ω z) (⟨y, hbound Jc hy⟩ : Z)
        have hlin := corLinearExit_eq_regFlat_add μ tq (deriv (slopeCost μ) tq) N
          (by omega) y ω
        obtain ⟨s, hs⟩ := hf y
        rw [hs, ← EReal.coe_add, htq] at hlin
        have he : err ω y = |f y - (g₀ y + K₀)| := by
          dsimp only [err, f, g₀, K₀]
          have hl := EReal.coe_toReal (hpf.1 y).2 (hpf.1 y).1
          rw [hq, ← hl, hs, hlin, EReal.toReal_coe, EReal.toReal_coe, htq]
          simp only [EReal.toReal_coe]
        change ¬ n ^ (1 / 6 : ℝ) < X ω at hnoE
        exact he ▸ hωerr.trans (le_of_not_gt hnoE)
      have hinterp : ∀ u ∈ Icc (-w/2) (-w/2+w), ∀ z ∈ Icc (-w/2) (-w/2+w), u ≠ z →
          |linInterp g₀ u - linInterp g₀ z| ≤
            v * w ^ ((1 : ℝ) / 2 - 1 / 4) * |u - z| ^ (1 / 4 : ℝ) :=
        fun u hu z hz hnz => le_of_not_gt fun h => hnoH ⟨u, hu, z, hz, hnz, h⟩
      have hosc (y : ℤ) (hy : y ∈ pr.grp .A) (z : ℤ) (hz : z ∈ pr.grp .B) :
          |f y - f z| ≤ 2 * n ^ (1 / 6 : ℝ) + v * Real.sqrt w := by
        have h₁ := herror .A hy
        have h₂ := herror .B hz
        have h₃ := ends_abs_interp_le hw.le (zero_le_one.trans hv) (hdomain .A hy) (hdomain .B hz)
          hinterp
        exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1],
          by linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₃).2]⟩
      have hosc' := ends_groupMin_abs_sub (hgrp .A) (hgrp .B)
        (hprice .A) (hprice .B) (hzero .A) (hzero .B) hosc
      have hgap : |levelGap μ t (k ^ 19) pr ω| ≤ 2 * n ^ (1 / 6 : ℝ) + v * Real.sqrt w := by
        unfold levelGap
        rw [hlvl.2.2.2 .A, hlvl.2.2.2 .B, EReal.toReal_coe, EReal.toReal_coe,
          sub_sub_sub_cancel_right]
        simpa only [groupValue, sub_zero, f] using hosc'
      exact (not_lt_of_ge (hgap.trans
        (ends_gap_logarithmic_bound hh₀ hn hQ hlogbig hgbig hQlower (by dsimp [A]; positivity)))) hω
    calc
      _ ≤ P (H ∪ E ∪ Sᶜ) := measure_mono hsub
      _ ≤ P H + P E + P Sᶜ := (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _)
        _)
      _ ≤ _ := by
        rw [hSnull, add_zero, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add htailH htailE
  let G : Set RSample := {ω | |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
    Real.log n ^ (A + 1) * n ^ (h₀ / 40000) * Q}
  have hme : Measurable (levelGap μ t (k ^ 19) pr) :=
    ((measurable_levelMin μ t (k ^ 19) pr .A).ereal_toReal).sub
      (measurable_levelMin μ t (k ^ 19) pr .B).ereal_toReal
  refine ⟨G, measurableSet_le (continuous_abs.measurable.comp (hme.comp hMP.measurable))
    measurable_const, ?_, fun _ h => h⟩
  rw [show Gᶜ = primaryField ⁻¹' {ω | |levelGap μ t (k ^ 19) pr ω| >
    Real.log n ^ (A + 1) * n ^ (h₀ / 40000) * Q} by ext; simp [G, not_le]]
  exact (hMP.measure_preimage (measurableSet_lt measurable_const (continuous_abs.measurable.comp
    hme)).nullMeasurableSet).trans_le hboundP

/-- The class gap is bounded by the initial-profile oscillation with overwhelming probability. -/
theorem levelGap_le_holdsWOP_of_inputs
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
    (h_layeredProfile_sub_linearExit_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (ζ : ℝ) (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100) (B r : ℝ) (_hB : 0 < B) (_hr : 1 ≤ r),
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      let G := fun (ω : Config 1) (y : ℤ) =>
        |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal -
          (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y ω).toReal|
      let Y := ⌊((k : ℝ) ^ 20) ^ B⌋
      Integrable (fun ω => (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r) P ∧
      ∫ ω, (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r ∂P ≤
        C * (((k : ℝ) ^ 20) ^ (1 / 12 : ℝ)) ^ r)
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
    (h_profile_holder_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (α : ℝ) (_hα : 0 < α) (_hα' : α < 1 / 2),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ a w : ℝ, 0 < w → ∀ v : ℝ, 1 ≤ v →
      MeasurableSet {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ∧
      P {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_layeredProfile_finite_groupValue_eq_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      ∀ᵐ ω ∂P,
        (∀ y : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊥ ∧
          layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊤) ∧
        ∀ I : Finset ℤ, I.Nonempty → ∀ (f : ℤ → ℝ) (s : ℤ),
          ((groupValue (k ^ 19) m (respTilt μ k t x) I f s ω : ℝ) : EReal) =
            ⨅ y ∈ I, (((f y : ℝ) : EReal) +
              layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y - s)))
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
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
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((k : ℝ) ^ 20) ^ B' * ((k : ℝ) ^ 20) ^ (h₀ / 40000) * scaleR μ ((k : ℝ) ^ 20) t
            :=
  levelGap_le_holdsWOP_of_inputs_core h_ae_levelMin_eq h_layeredProfile_sub_linearExit_of_useful
    h_respTilt_slope_scales_of_useful h_profile_holder_of_useful h_scaleR_growth
    h_layeredProfile_finite_groupValue_eq_of_useful h_exists_abs_deriv_slopeCost_le_of_useful F hU
    P hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
