/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.TimeBlocks
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.ShiftedBounds

/-! Weighted product mass from the shifted bounds on the exact hit support. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The product of the packed hitting and free factor norms at a hitting point. -/
noncomputable def packedHitNorm {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (p : HitPoint) : ℝ :=
  factorL2 (fredholmMeasure b) (packedHittingFactor h ε r ξ b p) *
    factorL2 (fredholmMeasure b) (packedFreeFactor h ε r ξ b p.1)

/-- The product of the continuum hitting and free factor norms at a hitting point. -/
noncomputable def continuumHitNorm {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (p : HitPoint) : ℝ :=
  factorL2 (fredholmMeasure b) (continuumHittingFactor h r ξ p) *
    factorL2 (fredholmMeasure b) (continuumFreeFactor h r ξ p.1)

theorem packedHitTail_unweight {μ : Measure HitPoint} {F : HitPoint → ℝ}
    (hF : Measurable F) (hF0 : ∀ p, 0 ≤ F p)
    (hi : Integrable (fun p => hitTailWeight p * F p) μ) : Integrable F μ := by
  apply hi.mono' hF.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (hF0 p), mul_comm]
  exact le_mul_of_one_le_right (hF0 p) (hitTailWeight_one_le p)

theorem packedHitTail_mass_integrate {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {V : Type} [MeasurableSpace V] (G : HitPoint → V), Measurable G →
      ∀ b : V, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b))
    {E F : HitPoint → ℝ} (hE : Measurable E)
    (hF : Measurable F) (hF0 : ∀ p, 0 ≤ F p)
    {C : ℝ≥0∞} (hC : C < ∞) {A : ℝ} (hA : 0 ≤ A)
    (hi : (∫⁻ p, ENNReal.ofReal (hitTailWeight p * E p) ∂hitPointMeasure ν H) ≤ C)
    (hb : ∀ z w q, H z w = some q → F (z, q) ≤ A * E (z, q)) :
    Integrable (fun p => hitTailWeight p * F p) (hitPointMeasure ν H) ∧
      (∫ p, hitTailWeight p * F p ∂hitPointMeasure ν H) ≤ A * C.toReal := by
  have hw (p : HitPoint) : 0 ≤ hitTailWeight p := zero_le_one.trans (hitTailWeight_one_le p)
  have he : Measurable (fun p => ENNReal.ofReal (hitTailWeight p * E p)) :=
    (hitTailWeight_measurable.mul hE).ennreal_ofReal
  apply packedHitTail_integral_of_lintegral (hitTailWeight_measurable.mul hF)
    (fun p => mul_nonneg (hw p) (hF0 p)) (mul_nonneg hA ENNReal.toReal_nonneg)
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal A * ENNReal.ofReal (hitTailWeight p * E p) ∂hitPointMeasure ν H := by
      apply packedHitTail_lintegral_mono_support ν H hH
        (hitTailWeight_measurable.mul hF).ennreal_ofReal
        ((measurable_const (a := ENNReal.ofReal A)).mul he)
      intro z w q hq
      change ENNReal.ofReal (hitTailWeight (z, q) * F (z, q)) ≤
        ENNReal.ofReal A * ENNReal.ofReal (hitTailWeight (z, q) * E (z, q))
      rw [← ENNReal.ofReal_mul hA, mul_left_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb z w q hq) (hw _))
    _ ≤ ENNReal.ofReal (A * C.toReal) := by
      rw [lintegral_const_mul _ he, ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hC.ne]
      exact mul_le_mul_right hi _

theorem packedHitTail_packed_norm_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    Measurable (packedHitNorm h ε r ξ b) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  exact (packedHitTail_factorL2_measurable (fredholmMeasure b) (packedHitTail_hit_joint h ε r ξ
    b)).mul
    ((packedHitTail_factorL2_measurable (fredholmMeasure b)
      (packedHitTail_free_joint h ε r ξ b)).comp measurable_fst)

theorem packedHitTail_continuum_norm_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    Measurable (continuumHitNorm h r ξ b) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  exact (packedHitTail_factorL2_measurable (fredholmMeasure b) (packedHitTail_continuum_hit_joint h
    r ξ)).mul
    ((packedHitTail_factorL2_measurable (fredholmMeasure b)
      (packedHitTail_continuum_free_joint h r ξ)).comp measurable_fst)

theorem packedHitTail_product_bound {C f g x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : x ≤ C * f) (hG : y ≤ C * g) : y * x ≤ C ^ 2 * (f * g) := by
  calc
    _ ≤ (C * g) * (C * f) := mul_le_mul hG hF hx (hy.trans hG)
    _ = _ := by ring

theorem packedHitTail_eval_bound {C f g x y p q : ℝ}
    (hF : |x| ≤ C * f / q) (hG : |y| ≤ C * g * p) :
    |y * x| ≤ (C ^ 2 * (p / q)) * (f * g) := by
  rw [abs_mul]
  calc
    _ ≤ (C * g * p) * (C * f / q) := mul_le_mul hG hF (abs_nonneg _) ((abs_nonneg _).trans hG)
    _ = _ := by ring

theorem packedHitTail_eval_measurable {Y : Type*} [MeasurableSpace Y]
    (G : HitPoint → Y → ℝ) (F : ℝ → Y → ℝ)
    (hG : Measurable (fun p : HitPoint × Y => G p.1 p.2))
    (hF : Measurable (fun p : ℝ × Y => F p.1 p.2)) (u v : Y) :
    Measurable (fun p : HitPoint => G p u * F p.1 v) := by
  have hg : Measurable (fun p : HitPoint => (p, u)) :=
    measurable_id.prodMk measurable_const
  have hf : Measurable (fun p : HitPoint => (p.1, v)) :=
    measurable_fst.prodMk measurable_const
  exact (hG.comp hg).mul (hF.comp hf)

theorem packedHitTail_packed_moments {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero,
      (Integrable (fun p => hitTailWeight p * packedHitNorm h ε r ξ b p) (packedHitMeasure h ε) ∧
        (∫ p, hitTailWeight p * packedHitNorm h ε r ξ b p ∂packedHitMeasure h ε) ≤ C) ∧
      ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b,
        let F := fun p : HitPoint => |packedHittingFactor h ε r ξ b p u *
          packedFreeFactor h ε r ξ b p.1 v|
        Integrable (fun p => hitTailWeight p * F p) (packedHitMeasure h ε) ∧
        (∫ p, hitTailWeight p * F p ∂packedHitMeasure h ε) ≤
          C * packedConjugatingWeight ξ u / packedConjugatingWeight ξ v := by
  obtain ⟨B₀, hbar⟩ := packed_barrier_upper h
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right ..
  have hbar' := hbar.mono (fun _ hd d => (hd d).trans (le_max_left B₀ 0))
  obtain ⟨a, ha, hfac⟩ := packedAiryFactors_shifted_bounds h r ξ b B
  obtain ⟨s, hs, M, hM, hEnv⟩ := packedHitTail_weighted_envelope h hB ha hbar'
  obtain ⟨K, hK, hfac⟩ := hfac a s le_rfl (by linarith)
  refine ⟨K ^ 2 * M.toReal, by positivity, ?_⟩
  filter_upwards [hbar', hEnv, hfac] with ε hbar hEnv hfac
  let ν := geometricSteps (TASEP.packedSites h ε).card
  let H := packedFirstHit h ε
  have he := packedHitTail_envelope_measurable a s
  have hb (z : ℝ) (w : Fin (TASEP.packedSites h ε).card → ℕ) (q : ℝ × ℝ)
      (hh : H z w = some q) : ∃ d : ℕ, q.1 = ε.val * (d : ℝ) ∧ q.2 ≤ B := by
    obtain ⟨d, heq, _, hlt⟩ := packedHitTail_success h ε z w hh
    exact ⟨d.val, heq, hlt.le.trans (hbar d)⟩
  constructor
  · apply packedHitTail_mass_integrate ν H (measurable_packedFirstHit_output h ε) he
      (packedHitTail_packed_norm_measurable h ε r ξ b)
      (fun p => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM (sq_nonneg K) hEnv
    rintro z w ⟨S, β⟩ hhit
    obtain ⟨d, hd, hβ⟩ := hb z w (S, β) hhit
    change S = ε.val * (d : ℝ) at hd
    subst S
    obtain ⟨_, _, hF, hG, _⟩ := hfac z β d hβ
    exact packedHitTail_product_bound (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hF hG
  · intro u hu v hv
    let P := packedConjugatingWeight ξ
    have huP := packedConjugatingWeight_pos ξ u
    have hvP := packedConjugatingWeight_pos ξ v
    let E (p : HitPoint) := packedHittingFactor h ε r ξ b p u * packedFreeFactor h ε r ξ b p.1 v
    have hm : Measurable E :=
      packedHitTail_eval_measurable (packedHittingFactor h ε r ξ b) (packedFreeFactor h ε r ξ b)
        (packedHitTail_hit_joint h ε r ξ b) (packedHitTail_free_joint h ε r ξ b) u v
    have hbound := packedHitTail_mass_integrate ν H (measurable_packedFirstHit_output h ε) he
      hm.norm (fun p => norm_nonneg (E p)) hM
      (show 0 ≤ K ^ 2 * (P u / P v) from mul_nonneg (sq_nonneg _) (div_nonneg huP.le hvP.le))
      hEnv
    have hj := hbound (by
      rintro z w ⟨S, β⟩ hhit
      obtain ⟨d, hd, hβ⟩ := hb z w (S, β) hhit
      change S = ε.val * (d : ℝ) at hd
      subst S
      obtain ⟨_, _, _, _, hF, hG⟩ := hfac z β d hβ
      have hf1 : Real.exp (-a * (v.2 - b v.1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (sub_nonneg.mpr (le_of_lt hv)))
      have hg1 : Real.exp (-(s / 2) * (u.2 - b u.1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (sub_nonneg.mpr (le_of_lt hu)))
      rw [Real.norm_eq_abs]
      exact packedHitTail_eval_bound
        ((hF v hv).trans (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hf1) hvP.le))
        ((hG u hu).trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hg1) huP.le)))
    rw [show K ^ 2 * (P u / P v) * M.toReal = K ^ 2 * M.toReal * P u / P v by ring] at hj
    simpa only [Real.norm_eq_abs, E, ν, H, P, packedHitMeasure] using hj

end KPZDirectedLandscape.KPZFixedPoint
