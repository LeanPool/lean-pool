/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Endpoints
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Window
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.WindowError
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite-window comparison with the response (pl:3424–3439). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem tel_response_comparison (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (pr : LayerProblem) (hm : 1 ≤ pr.m)
    (hgrp : ∀ J, (pr.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w)
    (Q R : ℝ) (hR : 0 ≤ R) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφb : ∀ c, |φ c| ≤ 1)
    (harr : ∀ᵐ ω ∂P, ∀ J y,
      arrival μ t L pr J ω pr.m y ≠ ⊥ ∧ arrival μ t L pr J ω pr.m y ≠ ⊤)
    (hcont : ∀ i ≤ pr.m, ∀ᵐ ω ∂P, ∀ y, continuation μ t L pr ω i y ≠ ⊥)
    (hcut : ∀ᵐ ω ∂P, ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω pr.m w + continuation μ t L pr ω pr.m w)
    (hlevel : ∀ᵐ ω ∂P, ∀ J, levelMin μ t L pr J ω =
      ((groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
        pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal))
    (hdom : ∀ i ≤ pr.m, ∃ G : Config 1 → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ b, |b| ≤ R → |(dispMin μ t L d pr ω i b).toReal| ≤ G ω) :
    let C := (pr.q - deriv (slopeCost μ) t) * (d : ℝ)
    let A := groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) 0
    let A' := groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) d
    let B := groupValue L pr.m pr.q (pr.grp .B) (pr.price .B) 0
    let V (c : ℝ) := (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
    |C| < R / 2 → Integrable A P → Integrable A' P → Integrable B P → Integrable V →
    (∀ i ∈ Finset.range pr.m, Integrable (fun ω => ∫ b in (-R)..R,
      φ ((b - C) / Q) * dStar μ t L d n pr ω i b) (sampleLaw F)) ∧
    |responseFunctional P L pr.m d pr.q Q (pr.grp .A) (pr.grp .B) (pr.price .A) (pr.price .B) φ -
      (1 / (d : ℝ)) * ∑ i ∈ Finset.range pr.m, (∫ ω, (∫ b in (-R)..R,
        φ ((b - C) / Q) * dStar μ t L d n pr ω i b) ∂sampleLaw F)| ≤
        (2 * C ^ 2 + ∫ c in {c | R / 2 < |c|}, |V c|) / d := by
  dsimp only
  let C := (pr.q - deriv (slopeCost μ) t) * (d : ℝ)
  let H := (pr.m : ℝ) * L * dualSlopeCost μ (deriv (slopeCost μ) t)
  let A := groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) 0
  let A' := groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) d
  let B := groupValue L pr.m pr.q (pr.grp .B) (pr.price .B) 0
  let V (c : ℝ) := (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
  intro hC hA hA' hB hV
  let ψ (c : ℝ) := φ (c / Q)
  let ψlag (b : ℝ) := ψ (b - C)
  have hψ : Measurable ψ := hφ.comp (measurable_id.div_const Q)
  have hψlag : Measurable ψlag := hψ.comp (measurable_id.sub_const C)
  have hψb : ∀ c, |ψ c| ≤ 1 := fun c => hφb (c / Q)
  have hψlagb : ∀ b, |ψlag b| ≤ 1 := fun b => hψb (b - C)
  obtain ⟨hint, hsum⟩ := tel_sum_integral_on_window F P hP μ t L d n pr hR
    ψlag hψlag hψlagb (fun i hi => hcont i hi.le) hdom
  refine ⟨hint, ?_⟩
  let T := telSuffixField L 0 (-(d : ℤ))
  have hT : MeasurePreserving T P P := tel_measurePreserving_suffixField hP L 0 _
  let M (ω : Config 1) (b : ℝ) := min (A ω) (B ω + (b - C))
  let M' (ω : Config 1) (b : ℝ) := min (A' ω) (B ω + (b - C))
  let E (q : Config 1 × ℝ) :=
    (dispMin μ t L d pr q.1 pr.m q.2).toReal - C + H - M q.1 q.2
  have hcM (ω : Config 1) (c : ℝ) :
      min (A ω - H) (B ω - H + c) = min (A ω) (B ω + c) - H := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm (B ω), min_add_add_right, sub_eq_add_neg]
  have hEst : ∀ᵐ ω ∂P, ∀ b, 0 ≤ E (ω, b) ∧ E (ω, b) ≤ |C| ∧
      (|b - (A ω - B ω + C)| > |C| → E (ω, b) = 0) := by
    filter_upwards [harr, hcut, hlevel] with ω ha hc hl b
    have hlfin (J : Cls) : levelMin μ t L pr J ω ≠ ⊥ ∧ levelMin μ t L pr J ω ≠ ⊤ := by
      rw [hl J]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    have hh := tel_dispMin_terminal_error μ t L d pr hm ω ha hc hlfin (b - C)
    have hform : b - C + (pr.q - deriv (slopeCost μ) t) * (d : ℝ) = b := sub_add_cancel _ _
    simp only [hform, hl, EReal.toReal_coe] at hh
    let W := (dispMin μ t L d pr ω pr.m b).toReal - C -
      min (A ω - H) (B ω - H + (b - C))
    change 0 ≤ W ∧ W ≤ |C| ∧
      (|b - C - ((A ω - H) - (B ω - H))| > |C| → W = 0) at hh
    have hW : W = E (ω, b) := by
      dsimp only [W, E, M]
      rw [hcM]
      ring
    have hgap : b - C - ((A ω - H) - (B ω - H)) = b - (A ω - B ω + C) := by ring
    rwa [hW, hgap] at hh
  have hStart : ∀ᵐ ω ∂P, ∀ b, (dispMin μ t L d pr ω 0 b).toReal = M' ω b + (C - H) := by
    have h0 := hcont 0 (Nat.zero_le _)
    filter_upwards [h0, hT.quasiMeasurePreserving.ae h0, hlevel,
      hT.quasiMeasurePreserving.ae hlevel] with ω hω hω' hlevel hlevel' b
    have ht := tel_groupValue_suffix_zero hL pr .A (d : ℤ) ω
    rw [tel_dispMin_zero μ t hL d pr hgrp hsp ω b hω hω', hlevel .B, hlevel' .A,
      ht, ← EReal.coe_add, ← EReal.coe_add]
    change (min (((A' ω - H + C : ℝ) : EReal)) (((B ω - H + b : ℝ) : EReal))).toReal = _
    have hmin (u v : ℝ) : min (u : EReal) (v : EReal) = ((min u v : ℝ) : EReal) := by
      rcases le_total u v with h | h
      · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
      · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
    rw [hmin, EReal.toReal_coe]
    unfold M'
    rw [show A' ω - H + C = A' ω + (C - H) by ring,
      show B ω - H + b = (B ω + (b - C)) + (C - H) by ring, min_add_add_right]
  have hE : Measurable E := by
    have hAb := measurable_groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) 0
    have hBb := measurable_groupValue L pr.m pr.q (pr.grp .B) (pr.price .B) 0
    have hMb : Measurable (fun q : Config 1 × ℝ => M q.1 q.2) :=
      (hAb.comp measurable_fst).min ((hBb.comp measurable_fst).add (measurable_snd.sub_const C))
    exact (((tel_measurable_dispMin μ t L d pr pr.m).ereal_toReal.sub_const C).add_const H).sub hMb
  have hIe (b : ℝ) : Integrable (fun ω => E (ω, b)) P :=
    (integrable_const |C|).mono'
      (hE.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (hEst.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hω b).1]
        exact (hω b).2.1)
  have hEq (b : ℝ) :
      (∫ ω, (dispMin μ t L d pr ω pr.m b).toReal ∂P) -
        (∫ ω, (dispMin μ t L d pr ω 0 b).toReal ∂P) = V (b - C) + ∫ ω, E (ω, b) ∂P := by
    have hIM : Integrable (fun ω => M ω b) P := hA.inf (hB.add (integrable_const (b - C)))
    have hIM' : Integrable (fun ω => M' ω b) P := hA'.inf (hB.add (integrable_const (b - C)))
    have hEnd (ω : Config 1) : (dispMin μ t L d pr ω pr.m b).toReal =
        (M ω b + (C - H)) + E (ω, b) := by dsimp only [E]; ring
    have hIMC : Integrable (fun ω => M ω b + (C - H)) P :=
      hIM.add (integrable_const (C - H))
    simp_rw [hEnd]
    rw [integral_congr_ae (hStart.mono fun ω hω => hω b),
      integral_add hIMC (hIe b),
      integral_add hIM (integrable_const (C - H)),
      integral_add hIM' (integrable_const (C - H))]
    dsimp only [V, M, M']
    ring
  have htrunc := tel_integral_truncate_lag hR hC V ψ hV hψ hψb
  have hterminal := tel_integral_localized_error P hR ψlag hψlag hψlagb E
    hE (fun ω => A ω - B ω + C) hEst
  have hR' : -R ≤ R := by linarith only [hR]
  have hsplit :
      (∑ i ∈ Finset.range pr.m, ∫ ω, (∫ b in (-R)..R,
        ψlag b * dStar μ t L d n pr ω i b) ∂sampleLaw F) =
        (∫ b in (-R)..R, ψlag b * V (b - C)) +
        ∫ b in (-R)..R, ψlag b * ∫ ω, E (ω, b) ∂P := by
    rw [hsum]
    simp_rw [hEq, mul_add]
    simp only [intervalIntegral.integral_of_le hR']
    have hbase : Integrable (fun b => ψlag b * V (b - C)) volume := by
      have hh : Integrable (fun b => V (b - C)) volume := by
        change Integrable (V ∘ (fun b : ℝ => b - C)) volume
        simp_rw [sub_eq_add_neg]
        exact (measurePreserving_add_right (volume : Measure ℝ) (-C)).integrable_comp_of_integrable
          hV
      refine hh.norm.mono' ?_ (ae_of_all _ fun b => ?_)
      · exact hψlag.aestronglyMeasurable.mul hh.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψlagb b)
    exact integral_add hbase.integrableOn hterminal.1
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  change |responseFunctional P L pr.m d pr.q Q (pr.grp .A) (pr.grp .B) (pr.price .A) (pr.price .B)
    φ -
    1 / (d : ℝ) * (∑ i ∈ Finset.range pr.m, ∫ ω, (∫ b in (-R)..R,
      ψlag b * dStar μ t L d n pr ω i b) ∂sampleLaw F)| ≤
      (2 * C ^ 2 + ∫ c in {c | R / 2 < |c|}, |V c|) / (d : ℝ)
  rw [hsplit]
  change |(d : ℝ)⁻¹ * (∫ c, ψ c * V c) - 1 / (d : ℝ) *
    ((∫ b in (-R)..R, ψlag b * V (b - C)) + ∫ b in (-R)..R, ψlag b * ∫ ω, E (ω, b) ∂P)| ≤ _
  rw [one_div, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hdpos.le), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hdpos.le)
  rw [← sub_sub]
  exact (abs_sub _ _).trans (by linarith only [htrunc, hterminal.2])

end FPPCurvature
