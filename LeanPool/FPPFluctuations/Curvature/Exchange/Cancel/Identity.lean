/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Exchange.Invol.FirstSuccess
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.Cancel.Estimates
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.EventMeasurable
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Selection
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exchange estimate from first-success cancellation and the weighted failure bound
(pl:3533–3537, 5143–5166). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem cancel_sum_pair_integrals_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (A : ι → RSample → ℝ) (B : κ → RSample → ℝ) {C : ℝ}
    (hA : ∀ o ∈ S, Integrable (A o) (sampleLaw F))
    (hB : ∀ p ∈ T, Integrable (B p) (sampleLaw F))
    (hB₀ : ∀ p ω, 0 ≤ B p ω) (hC : 0 ≤ C)
    (hAt : (∑ o ∈ S, ∫ ω, A o ω ∂sampleLaw F) ≤ C)
    (hBt : (∑ p ∈ T, ∫ ω, B p ω ∂sampleLaw F) ≤ C) :
    (∑ o ∈ S, ∑ p ∈ T, ∫ z, A o (sampleOf false z) * B p (sampleOf true z) ∂pairLaw F) ≤
      C * C := by
  have he :
      (∑ o ∈ S, ∑ p ∈ T, ∫ z, A o (sampleOf false z) * B p (sampleOf true z) ∂pairLaw F) =
        (∑ o ∈ S, ∫ ω, A o ω ∂sampleLaw F) * (∑ p ∈ T, ∫ ω, B p ω ∂sampleLaw F) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro o ho
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => cancel_integral_pair F (hA o ho) (hB p hp)
  rw [he]
  exact mul_le_mul hAt hBt (Finset.sum_nonneg fun p _ => integral_nonneg (hB₀ p)) hC

private theorem cancel_sum_triangle_bound {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f g e : ι → κ → ℝ) {a G E : ℝ} (ha : 0 ≤ a)
    (hf : ∀ o ∈ S, ∀ p ∈ T, |f o p| ≤ a * g o p + e o p)
    (hg : (∑ o ∈ S, ∑ p ∈ T, g o p) ≤ G) (he : (∑ o ∈ S, ∑ p ∈ T, e o p) ≤ E) :
    |∑ o ∈ S, ∑ p ∈ T, f o p| ≤ a * G + E := calc
  _ ≤ ∑ o ∈ S, ∑ p ∈ T, |f o p| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
      Finset.abs_sum_le_sum_abs _ _)
  _ ≤ ∑ o ∈ S, ∑ p ∈ T, (a * g o p + e o p) :=
    Finset.sum_le_sum fun o ho => Finset.sum_le_sum fun p hp => hf o ho p hp
  _ = a * (∑ o ∈ S, ∑ p ∈ T, g o p) + ∑ o ∈ S, ∑ p ∈ T, e o p := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hg ha) he

private theorem cancel_sum_failure_integrals (F : Measure ℝ≥0)
    {ι κ : Type*} (S : Finset ι) (T : Finset κ) (A : ι → RSample → ℝ) (B : κ → RSample → ℝ)
    (Bad : ι → κ → Set PairSample) {C : ℝ} (hC₀ : 0 ≤ C)
    (hBad : ∀ o ∈ S, ∀ p ∈ T, MeasurableSet (Bad o p))
    (hI : ∀ o ∈ S, ∀ p ∈ T,
      Integrable (fun z => A o (sampleOf false z) * B p (sampleOf true z)) (pairLaw F))
    (hA : ∀ o ω, 0 ≤ A o ω) (hB : ∀ p ω, 0 ≤ B p ω)
    (hC : (∑ o ∈ S, ∑ p ∈ T, ∫⁻ z,
      ENNReal.ofReal (A o (sampleOf false z)) * ENNReal.ofReal (B p (sampleOf true z)) *
        (Bad o p).indicator 1 z ∂pairLaw F) ≤ ENNReal.ofReal C) :
    (∑ o ∈ S, ∑ p ∈ T, ∫ z in Bad o p, A o (sampleOf false z) * B p (sampleOf true z)
      ∂pairLaw F) ≤ C := by
  have h₀ o p z : 0 ≤ A o (sampleOf false z) * B p (sampleOf true z) :=
    mul_nonneg (hA _ _) (hB _ _)
  have hnn o p : 0 ≤ ∫ z in Bad o p, A o (sampleOf false z) * B p (sampleOf true z)
      ∂pairLaw F := integral_nonneg (h₀ o p)
  apply (ENNReal.ofReal_le_ofReal_iff hC₀).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun o _ => Finset.sum_nonneg fun p _ => hnn o p)]
  refine le_trans (le_of_eq ?_) hC
  apply Finset.sum_congr rfl
  intro o ho
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn o p)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [cancel_ofReal_failure_integral (hBad o ho p hp) (hI o ho p hp) (h₀ o p)]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_mul (hA _ _)]

private abbrev CancelScaleGrowth : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

private abbrev CancelSiteXMeasurability : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ) (o :
      Site),
      Measurable (fun ω : RSample => siteX μ t L d n pr bL ω o) ∧
        Measurable (fun ω : RSample => siteXabs μ t L d n pr bL ω o)

private abbrev CancelSiteYMeasurability : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site),
      Measurable (fun ω : RSample => siteY μ t L d pr ω o)

private abbrev CancelMassBound : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
          |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
            B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20)
              (k ^ 19)) ω o ∂sampleLaw F ≤
          C * ((k : ℝ) ^ 20) ^ ε

private abbrev CancelListSelection : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ →
      ∃ B₀bar : ℝ, 0 < B₀bar ∧ ∀ B₀ : ℝ, B₀bar ≤ B₀ →
      ∃ Z : ℝ, 1 ≤ Z ∧ ∃ Cpl Bpl D₁ : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ 1 ≤ D₁ ∧
      ∀ D₀ D : ℝ, D₁ ≤ D₀ → D₀ + 2 ≤ D → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 / 4 →
      ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ 1 ∧ ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 →
        (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
      ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
      ∀ B : ℕ, B₁ ≤ B →
      ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ (Test : Site → Site → ℕ → Set PairSample)
          (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
            (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t)
              o))
              (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
          (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
          (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k
            ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
            ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
              ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
        ∃ s : Fin (listLength h₀ k B) → Fin B,
          exchangeMass F μ t k h₀ B₀ pr (fun o ō => {z | firstSuccess (listLength h₀ k B) (fun j =>
            exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (pickedRadius h₀ k B s
            j)) z = listLength h₀ k B}.indicator 1) ≤
            ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c₄))

private abbrev CancelDecisionSwap : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
      (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
      0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
      0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
      ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
      ∀ r ∈ markRadii h₀ k,
        (∀ᵐ z ∂pairLaw F, regionSwap (swapRegion μ t k D o r) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) ↔
          z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r)) ∧
        (∀ l ∈ markRadii h₀ k, (l : ℝ) ≤ h * r → ∀ᵐ z ∂pairLaw F,
          regionSwap (swapRegion μ t k D o l) (siteShift (k ^ 19) (respShift μ k t) o ō) z ∈
              exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) ↔
            z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r)) ∧
        ∀ᵐ z ∂pairLaw F, z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) →
          pairVector μ t k h₀ B₀ pr o ō false (sampleOf false (regionSwap (swapRegion μ t k D o r)
            (siteShift (k ^ 19) (respShift μ k t) o ō) z)) =
              pairVector μ t k h₀ B₀ pr o ō true (sampleOf true z) ∧
          pairVector μ t k h₀ B₀ pr o ō true (sampleOf true (regionSwap (swapRegion μ t k D o r)
            (siteShift (k ^ 19) (respShift μ k t) o ō) z)) =
              pairVector μ t k h₀ B₀ pr o ō false (sampleOf false z) ∧
          |levelGap μ t (k ^ 19) pr (primaryField (sampleOf false (regionSwap (swapRegion μ t k D o
            r) (siteShift (k ^ 19) (respShift μ k t) o ō) z))) -
              levelGap μ t (k ^ 19) pr (primaryField (sampleOf false z))| ≤ 4 * scaleR μ r t

private abbrev CancelMatchingChanges : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ B₀ : ℝ, 0 < B₀ → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
      ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∃ D₀ D : ℝ, D₁ ≤ D₀ ∧ D₀ + 2 ≤ D ∧ 2 * D₁ + 2 < D ∧
      ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ b : ℝ, 0 < b ∧ b < 1 / 4 ∧
      ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ j₀ : ℕ, 4 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∀ η : ℝ, 0 < η → ∃ (pstar : ℝ) (CT : ℝ≥0∞) (k₀ : ℕ), 0 < pstar ∧ CT ≠ ⊤ ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∃ Sstar : ℝ,
      ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
      ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
        ∃ (Test : Set PairSample)
          (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
            (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t)
              o))
              (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
          (E : Set (PairSample × Fresh)),
          IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
            ((2 : ℝ)⁻¹ ^ j) η pstar CT Sstar r o ō Test T E

private abbrev CancelIdentityEstimate (F : Measure ℝ≥0) (μ : PtNorm 1) : Prop :=
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∑ o' ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
        ∫ x, φ (levelGap μ t (k ^ 19) pr (primaryField (sampleOf false x)) / scaleR μ ((k : ℝ) ^
          20) t) *
          (siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
            (sampleOf false x) o *
              siteY μ t (k ^ 19) (respShift μ k t) (refProblem μ t (h₀ / 100) k) (sampleOf true x)
                o' -
            siteY μ t (k ^ 19) (respShift μ k t) pr (sampleOf false x) o *
              siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) (refProblem μ t (h₀ / 100) k)
                (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (sampleOf true x) o') ∂pairLaw F| ≤
        C * ((k : ℝ) ^ 20) ^ (-c₂)

private theorem cancel_identity_of_inputs
    (h_scaleR_growth : CancelScaleGrowth)
    (h_measurable_siteX : CancelSiteXMeasurability) (h_measurable_siteY : CancelSiteYMeasurability)
    (h_mass_bound_of_useful : CancelMassBound) (h_exists_list_none_of_useful : CancelListSelection)
    (h_exchangeDecision_swap_of_useful : CancelDecisionSwap)
    (h_matchChange_exists_of_useful : CancelMatchingChanges)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CancelIdentityEstimate F μ := by
  classical
  let : IsProbabilityMeasure (pairLaw F) := by unfold pairLaw; infer_instance
  obtain ⟨c, hc, growth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨c₁, uStar, hc₁, huStar, huStar', εN, hεN, _, getN⟩ :=
    h_exists_list_none_of_useful F hU P hP μ hμ
  obtain ⟨εY, hεY, getY⟩ := h_matchChange_exists_of_useful F hU P hP μ hμ
    c₁ uStar hc₁ huStar huStar'
  let ε := min εN εY / 2
  have hε : 0 < ε := div_pos (lt_min hεN hεY) (by norm_num)
  have hε' : ε < min εN εY := by dsimp [ε]; linarith only [lt_min hεN hεY]
  obtain ⟨Cε, hCε, getN⟩ := getN ε hε (hε'.trans_le (min_le_left ..))
  obtain ⟨lamN, hlamN, getN⟩ := getN Cε le_rfl
  obtain ⟨lamY, hlamY, getY⟩ := getY ε hε (hε'.trans_le (min_le_right ..)) Cε hCε
  let lam := min lamN lamY
  have hlam : 0 < lam := lt_min hlamN hlamY
  obtain ⟨hN, hhN, _, getN⟩ := getN lam hlam (min_le_left ..)
  obtain ⟨hM, hhM, getM⟩ := h_mass_bound_of_useful F hU P hP μ hμ
  let h₁ := min hN (min hM (1 / 10000))
  refine ⟨h₁, lt_min hhN (lt_min hhM (by norm_num)), fun h₀ hh₀ hh₀' => ?_⟩
  have hh₀M := hh₀'.trans_le ((min_le_right hN _).trans (min_le_left hM _))
  have hh₀small := hh₀'.trans_le ((min_le_right hN _).trans (min_le_right hM _))
  obtain ⟨BN, _, getN⟩ := getN h₀ hh₀ (hh₀'.trans_le (min_le_left ..))
  obtain ⟨BM, getM⟩ := getM h₀ hh₀ hh₀M
  refine ⟨max BN (max BM 1), fun B₀ hB₀ => ?_⟩
  have hB₀pos : 0 < B₀ := zero_lt_one.trans_le
    ((le_max_right BM 1).trans ((le_max_right BN _).trans hB₀))
  obtain ⟨Z, hZ, Cpl, Bpl, D₁, hCpl, hBpl, hD₁, getN⟩ :=
    getN B₀ ((le_max_left BN _).trans hB₀)
  obtain ⟨D₀, D, hD₀, hD, _, getY⟩ :=
    getY lam hlam (min_le_right ..) h₀ hh₀ hh₀small B₀ hB₀pos Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  obtain ⟨ξ, hξ, hξ₁, getN⟩ := getN D₀ D hD₀ hD
  obtain ⟨b, hb, hb', getY⟩ := getY ξ hξ hξ₁
  obtain ⟨ξ', hξ', hξ'₁, hbar, hhbar, getN⟩ := getN b hb hb'
  obtain ⟨j₀, _, getY⟩ := getY ξ' hξ' hξ'₁
  obtain ⟨j, hj, hj'⟩ := cancel_exists_dyadic (min hbar (1 / 16)) (lt_min hhbar (by norm_num)) j₀
  let h : ℝ := (2 : ℝ)⁻¹ ^ j
  have hh : 0 < h := by dsimp [h]; positivity
  have hh' : h < 1 / 16 := hj'.trans_le (min_le_right ..)
  obtain ⟨η, hη, getN⟩ := getN h hh (hj'.le.trans (min_le_left ..)) hh' ⟨j, rfl⟩
  obtain ⟨pstar, CT, kY, hpstar, hCT, getY⟩ := getY j hj η hη
  -- The change families include out-of-range indices, where the identity needs density bound one.
  have hCT' : max CT 1 ≠ ⊤ := ne_of_lt (max_lt (lt_top_iff_ne_top.mpr hCT) ENNReal.one_lt_top)
  obtain ⟨Bmin, hBmin, getN⟩ := getN pstar (max CT 1) hpstar hCT'
  let B := max Bmin (j + 1)
  have hBminB : Bmin ≤ B := le_max_left ..
  have hB : (2 : ℝ)⁻¹ ^ B ≤ h := pow_le_pow_of_le_one
    (by norm_num) (by norm_num) ((Nat.le_succ j).trans (le_max_right ..))
  let : NeZero B := ⟨by omega⟩
  obtain ⟨c₄, C₄, hc₄, hC₄, kN, getN⟩ := getN B hBminB
  obtain ⟨kV, getV⟩ := h_exchangeDecision_swap_of_useful F hU P hP μ hμ h₀ hh₀ hh₀small B₀ hB₀pos
    c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h hc₁ huStar hε hCε hlam hZ hCpl hBpl
    hD₁ hD₀ hD hξ hξ' hb hb' hh hh'
  let β := min (h₀ / 80) c₄ / 2
  have hβ : 0 < β := div_pos (lt_min (by positivity) hc₄) (by norm_num)
  obtain ⟨CM, hCM, kM, getM⟩ := getM B₀ ((le_max_left BM 1).trans ((le_max_right BN _).trans hB₀))
    (β / 2) (by positivity)
  have hnTop : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
    (tendsto_pow_atTop (n := 20) (by decide)).comp tendsto_natCast_atTop_atTop
  obtain ⟨ka, hka⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (show 0 < h₀ / 20000 by positivity)).comp hnTop) 2
  obtain ⟨kw, hkw⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnTop) (2 / c)
  refine ⟨β, 2 * c⁻¹ * CM ^ 2 + C₄, hβ, by positivity,
    max 1 (max kN (max kY (max kV (max kM (max ka kw))))), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hne hwin hsep hp hz φ hφ₁ hφ
  simp only [max_le_iff] at hk
  obtain ⟨hk₁, hkN, hkY, hkV, hkM, hka', hkw'⟩ := hk
  let n : ℝ := (k : ℝ) ^ 20
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let Q := scaleR μ n t
  let bL := lagWindow μ t B₀ (k ^ 20) L
  let ref := refProblem μ t (h₀ / 100) k
  let O := siteSet h₀ (k ^ 20) L d pr.m
  let O' := siteSet h₀ (k ^ 20) L d (respLayers (h₀ / 100) k)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hn : 1 ≤ n := one_le_pow₀ hkR
  have hL : 1 ≤ (L : ℝ) := by
    simpa only [L, Nat.cast_pow] using (one_le_pow₀ (n := 19) hkR)
  have hLn : (L : ℝ) ≤ n := by
    simpa only [L, n, Nat.cast_pow] using pow_le_pow_right₀ hkR (by decide : 19 ≤ (20 : ℕ))
  have hQ₂ : 2 ≤ Q := by
    have hw := hkw k hkw'
    rw [div_le_iff₀ hc, mul_comm] at hw
    exact hw.trans (growth t ht _ _ hL hLn).2.2
  have hQ : 0 < Q := by linarith only [hQ₂]
  have hbL : 0 ≤ bL := by
    unfold bL lagWindow
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by simpa only [Nat.cast_pow] using hn)) _)
      ((by positivity : 0 ≤ c * (L : ℝ) ^ (1 / 4 : ℝ)).trans (growth t ht _ _ hL le_rfl).2.2)
  have hW : 2 ≤ scaleW μ n t := by
    change 2 ≤ Q ^ 2
    nlinarith only [hQ₂, sq_nonneg (Q - 2)]
  obtain ⟨hrq, hrm, hrm', hrne, hrwin, hrsep, hrp, hrz⟩ :=
    cancel_ref_data μ t h₀ k hk₁ (hka k hka') hW
  obtain ⟨hInt, hTotal⟩ := getM k hkM t ht x hx pr hq hm hm' hne hwin hsep hp hz
  obtain ⟨hInt', hTotal'⟩ := getM k hkM t ht 0 (by norm_num) ref hrq hrm hrm' hrne hrwin hrsep hrp
    hrz
  obtain ⟨Test, T, E, Sstar, hMatch⟩ :=
    cancel_choose_changes F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h η pstar CT
      (fun r hr => by
        obtain ⟨S, hS⟩ := getY k hkY t ht r hr
        exact ⟨S, hS x hx pr hq hm hm' hne hwin hsep hp hz⟩)
  obtain ⟨s, hs⟩ := getN k hkN t ht x hx pr hq hm hm' hne hwin hsep hp hz Test T E Sstar hMatch
  let J := listLength h₀ k B
  let R := pickedRadius h₀ k B s
  let G o ō j := exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (R j)
  let σ o ō j := regionSwap (swapRegion μ t k D o (R j)) (siteShift L d o ō)
  let Bad o ō := {z | firstSuccess J (G o ō) z = J}
  let A o ω := siteLambda μ t L d (k ^ 20) pr bL ω o
  let A' o ω := siteLambda μ t L d (k ^ 20) ref bL ω o
  let W o ō z := A o (sampleOf false z) * A' ō (sampleOf true z)
  let Δ z := levelGap μ t L pr (primaryField (sampleOf false z))
  let g z := φ (Δ z / Q)
  let δ := 4 * c⁻¹ * n ^ (-(h₀ / 80))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hAsm (p : LayerProblem) (o : Site) (ω : RSample) :
      0 ≤ siteLambda μ t L d (k ^ 20) p bL ω o := by
    unfold siteLambda
    exact add_nonneg ((abs_nonneg _).trans (cancel_abs_siteX_le_siteXabs μ t L d _ p bL hbL ω o))
      (cancel_siteY_nonneg μ t L d p ω o)
  have hWI o (ho : o ∈ O) ō (hō : ō ∈ O') : Integrable (W o ō) (pairLaw F) :=
    cancel_pair_integrable F (hInt o ho) (hInt' ō hō)
  have hg : Measurable g := by
    have hd : Measurable (levelGap μ t L pr) :=
      (measurable_levelMin μ t L pr .A).ereal_toReal.sub
        (measurable_levelMin μ t L pr .B).ereal_toReal
    exact hφ.continuous.measurable.comp
      (((hd.comp measurable_primaryField).comp (measurable_sampleOf false)).div_const Q)
  have hG o ō j : MeasurableSet (G o ō j) :=
    measurableSet_exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b
      (fun a b _ _ h => measurable_intervalZ μ t h L a b c₁ uStar ε Cε) o ō (R j)
  have hmem : ∀ j < J, R j ∈ markRadii h₀ k := (pickedRadius_spec h₀ k B s).1
  have hspace := cancel_radius_le_mul (pickedRadius_spec h₀ k B s).2 hB
  have hratio j (hj : j < J) : scaleR μ (R j) t / Q ≤ c⁻¹ * n ^ (-(h₀ / 80)) := by
    obtain ⟨i, _, he, _, hupper⟩ := (mem_markRadii_iff h₀ k (R j)).mp (hmem j hj)
    have hR : 1 ≤ (R j : ℝ) := by
      rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hkR)
    exact (cancel_scale_ratio μ t n (R j) h₀ c hn hR hh₀ hc hupper (growth t ht)).2
  have hpair o (ho : o ∈ O) ō (hō : ō ∈ O') :
      |∫ z, g z * pairZ μ t k h₀ B₀ pr o ō z ∂pairLaw F| ≤
        (δ / 2) * (∫ z, W o ō z ∂pairLaw F) + ∫ z in Bad o ō, W o ō z ∂pairLaw F := by
    have hvec j (hj : j < J) :=
      getV k hkV t ht x hx pr hq hm hm' hne hwin hsep hp hz o ho ō hō (R j) (hmem j hj)
    have hZm : Measurable (pairZ μ t k h₀ B₀ pr o ō) := by
      exact (((h_measurable_siteX μ t L d _ pr bL o).1.comp (measurable_sampleOf false)).mul
          ((h_measurable_siteY μ t L d ref ō).comp (measurable_sampleOf true))).sub
        (((h_measurable_siteY μ t L d pr o).comp (measurable_sampleOf false)).mul
          ((h_measurable_siteX μ t L d _ ref bL ō).1.comp (measurable_sampleOf true)))
    have hZW z : |pairZ μ t k h₀ B₀ pr o ō z| ≤ W o ō z :=
      cancel_abs_cross_le
        (cancel_abs_siteX_le_siteXabs μ t L d _ pr bL hbL _ o)
        (cancel_abs_siteX_le_siteXabs μ t L d _ ref bL hbL _ ō)
        (cancel_siteY_nonneg μ t L d pr _ o) (cancel_siteY_nonneg μ t L d ref _ ō)
    refine cancel_firstSuccess_integral (J := J) (G := G o ō) (σ := σ o ō)
      (fun j _ => measurePreserving_regionSwap F _ _)
      (fun j _ => ae_of_all _ (regionSwap_regionSwap _ _)) (fun j _ => hG o ō j)
      (fun j hj => (hvec j hj).1)
      (fun i j hij hj => (hvec i (hij.trans hj)).2.1 (R j) (hmem j hj) (hspace i j hij hj))
      hZm (hWI o ho ō hō) hg (fun z => hφ₁ _) hZW ?_ hδ ?_
    · intro j hj
      filter_upwards [(hvec j hj).2.2] with z hvecz hz
      exact cancel_pairZ_flip μ t k h₀ B₀ pr o ō z (σ o ō j z) (hvecz hz).1 (hvecz hz).2.1
    · intro j hj
      filter_upwards [(hvec j hj).2.2] with z hvecz hz
      simpa only [δ, mul_assoc] using cancel_test_difference hφ hQ (hvecz hz).2.2 (hratio j hj)
  have hFailure := cancel_sum_failure_integrals F O O' A A' Bad
    (by positivity : 0 ≤ C₄ * n ^ (-c₄))
    (fun o ho p hp => measurableSet_firstSuccess_eq (fun j _ => hG o p j) J)
    hWI (hAsm pr) (hAsm ref)
    (by simpa only [exchangeMass, pairMass, O, O', n, Bad, J, G, R, A, A', ref, L, d, bL,
      pairWeight, pairProblem, Bool.false_eq_true, ite_false, ite_true]
      using hs)
  have hProd := cancel_sum_pair_integrals_le F O O' A A' hInt hInt' (hAsm ref)
    (by positivity : 0 ≤ CM * n ^ (β / 2)) hTotal hTotal'
  change |∑ o ∈ O, ∑ ō ∈ O', ∫ z, g z * pairZ μ t k h₀ B₀ pr o ō z ∂pairLaw F| ≤ _
  exact (cancel_sum_triangle_bound O O' (fun o ō =>
    ∫ z, g z * pairZ μ t k h₀ B₀ pr o ō z ∂pairLaw F)
    (fun o ō => ∫ z, W o ō z ∂pairLaw F)
    (fun o ō => ∫ z in Bad o ō, W o ō z ∂pairLaw F)
    (by positivity : 0 ≤ δ / 2) hpair hProd hFailure).trans
      (cancel_pow_budget hn hc₄ hc hCM hC₄)

/-- The exchange contract (pl:3533–3537), conditional on the published inputs. -/
theorem exchange_identity_of_useful_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_measurable_siteX : ∀ (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ) (o :
      Site),
      Measurable (fun ω : RSample => siteX μ t L d n pr bL ω o) ∧
        Measurable (fun ω : RSample => siteXabs μ t L d n pr bL ω o))
    (h_measurable_siteY : ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site),
      Measurable (fun ω : RSample => siteY μ t L d pr ω o))
    (h_mass_bound_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
          |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
            B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20)
              (k ^ 19)) ω o ∂sampleLaw F ≤
          C * ((k : ℝ) ^ 20) ^ ε)
    (h_exists_list_none_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ →
      ∃ B₀bar : ℝ, 0 < B₀bar ∧ ∀ B₀ : ℝ, B₀bar ≤ B₀ →
      ∃ Z : ℝ, 1 ≤ Z ∧ ∃ Cpl Bpl D₁ : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ 1 ≤ D₁ ∧
      ∀ D₀ D : ℝ, D₁ ≤ D₀ → D₀ + 2 ≤ D → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 / 4 →
      ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ 1 ∧ ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 →
        (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
      ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
      ∀ B : ℕ, B₁ ≤ B →
      ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ (Test : Site → Site → ℕ → Set PairSample)
          (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
            (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t)
              o))
              (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
          (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
          (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k
            ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
            ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
              ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
        ∃ s : Fin (listLength h₀ k B) → Fin B,
          exchangeMass F μ t k h₀ B₀ pr (fun o ō => {z | firstSuccess (listLength h₀ k B) (fun j =>
            exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (pickedRadius h₀ k B s
            j)) z = listLength h₀ k B}.indicator 1) ≤
            ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c₄)))
    (h_exchangeDecision_swap_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
      (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
      0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
      0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
      ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
      ∀ r ∈ markRadii h₀ k,
        (∀ᵐ z ∂pairLaw F, regionSwap (swapRegion μ t k D o r) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) ↔
          z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r)) ∧
        (∀ l ∈ markRadii h₀ k, (l : ℝ) ≤ h * r → ∀ᵐ z ∂pairLaw F,
          regionSwap (swapRegion μ t k D o l) (siteShift (k ^ 19) (respShift μ k t) o ō) z ∈
              exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) ↔
            z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r)) ∧
        ∀ᵐ z ∂pairLaw F, z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) →
          pairVector μ t k h₀ B₀ pr o ō false (sampleOf false (regionSwap (swapRegion μ t k D o r)
            (siteShift (k ^ 19) (respShift μ k t) o ō) z)) =
              pairVector μ t k h₀ B₀ pr o ō true (sampleOf true z) ∧
          pairVector μ t k h₀ B₀ pr o ō true (sampleOf true (regionSwap (swapRegion μ t k D o r)
            (siteShift (k ^ 19) (respShift μ k t) o ō) z)) =
              pairVector μ t k h₀ B₀ pr o ō false (sampleOf false z) ∧
          |levelGap μ t (k ^ 19) pr (primaryField (sampleOf false (regionSwap (swapRegion μ t k D o
            r) (siteShift (k ^ 19) (respShift μ k t) o ō) z))) -
              levelGap μ t (k ^ 19) pr (primaryField (sampleOf false z))| ≤ 4 * scaleR μ r t)
    (h_matchChange_exists_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ B₀ : ℝ, 0 < B₀ → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
      ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∃ D₀ D : ℝ, D₁ ≤ D₀ ∧ D₀ + 2 ≤ D ∧ 2 * D₁ + 2 < D ∧
      ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ b : ℝ, 0 < b ∧ b < 1 / 4 ∧
      ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ j₀ : ℕ, 4 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∀ η : ℝ, 0 < η → ∃ (pstar : ℝ) (CT : ℝ≥0∞) (k₀ : ℕ), 0 < pstar ∧ CT ≠ ⊤ ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∃ Sstar : ℝ,
      ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20)
          t) →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
      ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
        ∃ (Test : Set PairSample)
          (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
            (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t)
              o))
              (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
          (E : Set (PairSample × Fresh)),
          IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
            ((2 : ℝ)⁻¹ ^ j) η pstar CT Sstar r o ō Test T E)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∑ o' ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
        ∫ x, φ (levelGap μ t (k ^ 19) pr (primaryField (sampleOf false x)) / scaleR μ ((k : ℝ) ^
          20) t) *
          (siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
            (sampleOf false x) o *
              siteY μ t (k ^ 19) (respShift μ k t) (refProblem μ t (h₀ / 100) k) (sampleOf true x)
                o' -
            siteY μ t (k ^ 19) (respShift μ k t) pr (sampleOf false x) o *
              siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) (refProblem μ t (h₀ / 100) k)
                (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (sampleOf true x) o') ∂pairLaw F| ≤
        C * ((k : ℝ) ^ 20) ^ (-c₂) := by
  exact cancel_identity_of_inputs h_scaleR_growth h_measurable_siteX h_measurable_siteY
    h_mass_bound_of_useful h_exists_list_none_of_useful h_exchangeDecision_swap_of_useful
    h_matchChange_exists_of_useful F hU P hP μ hμ

end FPPCurvature
