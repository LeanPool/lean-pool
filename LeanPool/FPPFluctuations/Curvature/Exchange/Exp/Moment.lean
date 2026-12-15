/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.Count.Availability
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.Exp.MomentBound
import LeanPool.FPPFluctuations.Curvature.Exchange.Exp.Typical
import LeanPool.FPPFluctuations.Curvature.Exchange.Exp.Weight
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The exchange moment before the typical-set tail estimate (pl:5107–5131). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem exp_spaced_radius {J B : ℕ} {R : ℕ → ℕ}
    (hR : ∀ j, j + 1 < J → 2 ^ B * R (j + 1) ≤ R j)
    {i j : ℕ} (hij : i < j) (hj : j < J) : 2 ^ B * R j ≤ R i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := hR j hj
    by_cases h : i = j
    · exact h ▸ hstep
    · have hmono : R (j + 1) ≤ R j :=
        (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ B)).trans hstep
      exact (Nat.mul_le_mul_left _ hmono).trans (ih (by omega) (by omega))

private theorem exp_exists_base (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ∃ w₀ : ℝ, 1 < w₀ ∧ ∀ w : ℝ, 1 < w → w ≤ w₀ →
      ENNReal.ofReal (w - 1) * c ≤ 1 / 2 := by
  let d := c.toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hden : 0 < 2 * (d + 1) := by positivity
  refine ⟨1 + 1 / (2 * (d + 1)), by linarith [one_div_pos.mpr hden], ?_⟩
  intro w hw hw₀
  have hδ : (w - 1) * (2 * (d + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    linarith only [hw₀]
  have hprod : (w - 1) * d ≤ 1 / 2 := by
    nlinarith only [hδ, hw]
  rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hw.le)]
  calc
    ENNReal.ofReal ((w - 1) * d) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hprod
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- The pre-absorption exchange moment, conditional on the preservation and measurability inputs. -/
theorem exchange_moment_of_useful_of_inputs
    (h_change_preserve_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀),
    ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∀ η pstar : ℝ, 0 < η → 0 < pstar → ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∀ B : ℕ, (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
          19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19)
        (respShift μ k t) (respLayers (h₀ / 100) k), ∀ r ∈ markRadii h₀ k,
        ∀ᵐ z ∂pairLaw F, z ∈ TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
          h B pstar o ō (Test o ō) (T o ō) → z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε
          lam Z D h b B pstar o ō (r) (T o ō (r)) →
          ENNReal.ofReal pstar / 2 ≤ freshLaw {u |
            (T o ō r).toFun (z, u) ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o
              ō (r) ∧
            (∀ e : Bool, pairVector μ t k h₀ B₀ pr o ō e (sampleOf e ((T o ō r).toFun (z, u))) =
              pairVector μ t k h₀ B₀ pr o ō e (sampleOf e z)) ∧
            ∀ s ∈ markRadii h₀ k, 2 ^ B * r ≤ s →
              ((T o ō r).toFun (z, u) ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D
                h b B pstar o ō (s) (T o ō (s)) ↔ z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar
                ε Cε lam Z D h b B pstar o ō (s) (T o ō (s))) ∧
              ((T o ō r).toFun (z, u) ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b
                o ō (s) ↔ z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (s))})
    (h_measurable_siteX : ∀ (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
      (bL : ℝ) (o : Site),
      Measurable (fun ω : RSample => siteX μ t L d n pr bL ω o) ∧
        Measurable (fun ω : RSample => siteXabs μ t L d n pr bL ω o))
    (h_measurable_siteY : ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site),
      Measurable (fun ω : RSample => siteY μ t L d pr ω o))
    (h_xDefs_admissible_countable : ∀ cell : Finset ℤ,
      Countable {κ : OptionKind // κ.IsAdmissible cell})
    (h_measurableSet_intervalTest : ∀ (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (_hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
      →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (o ō : Site) {I : ℤ × ℤ} (_hI : I ∈ centerShells k) (r : ℕ),
      MeasurableSet (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r))
    (h_measurableSet_exchangeDecision : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (μ : PtNorm 1)
    (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h b : ℝ)
    (_hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
      →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (o ō : Site) (r : ℕ),
    MeasurableSet (exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō r))
    (h_measurableSet_exchangeOpportunity : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h b : ℝ)
    (B : ℕ) (pstar : ℝ)
    (_hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
      →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (o ō : Site) (r : ℕ) {S : Set (Bool × RCoord)} {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S CT),
    MeasurableSet (exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō r T))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∀ η pstar : ℝ, 0 < η → 0 < pstar → ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∀ B : ℕ, (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h →
    ∃ w₀ : ℝ, 1 < w₀ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
          19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
      ∀ (J : ℕ) (R : ℕ → ℕ), (∀ j < J, R j ∈ markRadii h₀ k) → (∀ j, j + 1 < J → 2 ^ B * R (j + 1)
        ≤ R j) →
      ∀ w : ℝ, 1 < w → w ≤ w₀ →
        exchangeMass F μ t k h₀ B₀ pr (fun o ō z => ENNReal.ofReal w ^ availBeforeSuccess J (fun j
          => exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (R j)) (fun j =>
          exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (R j) (T o ō
          (R j))) z) ≤
          2 * exchangeMass F μ t k h₀ B₀ pr (fun _ _ _ => 1) +
            2 * ENNReal.ofReal w ^ J * exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t
              k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o
              ō))ᶜ.indicator 1) := by
  classical
  intro c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h hc₁ huStar hε hCε hlam hZ hCpl hBpl hD₁
    hD₀ hD hξ hξ' hb hb' hh hh' hdyadic η pstar hη hpstar CT hCT B hB
  let p := ENNReal.ofReal pstar / 2
  have hp : p ≠ 0 := by
    dsimp only [p]
    rw [ENNReal.div_eq_inv_mul]
    exact mul_ne_zero (by simp) (ne_of_gt (ENNReal.ofReal_pos.mpr hpstar))
  obtain ⟨w₀, hw₀, hwbound⟩ := exp_exists_base (CT / p) (ENNReal.div_ne_top hCT hp)
  obtain ⟨k₀, hpreserve⟩ :=
    h_change_preserve_of_useful F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB₀ c₁ uStar ε Cε lam Z Cpl Bpl
      D₁ D₀ D ξ ξ' b h hc₁ huStar hε hCε hlam hZ hCpl hBpl hD₁ hD₀ hD hξ hξ' hb hb' hh hh'
      hdyadic η pstar hη hpstar CT hCT B hB
  refine ⟨w₀, hw₀, k₀, ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero Test T E Sstar hmatch
    J R hmark hR w hw hwle
  have hpres := hpreserve k hk t ht x hx pr hq hm hm' hgrp hsize hsep hprice hzero Test T E Sstar
    hmatch
  have hZmeas (a b : ℤ) (_hab : a < b)
      (_hlen : ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) (l : ℝ) :
      Measurable (intervalZ μ t l (k ^ 19) a b c₁ uStar ε Cε) :=
    measurable_intervalZ μ t l (k ^ 19) a b c₁ uStar ε Cε
  let G (o ō : Site) j := exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (R j)
  let L (o ō : Site) j :=
    exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (R j) (T o ō (R j))
  let U (o ō : Site) :=
    TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō)
      (T o ō)
  let W (o ō : Site) (z : PairSample) :=
    pairWeight μ t k h₀ B₀ pr false o (sampleOf false z) *
      pairWeight μ t k h₀ B₀ pr true ō (sampleOf true z)
  unfold exchangeMass pairMass
  simp only [mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o ho => Finset.sum_le_sum fun ō hŌ => ?_
  have hG (j : ℕ) (_hj : j < J) : MeasurableSet (G o ō j) :=
    h_measurableSet_exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b hZmeas o ō (R j)
  have hL (j : ℕ) (_hj : j < J) : MeasurableSet (L o ō j) :=
    h_measurableSet_exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar hZmeas o
      ō
      (R j) (T o ō (R j))
  have hUmeas : MeasurableSet (U o ō) :=
    measurableSet_typicalSet_of_inputs h_xDefs_admissible_countable h_measurableSet_intervalTest
      F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o ō)
      (fun r hr => (hmatch o ho ō hŌ r hr).1)
  have hW (e : Bool) (s : Site) := measurable_pairWeight_of_inputs h_measurable_siteX
    h_measurable_siteY
    μ t k h₀ B₀ pr e s
  have hWmeas : Measurable (W o ō) :=
    ((hW false o).comp (measurable_sampleOf false)).mul ((hW true ō).comp (measurable_sampleOf
      true))
  let : IsProbabilityMeasure (pairLaw F) := by
    unfold pairLaw
    infer_instance
  have hindicator (z : PairSample) : W o ō z * (U o ō)ᶜ.indicator 1 z =
      (U o ō)ᶜ.indicator (W o ō) z := by
    by_cases hz : z ∈ (U o ō)ᶜ
    · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  change (∫⁻ z, W o ō z * ENNReal.ofReal w ^ availBeforeSuccess J (G o ō) (L o ō) z ∂pairLaw F) ≤
    2 * (∫⁻ z, W o ō z ∂pairLaw F) +
      2 * ENNReal.ofReal w ^ J * ∫⁻ z, W o ō z * (U o ō)ᶜ.indicator 1 z ∂pairLaw F
  simp_rw [hindicator]
  rw [lintegral_indicator hUmeas.compl]
  refine exp_weighted_moment_le (ν := pairLaw F) (ρ := freshLaw)
    J (G o ō) (L o ō) (U o ō) (W o ō) hG hL hUmeas hWmeas hp
    (fun j => (T o ō (R j)).toFun) (fun j _ => (T o ō (R j)).measurable_toFun)
    (fun j _ => (T o ō (R j)).map_le) ?_ hw (hwbound w hw hwle)
  intro j hj
  filter_upwards [hpres o ho ō hŌ (R j) (hmark j hj)] with z hz hzU hzL
  refine (hz hzU hzL).trans (measure_mono ?_)
  intro u hu
  refine ⟨hu.1, ?_, fun i hi => hu.2.2 (R i) (hmark i (hi.trans hj))
    (exp_spaced_radius hR hi hj)⟩
  have hweight (e : Bool) :
      pairWeight μ t k h₀ B₀ pr e (pairSite o ō e) (sampleOf e ((T o ō (R j)).toFun (z, u))) =
        pairWeight μ t k h₀ B₀ pr e (pairSite o ō e) (sampleOf e z) :=
    congrArg (fun v : ℝ × ℝ × ℝ × ℝ => ENNReal.ofReal v.2.2.2) (hu.2.1 e)
  change W o ō ((T o ō (R j)).toFun (z, u)) = W o ō z
  exact congrArg₂ (· * ·) (hweight false) (hweight true)

end FPPCurvature
