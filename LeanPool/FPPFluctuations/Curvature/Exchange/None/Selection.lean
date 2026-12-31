/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Exchange.Count.Availability
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.None.BlockSelection
import LeanPool.FPPFluctuations.Curvature.Exchange.None.WeightedMass
import LeanPool.FPPFluctuations.Curvature.Exchange.List.Average
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Selection
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.EventMeasurable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Block selection with discounted exchange moments (pl:5132–5142). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem none_exponential_discount {w₀ cU u : ℝ}
    (hw₀ : 1 < w₀) (hcU : 0 < cU) (hu : 0 < u) :
    let a := min (Real.log w₀) (cU / (2 * u))
    0 < a ∧ a * u ≤ cU / 2 ∧ 1 < Real.exp a ∧ Real.exp a ≤ w₀ := by
  intro a
  have ha : 0 < a := lt_min (Real.log_pos hw₀) (by positivity)
  have hau : a * u ≤ cU / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * u by positivity)).1 (min_le_right (Real.log w₀) (cU / (2 *
    u)))
    change a * (2 * u) ≤ cU at hh
    linarith only [hh]
  have hw : 1 < Real.exp a := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr ha
  have hw' : Real.exp a ≤ w₀ := (Real.exp_le_exp.mpr (min_le_left _ _)).trans_eq
    (Real.exp_log (zero_lt_one.trans hw₀))
  exact ⟨ha, hau, hw, hw'⟩

private theorem none_measurable_sections (S : (Site × Site) × PairSample → Prop)
    (hS : ∀ i : Site × Site, MeasurableSet {z | S (i, z)}) :
    MeasurableSet {z | S z} :=
  measurableSet_setOfPred.mpr (measurable_from_prod_countable_right
    (fun i => measurableSet_setOfPred.mp (hS i)))

private theorem none_dyadic_spacing {h : ℝ} {j B : ℕ} (hj : h = (2 : ℝ)⁻¹ ^ j)
    (hB : j + 1 ≤ B) : (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h := by
  rw [hj, ← zpow_natCast, inv_zpow, ← zpow_neg]
  apply zpow_le_zpow_right₀ (by norm_num)
  omega

private theorem none_measurable_selection_event
    (I : Finset (Site × Site)) (radii : Finset ℕ)
    (V : Site → Site → Set PairSample) (L : Site → Site → ℕ → Set PairSample)
    (hV : ∀ i ∈ I, MeasurableSet (V i.1 i.2))
    (hL : ∀ o q r, MeasurableSet (L o q r)) :
    open scoped Classical in
    MeasurableSet {z : (Site × Site) × PairSample | z.1 ∈ I ∧ z.2 ∈ V z.1.1 z.1.2 ∧
      (9 / 10 : ℝ) * radii.card ≤ (radii.filter (fun r => z.2 ∈ L z.1.1 z.1.2 r)).card} := by
  classical
  refine measurableSet_setOfPred.mpr (measurable_from_prod_countable_right fun i => ?_)
  by_cases hi : i ∈ I
  · have hgood : MeasurableSet {z | (9 / 10 : ℝ) * radii.card ≤
        (radii.filter (fun r => z ∈ L i.1 i.2 r)).card} :=
      measurableSet_le measurable_const ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (none_count_measurable radii (L i.1 i.2) (hL i.1 i.2)))
    exact measurableSet_setOfPred.mp (by
      simpa only [hi, true_and, ofPred_and, ofPred_mem_eq] using
        (hV i hi).inter hgood)
  · exact measurableSet_setOfPred.mp (by
      simp only [hi, false_and, ofPred_false, MeasurableSet.empty])

private theorem none_small_width_mass (F : Measure ℝ≥0)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (V : Site → Site → Set PairSample) (f : Site → Site → PairSample → ℝ≥0∞)
    (hf : ∀ o q z, f o q z ≤ 1)
    (hzero : ∀ q ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
      (respLayers (h₀ / 100) k), ∀ o z, z ∈ V o q →
        pairWeight μ t k h₀ B₀ pr true q (sampleOf true z) = 0) :
    exchangeMass F μ t k h₀ B₀ pr f ≤
      exchangeMass F μ t k h₀ B₀ pr (fun o q => (V o q)ᶜ.indicator 1) := by
  unfold exchangeMass pairMass
  refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun q hq => lintegral_mono fun z => ?_
  by_cases hzV : z ∈ V o q
  · simp only [hzero q hq o z hzV, mul_zero, zero_mul, le_refl]
  · dsimp only
    rw [indicator_of_mem (show z ∈ (V o q)ᶜ from hzV), Pi.one_apply]
    exact mul_le_mul_of_nonneg_left (hf o q z) zero_le

private theorem none_eventual_scale {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) := by
  have hnTop : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
    (tendsto_pow_atTop (n := 20) (by decide)).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (show 0 < h₀ / 20000 by positivity)).comp hnTop) 2

open scoped Classical in
private theorem none_small_width_no_success (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ)
    {k : ℕ} (hk : 2 ≤ k) (h₀ B₀ : ℝ) (pr : LayerProblem) {B : ℕ} (hB : 0 < B)
    (V : Site → Site → Set PairSample) (G : Site → Site → ℕ → Set PairSample)
    (hwidth : scaleW μ ((k : ℝ) ^ 20) t < 1)
    (huniq : ∀ o q z, z ∈ V o q → ∃! W : FullWalk (k ^ 19) (refProblem μ t (h₀ / 100) k).m,
      IsLexOptimal μ t (k ^ 19) (refProblem μ t (h₀ / 100) k) .A (sampleOf true z) W) :
    ∃ s : Fin (listLength h₀ k B) → Fin B,
      exchangeMass F μ t k h₀ B₀ pr (fun o q =>
        {z | firstSuccess (listLength h₀ k B) (fun j => G o q (pickedRadius h₀ k B s j)) z =
          listLength h₀ k B}.indicator 1) ≤
        exchangeMass F μ t k h₀ B₀ pr (fun o q => (V o q)ᶜ.indicator 1) := by
  let s : Fin (listLength h₀ k B) → Fin B := fun _ => ⟨0, hB⟩
  refine ⟨s, none_small_width_mass F μ t k h₀ B₀ pr V _ ?_ ?_⟩
  · exact fun _ _ _ => Set.indicator_le_self' (fun _ _ => zero_le) _
  · intro q hq o z hzV
    have ho : q.1 ≠ 0 := by
      intro hq0
      have hsite := (Finset.mem_filter.mp hq).2.1
      rw [hq0, Nat.cast_zero, zero_mul] at hsite
      exact (not_le_of_gt (Real.rpow_pos_of_pos (by positivity : 0 < (↑(k ^ 20) : ℝ)) _)) hsite
    exact none_ref_weight_eq_zero μ t h₀ B₀ k pr q (sampleOf true z) ho hwidth (huniq o q z hzV)

open scoped Classical in
private abbrev TypicalMassOfUseful : Prop :=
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
    ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B →
    ∃ cU C : ℝ, 0 < cU ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀
    pr : LayerProblem,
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
        exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z
        Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o ō))ᶜ.indicator 1) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-cU))

open scoped Classical in
private abbrev TypicalManyOfUseful : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 →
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
      (respShift μ k t) (respLayers (h₀ / 100) k),
        ∀ᵐ z ∂pairLaw F, z ∈ TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
        h B pstar o ō (Test o ō) (T o ō) →
          (9 / 10 : ℝ) * (markRadii h₀ k).card ≤ (((markRadii h₀ k).filter fun r =>
            z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (r) (T o
            ō (r))).card : ℝ)

open scoped Classical in
private abbrev ExchangeMomentOfUseful : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∀ η pstar : ℝ, 0 < η → 0 < pstar → ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∀ B : ℕ, (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h →
    ∃ w₀ : ℝ, 1 < w₀ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
    LayerProblem,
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
      ∀ (J : ℕ) (R : ℕ → ℕ), (∀ j < J, R j ∈ markRadii h₀ k) → (∀ j, j + 1 < J → 2 ^ B * R (j + 1) ≤
      R j) →
      ∀ w : ℝ, 1 < w → w ≤ w₀ →
        exchangeMass F μ t k h₀ B₀ pr (fun o ō z => ENNReal.ofReal w ^ availBeforeSuccess J (fun j
        => exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (R j)) (fun j =>
        exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (R j) (T o ō (R
        j))) z) ≤
          2 * exchangeMass F μ t k h₀ B₀ pr (fun _ _ _ => 1) +
            2 * ENNReal.ofReal w ^ J * exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k
            h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o
            ō))ᶜ.indicator 1)

open scoped Classical in
private abbrev MeasurablePairWeight : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (e : Bool) (o : Site),
      Measurable (pairWeight μ t k h₀ B₀ pr e o)

open scoped Classical in
private abbrev MeasurableTypicalSet : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (μ : PtNorm 1) (t :
    ℝ)
    (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ)
    (B : ℕ) (pstar : ℝ) (o ō : Site) (Test : ℕ → Set PairSample) {CT : ℝ≥0∞}
    (T : (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (_hTest : ∀ r ∈ markRadii h₀ k, MeasurableSet (Test r)),
      MeasurableSet (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B
      pstar o ō
      Test T)

open scoped Classical in
private abbrev MassBoundOfUseful : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x|
      ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀
        (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
          19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε

open scoped Classical in
private abbrev NoneSelectionEstimate (F : Measure ℝ≥0) (μ : PtNorm 1) : Prop :=
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ →
    ∃ B₀bar : ℝ, 0 < B₀bar ∧ ∀ B₀ : ℝ, B₀bar ≤ B₀ →
    ∃ Z : ℝ, 1 ≤ Z ∧ ∃ Cpl Bpl D₁ : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ 1 ≤ D₁ ∧
    ∀ D₀ D : ℝ, D₁ ≤ D₀ → D₀ + 2 ≤ D → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 / 4 →
    ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ 1 ∧ ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 → (∃ j
    : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B →
    ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀
    pr : LayerProblem,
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
      ∃ s : Fin (listLength h₀ k B) → Fin B,
        exchangeMass F μ t k h₀ B₀ pr (fun o ō => {z | firstSuccess (listLength h₀ k B) (fun j =>
        exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (pickedRadius h₀ k B s j)) z
        = listLength h₀ k B}.indicator 1) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c₄))

open scoped Classical in
private theorem none_selection_of_inputs
    (h_typical_mass_of_useful : TypicalMassOfUseful)
    (h_typical_many_of_useful : TypicalManyOfUseful)
    (h_exchange_moment_of_useful : ExchangeMomentOfUseful)
    (h_measurable_pairWeight : MeasurablePairWeight)
    (h_measurableSet_typicalSet : MeasurableTypicalSet) (h_mass_bound_of_useful : MassBoundOfUseful)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    NoneSelectionEstimate F μ := by
  obtain ⟨hm₁, hm₁pos, getMass⟩ := h_mass_bound_of_useful F hU P hP μ hμ
  obtain ⟨c₁, uStar, hc₁, huStar, huStar4, ε₀, hε₀, hε₀', getCε⟩ :=
    h_typical_mass_of_useful F hU P hP μ hμ
  refine ⟨c₁, uStar, hc₁, huStar, huStar4, ε₀, hε₀, hε₀', ?_⟩
  intro ε hε hε'
  obtain ⟨Cε₀, hCε₀, getLam⟩ := getCε ε hε hε'
  refine ⟨Cε₀, hCε₀, ?_⟩
  intro Cε hCε
  obtain ⟨lam₀, hlam₀, getH⟩ := getLam Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam'
  obtain ⟨hh₁, hh₁pos, hh₁small, getB₀⟩ := getH lam hlam hlam'
  -- Both the typical-mass and total-mass estimates must apply at the chosen thresholds.
  refine ⟨min hh₁ hm₁, lt_min hh₁pos hm₁pos, (min_le_left _ _).trans hh₁small, ?_⟩
  intro h₀ hh₀ hh₀'
  have hh₀small : h₀ < 1 / 10000 := hh₀'.trans_le ((min_le_left _ _).trans hh₁small)
  obtain ⟨BM, getMass⟩ := getMass h₀ hh₀ (hh₀'.trans_le (min_le_right _ _))
  obtain ⟨BT, hBT, getZ⟩ := getB₀ h₀ hh₀ (hh₀'.trans_le (min_le_left _ _))
  refine ⟨max BT BM, hBT.trans_le (le_max_left _ _), ?_⟩
  intro B₀ hB₀
  have hB₀pos := hBT.trans_le ((le_max_left _ _).trans hB₀)
  obtain ⟨Z, hZ, Cpl, Bpl, D₁, hCpl, hBpl, hD₁, getD⟩ := getZ B₀ ((le_max_left _ _).trans hB₀)
  refine ⟨Z, hZ, Cpl, Bpl, D₁, hCpl, hBpl, hD₁, ?_⟩
  intro D₀ D hD₀ hD
  obtain ⟨ξ, hξ, hξ1, getB⟩ := getD D₀ D hD₀ hD
  refine ⟨ξ, hξ, hξ1, ?_⟩
  intro b hb hb'
  obtain ⟨ξ', hξ', hξ'1, hbar, hhbar, getHole⟩ := getB b hb hb'
  refine ⟨ξ', hξ', hξ'1, hbar, hhbar, ?_⟩
  intro h hh hh' hh16 hdyad
  obtain ⟨η, hη, getEta⟩ := getHole h hh hh' hh16
  refine ⟨η, hη, ?_⟩
  intro pstar CT hpstar hCT
  obtain ⟨BT₁, hBT₁, getTypical⟩ := getEta pstar CT hpstar hCT
  obtain ⟨j, hj⟩ := hdyad
  refine ⟨max BT₁ (j + 1), hBT₁.trans (le_max_left _ _), ?_⟩
  intro B hB
  have hBpos : 0 < B := by omega
  let : NeZero B := ⟨hBpos.ne'⟩
  have hsp := none_dyadic_spacing hj ((le_max_right _ _).trans hB)
  obtain ⟨cU, CU, hcU, hCU, kU, getU⟩ := getTypical B ((le_max_left _ _).trans hB)
  have hCεpos := hCε₀.trans_le hCε
  obtain ⟨kMany, getMany⟩ := h_typical_many_of_useful F hU P hP μ hμ h₀ hh₀ hh₀small B₀ hB₀pos
    c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h hc₁ huStar hε hCεpos hlam hZ hCpl hBpl
    hD₁ hD₀ hD hξ hξ' hb hb' hh hh16 η pstar hη hpstar CT hCT B hsp
  obtain ⟨w₀, hw₀, kExp, getExp⟩ := h_exchange_moment_of_useful F hU P hP μ hμ h₀ hh₀ hh₀small B₀
    hB₀pos
    c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h hc₁ huStar hε hCεpos hlam hZ hCpl hBpl
    hD₁ hD₀ hD hξ hξ' hb hb' hh hh16 ⟨j, hj⟩ η pstar hη hpstar CT hCT B hsp
  obtain ⟨l, u, hl, hu, kLog, hkLog, getLog⟩ := none_list_log_bounds h₀ hh₀ hh₀small B
  let Ω := (Site × Site) × PairSample
  obtain ⟨c, A, hc, hA, getList⟩ := exists_blockPick_measure_hits_le (Ω := Ω)
  let a := min (Real.log w₀) (cU / (2 * u))
  obtain ⟨ha, hau, hw, hw'⟩ := none_exponential_discount hw₀ hcU hu
  let p := min c (a / 2) * l
  let d := min (cU / 2) (p / 2)
  let e := p / 4
  have hp : 0 < p := mul_pos (lt_min hc (by positivity)) hl
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨CM, hCM, kMass, getMass⟩ := getMass B₀ ((le_max_right _ _).trans hB₀) e (by positivity)
  obtain ⟨kr, hkr⟩ := none_eventual_scale hh₀
  refine ⟨d, 3 * CU + (A + 2) * CM ^ 2, hd, by positivity,
    max kU (max kMany (max kExp (max kLog (max kMass kr)))), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hne hwin hsep hp₀ hz Test T E Sstar hMatch
  simp only [max_le_iff] at hk
  obtain ⟨hkU, hkMany, hkExp, hkL, hkM, hkr'⟩ := hk
  let n : ℝ := (k : ℝ) ^ 20
  let J := listLength h₀ k B
  let L : Site → Site → ℕ → Set PairSample := fun o q r =>
    exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o q r (T o q r)
  let G : Site → Site → ℕ → Set PairSample :=
    exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b
  let V o q := TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
    ξ ξ' b h B pstar o q (Test o q) (T o q)
  let O := siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m
  let O' := siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)
  let I := O ×ˢ O'
  let W (i : Site × Site) (z : PairSample) :=
    pairWeight μ t k h₀ B₀ pr false i.1 (sampleOf false z) *
    pairWeight μ t k h₀ B₀ pr true i.2 (sampleOf true z)
  have hW i : Measurable (W i) :=
    ((h_measurable_pairWeight μ t k h₀ B₀ pr false i.1).comp (measurable_sampleOf false)).mul
      ((h_measurable_pairWeight μ t k h₀ B₀ pr true i.2).comp (measurable_sampleOf true))
  have hG o q r : MeasurableSet (G o q r) := measurableSet_exchangeDecision F μ t k h₀ B₀ pr
    c₁ uStar ε Cε lam Z D h b (fun a b _ _ h => measurable_intervalZ μ t h _ a b c₁ uStar ε Cε) o q
    r
  have hL o q r : MeasurableSet (L o q r) := measurableSet_exchangeOpportunity F μ t k h₀ B₀ pr
    c₁ uStar ε Cε lam Z D h b B pstar (fun a b _ _ h => measurable_intervalZ μ t h _ a b c₁ uStar ε
    Cε)
    o q r (T o q r)
  have hV {i : Site × Site} (hi : i ∈ I) : MeasurableSet (V i.1 i.2) :=
    h_measurableSet_typicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar
      i.1 i.2 (Test i.1 i.2) (T i.1 i.2)
      (fun r hr => (hMatch i.1 (Finset.mem_product.mp hi).1 i.2 (Finset.mem_product.mp hi).2 r
      hr).1)
  have hk2 : 2 ≤ k := hkLog.trans hkL
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  let δ := ENNReal.ofReal (CU * n ^ (-cU))
  let M := ENNReal.ofReal ((CM * n ^ e) * (CM * n ^ e))
  let C := 3 * CU + (A + 2) * CM ^ 2
  have hδ : exchangeMass F μ t k h₀ B₀ pr (fun o q => (V o q)ᶜ.indicator 1) ≤ δ :=
    getU k hkU t ht x hx pr hq hm hm' hne hwin hsep hp₀ hz Test T E Sstar hMatch
  have hbudget := none_power_budget hn hl hc hA ha hcU hCU hCM hau (getLog k hkL).1 (getLog k hkL).2
  -- Below width one the reference classes coincide, so typical samples carry zero weight.
  by_cases hwidth : 1 ≤ scaleW μ n t
  swap
  · obtain ⟨s, hs⟩ := none_small_width_no_success F μ t hk2 h₀ B₀ pr hBpos V G
      (lt_of_not_ge hwidth) (fun _ _ _ hzV => (hzV.1.1 true .A).1)
    exact ⟨s, hs.trans (hδ.trans ((le_self_add.trans le_self_add).trans hbudget))⟩
  have hPosMass e o z := none_lambda_nonneg μ t k B₀
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e) z o
  let Λ e o z := siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20)
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e) (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) z o
  let Os := fun e : Bool => if e then O' else O
  obtain ⟨hrq, hrm, hrm', hrne, hrwin, hrsep, hrp, hrz⟩ :=
    none_ref_data μ t h₀ k (by omega) (hkr k hkr') hwidth
  obtain ⟨hI₁, hM₁⟩ := getMass k hkM t ht x hx pr hq hm hm' hne hwin hsep hp₀ hz
  obtain ⟨hI₂, hM₂⟩ := getMass k hkM t ht 0 (by norm_num) (refProblem μ t (h₀ / 100) k)
    hrq hrm hrm' hrne hrwin hrsep hrp hrz
  have hMass : exchangeMass F μ t k h₀ B₀ pr (fun _ _ _ => 1) ≤ M :=
    none_exchangeMass_one F μ t k h₀ B₀ pr Λ (fun _ _ _ => rfl) hPosMass Os rfl rfl
      (fun e => by cases e <;> assumption)
      (fun e => by cases e <;> assumption)
  have hSum (f : Site → Site → PairSample → ℝ≥0∞) :
      exchangeMass F μ t k h₀ B₀ pr f =
        ∑ i ∈ I, ∫⁻ z, W i z * f i.1 i.2 z ∂pairLaw F :=
    (Finset.sum_product O O' (f := fun i : Site × Site =>
      ∫⁻ z, W i z * f i.1 i.2 z ∂pairLaw F)).symm
  let m : Measure Ω := ∑ i ∈ I, ((pairLaw F).withDensity (W i)).map (fun z => (i, z))
  have hInt (f : Ω → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ z, f z ∂m) = exchangeMass F μ t k h₀ B₀ pr (fun o q z => f ((o, q), z)) :=
    (none_pairMeasure_integral I (pairLaw F) W hW f hf).trans (hSum (fun o q z => f ((o, q),
    z))).symm
  have hmAll : m univ ≤ M := by
    have hu : (∫⁻ _ : Ω, 1 ∂m) = m univ := by rw [lintegral_const, one_mul]
    rw [← hu, hInt _ measurable_const]
    exact hMass
  let : IsFiniteMeasure m := ⟨hmAll.trans_lt ENNReal.ofReal_lt_top⟩
  let GO r : Set Ω := {z | z.2 ∈ G z.1.1 z.1.2 r}
  let LO r : Set Ω := {z | z.2 ∈ L z.1.1 z.1.2 r}
  have hGO r : MeasurableSet (GO r) := none_measurable_sections _ fun i => hG i.1 i.2 r
  have hLO r : MeasurableSet (LO r) := none_measurable_sections _ fun i => hL i.1 i.2 r
  let Good (i : Site × Site) z := (9 / 10 : ℝ) * (markRadii h₀ k).card ≤
    (((markRadii h₀ k).filter (fun r => z ∈ L i.1 i.2 r)).card : ℝ)
  -- The averaging bound needs the radius count for every point of this event.
  let U : Set Ω := {z | z.1 ∈ I ∧ z.2 ∈ V z.1.1 z.1.2 ∧ Good z.1 z.2}
  have hmU : MeasurableSet U :=
    none_measurable_selection_event I (markRadii h₀ k) V L (fun _ hi => hV hi) hL
  have hmδ : m Uᶜ ≤ δ := by
    apply le_trans _ hδ
    rw [show m Uᶜ = _ from none_measure_sections I (pairLaw F) W hW (fun z => z ∉ U)
      (fun i => (hmU.compl.preimage (measurable_const.prodMk measurable_id)))]
    rw [hSum]
    refine Finset.sum_le_sum fun i hi => le_of_eq (lintegral_congr_ae ?_)
    have hmany := getMany k hkMany t ht x hx pr hq hm hm' hne hwin hsep hp₀ hz Test T E Sstar
      hMatch i.1 (Finset.mem_product.mp hi).1 i.2 (Finset.mem_product.mp hi).2
    filter_upwards [hmany] with z hz
    have he : ¬ (i, z) ∈ U ↔ z ∉ V i.1 i.2 := by
      change ¬ (i ∈ I ∧ z ∈ V i.1 i.2 ∧ Good i z) ↔ _
      rw [and_iff_right hi]
      exact not_congr ⟨And.left, fun hv => ⟨hv, hz hv⟩⟩
    simp only [mem_ofPred_eq, indicator, he, mem_compl_iff, W]
  have hMoment s :
      (∫⁻ z, ENNReal.ofReal (Real.exp a) ^ availBeforeSuccess J
          (fun j => GO (pickedRadius h₀ k B s j)) (fun j => LO (pickedRadius h₀ k B s j)) z ∂m) ≤
        2 * M + 2 * ENNReal.ofReal (Real.exp a) ^ J * δ := by
    rw [hInt _ (none_firstSuccess_moment_measurable _ _ (fun j _ => hGO _) (fun j => hLO _) _)]
    have hs := pickedRadius_spec h₀ k B s
    apply (getExp k hkExp t ht x hx pr hq hm hm' hne hwin hsep hp₀ hz Test T E Sstar hMatch
      J (pickedRadius h₀ k B s) hs.1 hs.2 (Real.exp a) hw hw').trans
    exact add_le_add (mul_le_mul_of_nonneg_left hMass zero_le) (mul_le_mul_of_nonneg_left hδ
    zero_le)
  obtain ⟨s, hs⟩ := none_select m h₀ k B U GO LO hGO hLO (fun _ hz => hz.2.2)
    (fun Fail hf hcap => getList B J m U Fail hmU hf hcap) hw hMoment
  refine ⟨s, ?_⟩
  have he := none_measure_sections I (pairLaw F) W hW
    (fun z => firstSuccess J (fun j => GO (pickedRadius h₀ k B s j)) z = J)
    (fun i => measurableSet_firstSuccess_eq
      (fun j _ => hG i.1 i.2 (pickedRadius h₀ k B s j)) J)
  rw [hSum]
  change (∑ i ∈ I, ∫⁻ z, W i z *
    {z | firstSuccess J (fun j => GO (pickedRadius h₀ k B s j)) (i, z) = J}.indicator 1 z ∂pairLaw
    F) ≤ _
  rw [← he]
  exact hs.trans ((add_le_add (add_le_add hmδ (mul_le_mul_of_nonneg_left hmAll zero_le))
  le_rfl).trans hbudget)

open scoped Classical in
/-- **x:none** (pl:5132–5141): with the choices of x:typical there is a list selected by blocks
(`J = ⌊|𝒟|/(2B)⌋`, spacing `2^B`) on which the mass of "no success" is at most `C n^{−c₄}`, for
dyadic `h ≤ hBar` (AUD-P4d P5: x:preserve needs the windows on whole layers).
Schedule (AUD-P4c P8, P9, P13): the test constants `c₁, u_*` and the threshold `C_ε₀(ε)` are those
  of
G1a X7 (`intervalZ_tail_and_freq`); `ε₀, λ₀, h₁, B₀bar` cover the thresholds of `marks_good`,
`marks_window` (at the encounter exponent of `marks_good`, AUD-P4d P2), `center_holdsWOP_uniform`
(CG-CENTERU: `ζ = h₀/100` after the test thresholds, AUD-P4d P1) and `mass_bound_of_useful`; no
hypothesis is bundled. -/
theorem exists_list_none_of_useful_of_inputs
    (h_typical_mass_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
    ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B →
    ∃ cU C : ℝ, 0 < cU ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀
    pr : LayerProblem,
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
        exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z
        Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o ō))ᶜ.indicator 1) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-cU)))
    (h_typical_many_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 →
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
      (respShift μ k t) (respLayers (h₀ / 100) k),
        ∀ᵐ z ∂pairLaw F, z ∈ TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
        h B pstar o ō (Test o ō) (T o ō) →
          (9 / 10 : ℝ) * (markRadii h₀ k).card ≤ (((markRadii h₀ k).filter fun r =>
            z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (r) (T o
            ō (r))).card : ℝ))
    (h_exchange_moment_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∀ η pstar : ℝ, 0 < η → 0 < pstar → ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∀ B : ℕ, (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h →
    ∃ w₀ : ℝ, 1 < w₀ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
    LayerProblem,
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
      ∀ (J : ℕ) (R : ℕ → ℕ), (∀ j < J, R j ∈ markRadii h₀ k) → (∀ j, j + 1 < J → 2 ^ B * R (j + 1) ≤
      R j) →
      ∀ w : ℝ, 1 < w → w ≤ w₀ →
        exchangeMass F μ t k h₀ B₀ pr (fun o ō z => ENNReal.ofReal w ^ availBeforeSuccess J (fun j
        => exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (R j)) (fun j =>
        exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (R j) (T o ō (R
        j))) z) ≤
          2 * exchangeMass F μ t k h₀ B₀ pr (fun _ _ _ => 1) +
            2 * ENNReal.ofReal w ^ J * exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k
            h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o
            ō))ᶜ.indicator 1))
    (h_measurable_pairWeight : ∀ (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (e : Bool) (o : Site),
      Measurable (pairWeight μ t k h₀ B₀ pr e o))
    (h_measurableSet_typicalSet : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (μ : PtNorm 1) (t :
    ℝ)
    (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ)
    (B : ℕ) (pstar : ℝ) (o ō : Site) (Test : ℕ → Set PairSample) {CT : ℝ≥0∞}
    (T : (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (_hTest : ∀ r ∈ markRadii h₀ k, MeasurableSet (Test r)),
      MeasurableSet (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B
      pstar o ō
      Test T))
    (h_mass_bound_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x|
      ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀
        (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
          19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ →
    ∃ B₀bar : ℝ, 0 < B₀bar ∧ ∀ B₀ : ℝ, B₀bar ≤ B₀ →
    ∃ Z : ℝ, 1 ≤ Z ∧ ∃ Cpl Bpl D₁ : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ 1 ≤ D₁ ∧
    ∀ D₀ D : ℝ, D₁ ≤ D₀ → D₀ + 2 ≤ D → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 / 4 →
    ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ 1 ∧ ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 → (∃ j
    : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B →
    ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀
    pr : LayerProblem,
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
      ∃ s : Fin (listLength h₀ k B) → Fin B,
        exchangeMass F μ t k h₀ B₀ pr (fun o ō => {z | firstSuccess (listLength h₀ k B) (fun j =>
        exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (pickedRadius h₀ k B s j)) z
        = listLength h₀ k B}.indicator 1) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c₄)) := by
  exact none_selection_of_inputs h_typical_mass_of_useful h_typical_many_of_useful
    h_exchange_moment_of_useful h_measurable_pairWeight h_measurableSet_typicalSet
    h_mass_bound_of_useful F hU P hP μ hμ

end FPPCurvature
