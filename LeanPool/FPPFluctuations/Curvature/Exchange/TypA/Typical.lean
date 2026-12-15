/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Shell
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Window
import LeanPool.FPPFluctuations.Curvature.Exchange.Attain.Finw09
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws

/-! Assembling the pointwise requirements of the typical set (pl:5038–5047). -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- The good original samples give the match input wherever the shell and both radius tests pass. -/
theorem typA_matchInput_of_sampleInput (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b : ℝ) (r : ℕ) (o ō : Site) (z : PairSample)
    (hr : r ∈ markRadii h₀ k)
    (hs : z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r)
    (hi : ∀ e : Bool, SampleInput μ t k (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r (pairSite o ō e) (sampleOf e z))
    (ha : ∀ e : Bool, ArraysAttained μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (sampleOf e z)) :
    MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z :=
  ⟨hi, fun e f => typA_shellTestOn_of_mem_shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r hr z hs e
    f, ha⟩

open Classical in
/-- A radius passing the shell test and all four original-sample tests satisfies the matching
hypotheses when the remaining simultaneous input facts and array attainment hold. -/
theorem typA_matchInput_of_radius_tests
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b : ℝ)
    (o ō : Site) (z : PairSample) (j : ℕ)
    (hr : 2 ^ j * k ^ 19 ∈ markRadii h₀ k)
    (hs : z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō (2 ^ j * k ^ 19)) :
    let L := k ^ 19
    let r : ℕ := 2 ^ j * L
    let d := respShift μ k t
    let n : ℝ := (k : ℝ) ^ 20
    let ρ := Cpl * Real.log n ^ Bpl
    let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let s (e : Bool) := pairSite o ō e
    (∀ e : Bool,
      (∀ J : Cls, (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) J (sampleOf e z) W) ∧
        levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊥ ∧
        levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊤) ∧
      OptionFloor μ t L d (p e) (s e) (ρ * scaleR μ L t) (sampleOf e z) ∧
      LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t) (primaryField (sampleOf e z))
      ∧
      (∀ κ : OptionKind, κ.IsAdmissible (siteCell d (s e).2) →
        LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t)
          (κ.field L t d (s e).1 (primaryField (sampleOf e z)) (auxField (sampleOf e z)))) ∧
      CenterBound μ t L d (p e) (s e) r D₁ (sampleOf e z) ∧
      IsEncounter μ t L 0 (p e).m (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p e))
        ρ 0 (s e).1 ((s e).2 * d) (primaryField (sampleOf e z)) ∧
      RadiusSharesEdges μ t L 0 (p e).m (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p e))
        ξ D₀ (1 / 16) 4 (2 ^ j) (siteVertex L d (s e)) (primaryField (sampleOf e z)) ∧
      RadiusDiameter μ t L 0 (p e).m (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p e))
        ξ' D₀ (b / 10) 4 (2 ^ j) (siteVertex L d (s e)) (primaryField (sampleOf e z)) ∧
      ArraysAttained μ t L (p e) (sampleOf e z)) →
    MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z := by
  dsimp only
  intro hi
  refine typA_matchInput_of_sampleInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
    _ o ō z hr hs ?_ (fun e => (hi e).2.2.2.2.2.2.2.2)
  intro e
  obtain ⟨hl, hf, he, hem, hc, henc, ha, hb, _⟩ := hi e
  have H := typA_shellTestOn_of_mem_shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō _ hr z hs e e
  rw [assignment_self] at H
  exact ⟨H, hl, hf, he, hem, hc, henc, j, rfl, ha, hb⟩

/-- Almost-sure attainment for the original walks and arrays transports to both coordinates of
the paired sample. The reference tilt is the original tilt evaluated at zero. -/
theorem typA_ae_pair_attainment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ (ζ : ℝ) (pr : LayerProblem),
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ z ∂pairLaw F, ∀ e : Bool,
        let p := pairProblem pr (refProblem μ t ζ k) e
        let ω := sampleOf e z
        (∀ J, (∃! W : FullWalk (k ^ 19) p.m, IsLexOptimal μ t (k ^ 19) p J ω W) ∧
          levelMin μ t (k ^ 19) p J (primaryField ω) ≠ ⊥ ∧
          levelMin μ t (k ^ 19) p J (primaryField ω) ≠ ⊤) ∧
        ArraysAttained μ t (k ^ 19) p ω := by
  obtain ⟨ku, hu⟩ := ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨ka, ha⟩ := ae_arraysAttained F hU P hP μ hμ
  refine ⟨max 1 (max ku ka), ?_⟩
  intro k hk t ht x hx ζ pr hq hm hgrp
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans hk)
  have hku : ku ≤ k := (le_max_left ..).trans ((le_max_right ..).trans hk)
  have hka : ka ≤ k := (le_max_right ..).trans ((le_max_right ..).trans hk)
  let p := refProblem μ t ζ k
  have hpm : 1 ≤ p.m := by
    change 1 ≤ respLayers ζ k
    apply Nat.ceil_pos.mpr
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hkpos
    exact div_pos (Real.rpow_pos_of_pos (pow_pos hkR _) _) (pow_pos hkR _)
  have hpq : p.q = respTilt μ k t 0 := by simp only [p, refProblem, respTilt, zero_div, add_zero]
  have hpg (J : Cls) : (p.grp J).Nonempty := by
    cases J <;> exact Finset.singleton_nonempty _
  have hx0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hf := (hu k hku t ht x hx pr hq hm hgrp).and (ha k hka t ht x hx pr hq hm hgrp)
  have hg := (hu k hku t ht 0 hx0 p hpq hpm hpg).and (ha k hka t ht 0 hx0 p hpq hpm hpg)
  have hp := measurePreserving_sampleOf F
  have hfalse := (measurePreserving_fst.comp hp).quasiMeasurePreserving.ae hf
  have htrue := (measurePreserving_snd.comp hp).quasiMeasurePreserving.ae hg
  filter_upwards [hfalse, htrue] with z h₀ h₁
  intro e
  cases e
  · exact h₀
  · exact h₁

open Classical in
/-- Pointwise assembly of the typical set from the two individual confinement assertions and
the four bounds on the number of failed tests. -/
theorem typA_mem_typicalSet (F : Measure ℝ≥0)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ) (B : ℕ) (pstar : ℝ)
    (o ō : Site) (Test : ℕ → Set PairSample) {CT : ℝ≥0∞}
    (T : (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (z : PairSample) :
    let L := k ^ 19
    let d := respShift μ k t
    let R := markRadii h₀ k
    let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let s (e : Bool) := pairSite o ō e
    let S := shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō
    (∀ e : Bool, ∀ J : Cls, (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) J (sampleOf e z) W)
    ∧
      levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊥ ∧
      levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊤) →
    (∀ r ∈ R, z ∈ S r → ∀ e : Bool,
      ShortConfined μ t L d (p e) (lagWindow μ t B₀ (k ^ 20) L) (s e)
        ((s e).1 - ⌊h * r / L⌋₊) ((s e).1 + ⌊h * r / L⌋₊)
        (windowHeights t L d (s e) r h b (scaleW μ r t) (-1))
        (windowHeights t L d (s e) r h b (scaleW μ r t) 1)
        {x | |relHeight t (siteVertex L d (s e)) (edgeMidpoint x)| < D / 2 * scaleW μ r t}
        (sampleOf e z)) →
    ((R.filter fun r => z ∉ S r).card : ℝ) ≤ 1 / 200 * R.card →
    ((R.filter fun r => z ∈ S r ∧ ¬ MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b r o ō z).card : ℝ) ≤ 1 / 200 * R.card →
    ((R.filter fun r => z ∉ Test r).card : ℝ) ≤ 1 / 200 * R.card →
    ((R.filter fun r => z ∉ guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T r)).card : ℝ)
    ≤
      1 / 200 * R.card →
    z ∈ TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō Test T
    := by
  dsimp only
  intro ha hc hs hi ht hg
  refine ⟨⟨ha, ?_, hs, hi⟩, ht, hg⟩
  intro r hr hrS e
  cases e
  · simpa only [pairSite, ite_eq_right Bool.false_ne_true, add_zero, Set.image_id',
      Equiv.coe_refl, Set.image_id] using hc r hr hrS false
  · simpa only [pairSite, ite_true, typA_windowHeights_image, typA_strip_image] using
      hc r hr hrS true

end FPPCurvature
