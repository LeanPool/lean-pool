/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Marks.Late.Combined

/-! The late-layer exceptional event and its probability (pl:4343–4347). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Some two walks within the combined tolerance share no edge in the middle interval. -/
def lateBad (μ : PtNorm 1) (tq : ℝ) (L : ℕ) (pr : LayerProblem) (s : ℝ) : Set (Config 1) :=
  {ω | ¬ ∀ A B : FullWalk L pr.m,
    pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω A.walk ≤
      layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω + (s : EReal) →
    pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω B.walk ≤
      layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω + (s : EReal) →
    ∃ e ∈ walkEdgeSet A.walk, e ∈ walkEdgeSet B.walk ∧
      (pr.m * L : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧ (edgeMidpoint e).1 ≤ (pr.m * L : ℝ) / 3}

theorem late_groups_disjoint {pr : LayerProblem} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, δ ≤ (y' : ℝ) - y) :
    Disjoint (pr.grp .A) (pr.grp .B) := by
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  exact hδ.not_ge (by simpa only [sub_self] using h y hy y hy')

/-- The probability estimate of (m:late), with the explicit scale and start-price requirements
for applying (m:long). -/
theorem late_measure_bad_of_inputs
    (h_long_tight : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19)
      m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (e : ℝ) (he : 0 < e) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      ∀ tq : ℝ, |tq| ≤ 5 / 4 → deriv (slopeCost μ) tq = respTilt μ k t x →
      ∀ pr : LayerProblem, respLayers ζ k ≤ pr.m → pr.m < 2 * respLayers ζ k →
      Disjoint (pr.grp .A) (pr.grp .B) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ scaleW μ ((pr.m * k ^ 19 : ℕ) : ℝ) tq) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      P (lateBad μ tq (k ^ 19) pr (((k : ℝ) ^ 20) ^ (-e) *
        scaleR μ ((pr.m * k ^ 19 : ℕ) : ℝ) tq)) ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c)) := by
  classical
  obtain ⟨c, hc, h⟩ := h_long_tight F hU P hP μ hμ e he
  refine ⟨c, hc, fun ζ hζ hζ' => ?_⟩
  obtain ⟨C, hC, k₀, h⟩ := h ζ hζ hζ'
  refine ⟨C, hC, k₀, fun k hk t ht x hx tq htq hq pr hm hm' hd hy hp hz => ?_⟩
  have hbot : ∀ y, lateCombinedPrice pr y ≠ ⊥ := by
    intro y
    unfold lateCombinedPrice
    split
    · exact EReal.coe_ne_bot _
    · split
      · exact EReal.coe_ne_bot _
      · exact top_ne_bot
  obtain ⟨y, hyA, hy₀⟩ := hz .A
  have hzero : ∃ y, lateCombinedPrice pr y = 0 := by
    refine ⟨y, ?_⟩
    rw [late_combinedPrice_eq pr hd .A hyA, hy₀, EReal.coe_zero]
  have hfin' : ∀ y, lateCombinedPrice pr y ≠ ⊤ → y ∈ pr.grp .A ∨ y ∈ pr.grp .B := by
    intro y hy'
    by_contra! h'
    exact hy' (late_combinedPrice_top pr h'.1 h'.2)
  have hfin : {y : ℤ | lateCombinedPrice pr y ≠ ⊤}.Finite :=
    ((pr.grp .A).finite_toSet.union (pr.grp .B).finite_toSet).subset (fun y hy' => hfin' y hy')
  have hp' : ∀ y, lateCombinedPrice pr y ≠ ⊤ →
      0 ≤ lateCombinedPrice pr y ∧ |(y : ℝ)| ≤ scaleW μ ((pr.m * k ^ 19 : ℕ) : ℝ) tq := by
    intro y hy'
    rcases hfin' y hy' with hA | hB
    · rw [late_combinedPrice_eq pr hd .A hA, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact ⟨hp .A y hA, hy .A y hA⟩
    · rw [late_combinedPrice_eq pr hd .B hB, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact ⟨hp .B y hB, hy .B y hB⟩
  refine (measure_mono ?_).trans (h k hk t ht x hx tq htq hq pr.m hm hm'
    (lateCombinedPrice pr) hbot hzero hfin hp')
  intro ω hω hgood
  apply hω
  intro A B hA hB
  have hh := (hgood A.y₀ A.y₁ B.y₀ B.y₁ A.walk B.walk A.layered B.layered hA hB).2
  push_cast at hh
  simpa only [Nat.cast_pow] using hh

end FPPCurvature
