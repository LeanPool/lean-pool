/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.WalkCost

/-!
# Ties between sums over distinct edge sets have probability zero

For i.i.d. atomless weights, two finite edge sets `S` and `T` with an edge in `S \ T` have equal
weight sums with probability zero: the weight of the edge is independent of the other weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.R418

open AhlbergHoffman

theorem measure_sum_eq_sum_eq_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ x : ℝ≥0, F {x} = 0) (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (S T : Finset Edge) (e : Edge) (heS : e ∈ S) (heT : e ∉ T) :
    P {ω | ∑ f ∈ S, ω f = ∑ f ∈ T, ω f} = 0 := by
  classical
  set R : Finset Edge := (S ∪ T).erase e with hR
  have hdisj : Disjoint ({e} : Finset Edge) R := by simp [hR]
  have hind := hP.1.indepFun_finset {e} R hdisj (fun i => measurable_pi_apply i)
  let ext : (R → ℝ≥0) → Edge → ℝ≥0 := fun w f => if h : f ∈ R then w ⟨f, h⟩ else 0
  have hext : ∀ f, Measurable fun w : R → ℝ≥0 => ext w f := by
    intro f
    by_cases h : f ∈ R
    · simpa [ext, h] using measurable_pi_apply (⟨f, h⟩ : R)
    · simp [ext, h]
  let g : (R → ℝ≥0) → ℝ≥0 := fun w => (∑ f ∈ T, ext w f) - ∑ f ∈ S.erase e, ext w f
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun f _ => hext f).sub (Finset.measurable_sum _ fun f _ => hext f)
  let Z : Config → ℝ≥0 := fun ω => ω e
  let W : Config → (R → ℝ≥0) := fun ω r => ω r
  have hZ : Measurable Z := measurable_pi_apply e
  have hW : Measurable W := Measurable.of_eval fun r => measurable_pi_apply (r : Edge)
  have hind' : IndepFun Z W P := by
    have hφ : Measurable (fun v : ({e} : Finset Edge) → ℝ≥0 => v ⟨e, by simp⟩) :=
      measurable_pi_apply _
    exact hind.comp hφ measurable_id
  have hsub : {ω : Config | ∑ f ∈ S, ω f = ∑ f ∈ T, ω f} ⊆ {ω | Z ω = g (W ω)} := by
    intro ω hω
    have h1 : ∑ f ∈ S, ω f = ω e + ∑ f ∈ S.erase e, ω f := (Finset.add_sum_erase _ _ heS).symm
    have hsT : ∀ f ∈ T, ext (W ω) f = ω f := by
      intro f hf
      have : f ∈ R := by
        simp only [hR, Finset.mem_erase, Finset.mem_union]
        exact ⟨fun h => heT (h ▸ hf), Or.inr hf⟩
      simp [ext, W, this]
    have hsS : ∀ f ∈ S.erase e, ext (W ω) f = ω f := by
      intro f hf
      have : f ∈ R := by
        simp only [hR, Finset.mem_erase, Finset.mem_union] at hf ⊢
        exact ⟨hf.1, Or.inl hf.2⟩
      simp [ext, W, this]
    have hgω : g (W ω) = (∑ f ∈ T, ω f) - ∑ f ∈ S.erase e, ω f := by
      simp only [g, Finset.sum_congr rfl hsT, Finset.sum_congr rfl hsS]
    change ω e = g (W ω)
    rw [hgω]
    have : ω e + ∑ f ∈ S.erase e, ω f = ∑ f ∈ T, ω f := by
      simpa [h1] using hω
    exact eq_tsub_of_add_eq this
  refine measure_mono_null hsub ?_
  have hlaw : P.map Z = F := (hP.2 e).map_eq
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind'
  have hms : MeasurableSet {p : ℝ≥0 × (R → ℝ≥0) | p.1 = g p.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have : P {ω | Z ω = g (W ω)} = (P.map fun ω => (Z ω, W ω)) {p | p.1 = g p.2} := by
    rw [Measure.map_apply (hZ.prodMk hW) hms]; rfl
  rw [this, hmap, hlaw, Measure.prod_apply_symm hms]
  simp [hF]

end AhlbergHoffman.R418
