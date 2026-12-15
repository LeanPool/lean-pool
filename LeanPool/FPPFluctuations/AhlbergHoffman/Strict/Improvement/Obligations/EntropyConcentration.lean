/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HerbstConcentration
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MinPathEntropyBound
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Concentration of a finite minimum of path costs (Part V, Lemma 2.2)

Source: Part V, Lemma 2.2 and Section 2, estimate Part V, (2.1). Generic, no FPP carrier: the
minimum
`F` of the costs of a nonempty finite family of paths (given as finite sets of edges) of at most `L`
edges, with
independent weights supported in `[0, M]`, satisfies `P(|F - EF| > t) ≤ 2 exp(-t²/(C(LM² + Mt)))`
with a numerical
constant `C`. Assembly: `herbst_concentration` applied to `G = F` on the product space with `V = L
M²` and `B = L M`,
the entropy hypothesis being `minPath_entropy_bound`. `M = 0` and `L = 0` are allowed (the bound is
then trivially true).
Uses: `minPath_entropy_bound`, `herbst_concentration`; through `minPath_entropy_bound` also
`entropy_tensorization`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Dimension-free concentration of a finite minimum of path costs (Part V, Lemma 2.2 and Section
2).
-/
theorem entropy_concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [Fintype E] (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
      (M : ℝ) (_hM : 0 ≤ M) (L : ℕ) (_hν : ∀ e, ∀ᵐ x ∂(ν e), x ∈ Set.Icc 0 M)
      (fam : Finset (Finset E)) (hfam : fam.Nonempty) (_hL : ∀ γ ∈ fam, γ.card ≤ L)
      (Fv : (E → ℝ) → ℝ) (_hFv : ∀ w, Fv w = fam.inf' hfam (fun γ => ∑ e ∈ γ, w e))
      (t : ℝ), 0 < t →
        Measure.pi ν {w | t < |Fv w - ∫ w', Fv w' ∂(Measure.pi ν)|} ≤
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (C * ((L : ℝ) * M ^ 2 + M * t))))) := by
  obtain ⟨C, hC, hH⟩ := herbst_concentration
  refine ⟨C, hC, ?_⟩
  intro E _ ν _ M hM L hν fam hfam hL Fv hFv t ht
  have hmeas : Measurable Fv := by
    have : Fv = fam.inf' hfam (fun γ (w : E → ℝ) => ∑ e ∈ γ, w e) := by
      funext w
      rw [hFv w, Finset.inf'_apply]
    rw [this]
    exact Finset.inf'_induction (p := fun f : (E → ℝ) → ℝ => Measurable f) hfam _
      (fun _ h1 _ h2 => h1.inf h2)
      (fun γ _ => Finset.measurable_sum _ fun e _ => measurable_pi_apply e)
  have hae : ∀ᵐ w ∂(Measure.pi ν), ∀ e, w e ∈ Set.Icc 0 M :=
    ae_all_iff.2 fun e => Measure.tendsto_eval_ae_ae.eventually (hν e)
  have hB : ∀ᵐ w ∂(Measure.pi ν), |Fv w| ≤ (L : ℝ) * M := by
    filter_upwards [hae] with w hw
    obtain ⟨γ₀, hγ₀, hmin⟩ := Finset.exists_mem_eq_inf' hfam (fun γ => ∑ e ∈ γ, w e)
    have hlow : 0 ≤ Fv w := by
      rw [hFv w]
      exact (Finset.le_inf'_iff hfam _).2 fun γ _ =>
        Finset.sum_nonneg fun e _ => (hw e).1
    have hup : Fv w ≤ (L : ℝ) * M := by
      rw [hFv w, hmin]
      calc ∑ e ∈ γ₀, w e ≤ ∑ _e ∈ γ₀, M := Finset.sum_le_sum fun e _ => (hw e).2
        _ = (γ₀.card : ℝ) * M := by simp
        _ ≤ (L : ℝ) * M := by
          gcongr
          exact_mod_cast hL γ₀ hγ₀
    rw [abs_of_nonneg hlow]
    exact hup
  have hV : (0 : ℝ) ≤ (L : ℝ) * M ^ 2 := by positivity
  exact hH (E → ℝ) (Measure.pi ν) Fv hmeas ((L : ℝ) * M) hB ((L : ℝ) * M ^ 2) M hV hM
    (fun l => minPath_entropy_bound E ν M hM L hν fam hfam hL Fv hFv l) t ht

end AhlbergHoffman.Strict.Improvement
