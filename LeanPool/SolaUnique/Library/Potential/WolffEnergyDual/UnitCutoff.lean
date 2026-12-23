/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The unit cutoff of the Wolff energy

For `1 < p < n` and a finite measure `σ`, finite Wolff energy `E(p, σ, ρ)` at some cutoff
`ρ > 0` implies finite Wolff energy `E(p, σ, 1)` (`PLaplace.wolffEnergy_one_lt_top`). Since
`(0, 1) ⊆ (0, ρ) ∪ [ρ, 1]` and on `[ρ, 1]` the integrand of the Wolff potential is bounded by
the constant `(σ(univ) / ρ^{n-p})^{1/(p-1)} / ρ`, the potential at cutoff `1` exceeds the one at
cutoff `ρ` by at most a constant independent of the centre (`PLaplace.F1_wolff_one_le`);
integrating against the finite `σ` gives the claim.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

section F1Helpers

/-- The constant bounding the integrand of the Wolff potential on `[ρ, ∞)`. -/
noncomputable def F1_tailBound {n : ℕ} (p : ℝ) (σ : Measure (Fin n → ℝ)) (ρ : ℝ) : ENNReal :=
  (σ Set.univ / ENNReal.ofReal ρ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) / ENNReal.ofReal ρ

lemma F1_tailBound_lt_top {n : ℕ} (p : ℝ) (σ : Measure (Fin n → ℝ)) [IsFiniteMeasure σ]
    (ρ : ℝ) (hρ : 0 < ρ) (hp : 1 < p) : F1_tailBound p σ ρ < ⊤ := by
  have hρ' : 0 < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 hρ
  refine ENNReal.div_lt_top (ENNReal.rpow_lt_top_of_nonneg ?_ ?_).ne hρ'.ne'
  · have : 0 < p - 1 := by linarith
    positivity
  · refine ENNReal.div_ne_top (measure_ne_top σ _) ?_
    exact (ENNReal.rpow_pos hρ' ENNReal.ofReal_ne_top).ne'

/-- On `[ρ, ∞)` the integrand of the Wolff potential is at most `F1_tailBound p σ ρ`. -/
lemma F1_integrand_le {n : ℕ} (p : ℝ) (hp : 1 < p) (hpn : p < (n : ℝ))
    (σ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) (ρ t : ℝ) (hρ : 0 < ρ) (ht : ρ ≤ t) :
    ((σ {y | len (y - x) < t} / ENNReal.ofReal t ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) /
        ENNReal.ofReal t ≤ F1_tailBound p σ ρ := by
  have hρ' : 0 < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 hρ
  have hnp : 0 ≤ (n : ℝ) - p := by linarith
  have hp1 : 0 ≤ 1 / (p - 1) := by
    have : 0 < p - 1 := by linarith
    positivity
  have hle : ENNReal.ofReal ρ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht
  have hσ : σ {y | len (y - x) < t} ≤ σ Set.univ := measure_mono (μ := σ) (Set.subset_univ _)
  unfold F1_tailBound
  gcongr

/-- The Wolff potential at cutoff `1` exceeds the one at cutoff `ρ` by at most a constant
independent of the centre. -/
lemma F1_wolff_one_le {n : ℕ} (p : ℝ) (hp : 1 < p) (hpn : p < (n : ℝ))
    (σ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    wolff p hp σ x 1 ≤
      wolff p hp σ x ρ + F1_tailBound p σ ρ * MeasureTheory.volume (Set.Icc ρ 1) := by
  unfold wolff
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 ρ ∪ Set.Icc ρ 1 := by
    intro t ht
    rcases lt_or_ge t ρ with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2.le⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  gcongr
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall ?_))
  intro t ht
  exact F1_integrand_le p hp hpn σ x ρ t hρ ht.1

end F1Helpers

/-- For `1 < p < n` and a finite positive measure `σ`, finite Wolff energy at some cutoff `ρ > 0`
implies finite Wolff energy at cutoff `1`. -/
theorem wolffEnergy_one_lt_top {n : ℕ} (p : ℝ) (hp : 1 < p) (hpn : p < (n : ℝ))
    (σ : Measure (Fin n → ℝ)) [IsFiniteMeasure σ] (ρ : ℝ) (hρ : 0 < ρ)
    (hE : wolffEnergy p hp σ ρ < ⊤) : wolffEnergy p hp σ 1 < ⊤ := by
  have hle : wolffEnergy p hp σ 1 ≤
      wolffEnergy p hp σ ρ +
        (F1_tailBound p σ ρ * MeasureTheory.volume (Set.Icc ρ 1)) * σ Set.univ := by
    unfold wolffEnergy
    rw [← lintegral_const, ← lintegral_add_right _ measurable_const]
    exact lintegral_mono fun y => F1_wolff_one_le p hp hpn σ y ρ hρ
  refine hle.trans_lt (ENNReal.add_lt_top.2 ⟨hE, ?_⟩)
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (F1_tailBound_lt_top p σ ρ hρ hp) ?_)
    (measure_lt_top σ _)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

end PLaplace

end
