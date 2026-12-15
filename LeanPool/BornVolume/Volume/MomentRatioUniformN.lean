/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.MomentMarginalUniform
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Dirichlet.Factorization

/-!
# Normalized independent exponentials are uniform on the simplex

Tau Ceti identifies the normalized Gamma law and its density in a simplex chart. Specializing
to unit shapes and rate one half, then reindexing the chart by `Fin M`, gives density `M!`
on the open simplex.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BornVolume

variable {M : ℕ}

/-- The free-coordinate ratio map `s ↦ (k ↦ s(castSucc k)/∑s)`. -/
noncomputable def ratioN (s : Fin (M + 1) → ℝ) : Fin M → ℝ :=
  fun k => s (Fin.castSucc k) / (∑ i, s i)

/-- The open simplex in free coordinates `{t : Fin M → ℝ | (∀ k, 0 < t k) ∧ ∑ t < 1}`. -/
def openSimplexFree : Set (Fin M → ℝ) := {t | (∀ k, 0 < t k) ∧ ∑ k, t k < 1}

open TauCeti.Probability in
/-- Normalizing independent rate-one-half exponentials by their sum gives density `M!`
on the open simplex in `M` free coordinates. -/
theorem ratioSqNorm_map_expHalf_pi :
    Measure.map ratioN (Measure.pi (fun _ : Fin (M + 1) => expHalf))
      = (Nat.factorial M : ℝ≥0∞) • volume.restrict openSimplexFree := by
  let dropLast : Fin M ≃ {i : Fin (M + 1) // i ≠ Fin.last M} :=
    finSuccAboveEquiv (Fin.last M)
  let reindex := MeasurableEquiv.piCongrLeft
    (fun _ : Fin M => ℝ) dropLast.symm
  let coords (x : EuclideanSpace ℝ (Fin (M + 1))) (j : {i // i ≠ Fin.last M}) : ℝ := x j
  have hnormalized : Measure.map dirichletNormalize
      (Measure.pi (fun _ : Fin (M + 1) => expHalf)) = dirichletMeasure (fun _ => 1) := by
    exact map_dirichletNormalize_pi_gammaMeasure (fun _ => zero_lt_one) (by norm_num)
  have hratio : ratioN (M := M) = (reindex ∘ coords) ∘ dirichletNormalize := by
    funext s k
    change ratioN s k = reindex (coords (dirichletNormalize s)) k
    calc
      _ = coords (dirichletNormalize s) (dropLast k) := by
        simp [ratioN, coords, dropLast, finSuccAboveEquiv_apply]
      _ = _ := by
        simpa only [dropLast.symm_apply_apply] using
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin M => ℝ) dropLast.symm
            (coords (dirichletNormalize s)) (dropLast k)).symm
  have hcoords : Measurable coords := by unfold coords; fun_prop
  have hvolume := (volume_measurePreserving_piCongrLeft
    (fun _ : Fin M => ℝ) dropLast.symm).map_eq
  have hregion (x : Fin M → ℝ) :
      reindex.symm x ∈ dirichletChartRegion (Fin.last M) ↔ x ∈ openSimplexFree := by
    have hsum : (∑ j, x (dropLast.symm j)) = ∑ k, x k := dropLast.symm.sum_comp x
    rw [mem_dirichletChartRegion_iff]
    change (∀ j, 0 < x (dropLast.symm j)) ∧ (∑ j, x (dropLast.symm j)) < 1 ↔ _
    simp only [hsum, dropLast.symm.surjective.forall, openSimplexFree, Set.mem_ofPred_eq]
  have hgamma : Real.Gamma (∑ _ : Fin (M + 1), (1 : ℝ)) = (Nat.factorial M : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial M
  have hdensity : (fun x => dirichletChartPDF (fun _ => 1) (Fin.last M) (reindex.symm x)) =
      openSimplexFree.indicator (fun _ => (Nat.factorial M : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ openSimplexFree
    · rw [Set.indicator_of_mem hx, dirichletChartPDF_of_mem _ ((hregion x).2 hx), hgamma]
      simp
    · rw [Set.indicator_of_notMem hx, dirichletChartPDF_of_notMem _ ((hregion x).not.mpr hx)]
  have hsimplex : MeasurableSet (openSimplexFree (M := M)) := by
    rw [← show reindex.symm ⁻¹' dirichletChartRegion (Fin.last M) = openSimplexFree
      from Set.ext hregion]
    exact (isOpen_dirichletChartRegion (Fin.last M)).measurableSet.preimage reindex.symm.measurable
  rw [hratio, ← Measure.map_map (reindex.measurable.comp hcoords) measurable_dirichletNormalize,
    hnormalized, ← Measure.map_map reindex.measurable hcoords,
    map_coords_dirichletMeasure_eq_withDensity (fun _ => zero_lt_one),
    reindex.map_withDensity, hvolume, hdensity, withDensity_indicator hsimplex, withDensity_const]

end BornVolume
