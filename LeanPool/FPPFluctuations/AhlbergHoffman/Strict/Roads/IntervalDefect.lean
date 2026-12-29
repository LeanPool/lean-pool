/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.IntegerPrimitive
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.PeriodDefect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.OccurrenceCost

/-! # Nonnegative defect on arbitrary forward occurrence intervals

A selected subinterval pays no
more defect than any containing interval. This is proved pointwise before
integrating and does not require an integrable individual edge weight.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

/-- Total edge cost on a real interval, weighted by the fraction of each edge traversed. -/
def fractionalOccurrenceCost (ω : Config) (p : ParametrizedWalk) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc ⌊a⌋ ⌈b⌉, occurrenceOverlap a b k *
    (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)

/-- Signed accumulated edge cost along the parametrized walk at integer occurrence indices. -/
def costPrimitive (ω : Config) (p : ParametrizedWalk) : ℤ → ℝ :=
  integerPrimitive (fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ))

/-- Fractional edge cost minus the potential increment over the same real interval. -/
def intervalDefect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (p : ParametrizedWalk) (a b : ℝ) : ℝ :=
  fractionalOccurrenceCost ω p a b - (occurrencePotential B ω p b - occurrencePotential B ω p a)

/-- Affine interpolation of accumulated edge cost minus vertex potential along the walk. -/
def defectPrimitive (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (p : ParametrizedWalk) : ℝ → ℝ :=
  interpolateSequence (fun k => costPrimitive ω p k - B ω 0 (p.val.1 k))

theorem fractionalOccurrenceCost_eq_primitive (ω : Config) (p : ParametrizedWalk)
    {a b : ℝ} (hab : a ≤ b) :
    fractionalOccurrenceCost ω p a b =
      interpolateSequence (costPrimitive ω p) b - interpolateSequence (costPrimitive ω p) a := by
  have he (k : ℤ) : costPrimitive ω p (k + 1) - costPrimitive ω p k =
      (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) := by
    unfold costPrimitive
    rw [integerPrimitive_add_one]
    ring
  simpa only [he, fractionalOccurrenceCost] using sum_occurrenceOverlap_sub (costPrimitive ω p) hab

theorem intervalDefect_eq_primitive (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (p : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b) :
    intervalDefect B ω p a b = defectPrimitive B ω p b - defectPrimitive B ω p a := by
  rw [intervalDefect, fractionalOccurrenceCost_eq_primitive ω p hab]
  simp only [defectPrimitive, interpolateSequence_sub_sequence, occurrencePotential]
  ring

theorem monotone_defectPrimitive {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    {ω : Config} {p : ParametrizedWalk}
    (hB : ∀ k, B ω 0 (p.val.1 (k + 1)) - B ω 0 (p.val.1 k) ≤
      (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) :
    Monotone (defectPrimitive B ω p) := by
  apply monotone_interpolateSequence
  apply monotone_int_of_le_succ
  intro k
  unfold costPrimitive
  rw [integerPrimitive_add_one]
  linarith only [hB k]

theorem intervalDefect_nonneg {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    {ω : Config} {p : ParametrizedWalk}
    (hB : ∀ k, B ω 0 (p.val.1 (k + 1)) - B ω 0 (p.val.1 k) ≤
      (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ intervalDefect B ω p a b := by
  rw [intervalDefect_eq_primitive B ω p hab]
  exact sub_nonneg.2 (monotone_defectPrimitive hB hab)

theorem intervalDefect_mono {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    {ω : Config} {p : ParametrizedWalk}
    (hB : ∀ k, B ω 0 (p.val.1 (k + 1)) - B ω 0 (p.val.1 k) ≤
      (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ))
    {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    intervalDefect B ω p a b ≤ intervalDefect B ω p c d := by
  rw [intervalDefect_eq_primitive B ω p hab,
    intervalDefect_eq_primitive B ω p (hca.trans (hab.trans hbd))]
  exact sub_le_sub (monotone_defectPrimitive hB hbd) (monotone_defectPrimitive hB hca)

theorem intervalDefect_add (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (p : ParametrizedWalk) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalDefect B ω p a b + intervalDefect B ω p b c = intervalDefect B ω p a c := by
  rw [intervalDefect_eq_primitive B ω p hab, intervalDefect_eq_primitive B ω p hbc,
    intervalDefect_eq_primitive B ω p (hab.trans hbc)]
  ring

theorem ae_all_intervalDefect_nonneg {P : Measure Config} {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B) :
    ∀ᵐ ω ∂P, ∀ (p : ParametrizedWalk) (a b : ℝ), a ≤ b → 0 ≤ intervalDefect B ω p a b := by
  filter_upwards [hB.ae_edge_domination] with ω hω
  intro p a b hab
  exact intervalDefect_nonneg (fun k => (le_abs_self _).trans (hω _ _ (p.property.1 k))) hab

theorem periodDefect_eq_intervalDefect {P : Measure Config} [IsProbabilityMeasure P]
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample)) (i : ℤ) :
    periodDefect B R q i = intervalDefect B q.1 (R.rule q)
      (cutParameter (R.rule q) i) (cutParameter (R.rule q) (i + 1)) := rfl

theorem sum_periodDefect_eq_intervalDefect {P : Measure Config} [IsProbabilityMeasure P]
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample)) {a b : ℤ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc a b, periodDefect B R q i) = intervalDefect B q.1 (R.rule q)
      (cutParameter (R.rule q) a) (cutParameter (R.rule q) (b + 1)) := by
  have he (i : ℤ) : periodDefect B R q i =
      defectPrimitive B q.1 (R.rule q) (cutParameter (R.rule q) (i + 1)) -
        defectPrimitive B q.1 (R.rule q) (cutParameter (R.rule q) i) := by
    rw [periodDefect_eq_intervalDefect, intervalDefect_eq_primitive B q.1 (R.rule q)
      (monotone_cutParameter (R.rule q) (by norm_num))]
  simp_rw [he]
  rw [intervalDefect_eq_primitive B q.1 (R.rule q)
    (monotone_cutParameter (R.rule q) (by exact_mod_cast (show a ≤ b + 1 by omega)))]
  simpa only [Int.cast_add, Int.cast_one] using
    sum_Icc_telescope (fun i : ℤ => defectPrimitive B q.1 (R.rule q) (cutParameter (R.rule q) i))
      hab

theorem intervalDefect_le_sum_periodDefect {P : Measure Config} [IsProbabilityMeasure P]
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample))
    (hB : ∀ k, B q.1 0 ((R.rule q).val.1 (k + 1)) - B q.1 0 ((R.rule q).val.1 k) ≤
      (q.1 ⟨s((R.rule q).val.1 k, (R.rule q).val.1 (k + 1)), (R.rule q).property.1 k⟩ : ℝ))
    {a b : ℤ} (hab : a ≤ b) {u v : ℝ} (huv : u ≤ v)
    (hu : cutParameter (R.rule q) a ≤ u) (hv : v ≤ cutParameter (R.rule q) (b + 1)) :
    intervalDefect B q.1 (R.rule q) u v ≤ ∑ i ∈ Finset.Icc a b, periodDefect B R q i := by
  rw [sum_periodDefect_eq_intervalDefect B R q hab]
  exact intervalDefect_mono hB hu huv hv

end AhlbergHoffman.Strict.Roads
