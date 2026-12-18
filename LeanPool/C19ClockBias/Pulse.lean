/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.FiniteRegion

/-! # A transient error with either sign survives spatial summation

Two choices of initial velocity give the same observed value at every site.
Their errors relative to the forward energy have opposite signs. The initial
layer is constructed explicitly and only the native update runs thereafter.
-/

@[expose] public section

noncomputable section
namespace Dent.Dynamic
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open LeanEinstein.Stage2 (nativeEnergy)

/-- Unit material pulse on a flat substrate. -/
def crest : Duo := ⟨fun i => if i = O then 1 else 0, fun _ => 0, fun _ => 19⟩
/-- First layer preparing the parameterized material increment. -/
def older (t : ℝ) : Duo :=
  ⟨fun i => 2*crest.p i + (h:ℂ)^2 * left crest i - t*crest.p i,
    fun _ => 0, fun _ => 19⟩
/-- Layer determined by the first two layers. -/
def after (t) := tick (older t) crest

theorem only_origin {i} (a : i ≠ O) : EqualAt crest quiet i := by
  simp [EqualAt, crest, quiet, a]

theorem velocity (t i) :
    (after t).p i = t*crest.p i ∧ (after t).u i = 0 := by
  constructor
  · simp only [after, tick, older]; ring
  · simp [after, tick, older, right, ap, probe, crest, area, lap, scalarC19Laplacian]

theorem flat (i) : lap crest.c i = 0 ∧ grad crest.c i = 0 := by
  simp [lap, scalarC19Laplacian, grad, crest, wt]

theorem working : lap (area (row crest)) O = 456 := by
  rw [mean_lap]
  norm_num [area, row, crest, face0]

theorem response (t) :
    (after t).c O = 19 - (409:ℂ)/6859 ∧ loading crest O = 409 := by
  have a : area (probe crest) O = 0 := by simp [area, probe, crest]
  constructor
  · change 2 * crest.c O - (older t).c O + (h:ℂ)^2 * reaction crest O = _
    rw [reaction, ac, working, show (row crest).c = crest.c by rfl,(flat O).1]
    norm_num [older, row, crest, h, wt, Complex.normSq_apply]
  · rw [loading, working, a]
    norm_num [area, row, crest, wt, Complex.normSq_apply]

theorem blank (t) {i} (a : i ≠ O) :
    (after t).c i = 19 ∧ loading crest i = 0 := by
  have e : area (row crest) i = 0 := by simp [area, row, crest, a]
  have u : area (probe crest) i = 0 := by simp [area, probe, crest]
  constructor
  · change 2 * crest.c i - (older t).c i + (h:ℂ)^2 * reaction crest i = _
    rw [reaction, ac, show (row crest).c = crest.c by rfl,(flat i).1]
    norm_num [older, row, crest, a, wt, Complex.normSq_apply]
  · rw [loading, e, u]; simp [crest, a, wt]

/-- Signed difference between the measured source and native site energy. -/
def gap (t : ℝ) (i : Site) :=
  excess (history (older t) crest) 0 i

theorem at_site (t : ℝ) (i) :
    gap t i - edge crest i =
    loading crest i/2 - motion crest (after t) i - stored crest (after t) i +
      (powerAt crest i)^2/2 := by
  have a := space crest (after t) i
  have b : observed (older t) crest (after t) i = loading crest i := readout _ _ _
  change observed (older t) crest (after t) i -
    nativeEnergy (fields crest) (fields (after t)) i - edge crest i = _
  linarith only [a, b]

theorem exact_gap (t : ℝ) :
    gap t O - edge crest O =
      409/2 - 361/2*(t-1)^2 - 409^2/(2*361^2) - 1/4 := by
  rw [at_site,(response t).2, motion, stored,(flat O).2,(response t).1,
    (velocity t O).1,(velocity t O).2]
  norm_num [powerAt, crest, wt, h, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  ring

theorem away (t : ℝ) {i} (a : i ≠ O) : gap t i - edge crest i = 0 := by
  rw [at_site,(blank t a).2, motion, stored,(flat i).2,(blank t a).1,
    (velocity t i).1,(velocity t i).2]
  norm_num [powerAt, crest, wt, a, Complex.normSq_apply]

theorem all_sites (t : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    sumAt r (gap t) =
      409/2 - 361/2*(t-1)^2 - 409^2/(2*361^2) - 1/4 := by
  have o : inside 0 O := fun i => by simp [O]
  have a : ∑ i ∈ enclosure r, edge crest i = 0 := by
    have material {i} (hi : i ≠ O) : crest.p i = 0 ∧ crest.u i = 0 :=
      ⟨(only_origin hi).1, (only_origin hi).2.1⟩
    apply zero_edge
    intro i _ j hj
    constructor
    · apply material
      rintro rfl
      exact hj ((mem_box _ _).mpr (inc (outer o j) hr))
    · apply material
      intro z
      exact hj (z.symm ▸ (mem_box _ _).mpr (inc o (by omega)))
  rw [sumAt, ← sub_zero (∑ i ∈ enclosure r, gap t i), ← a, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem O ((mem_box _ _).mpr (inc o (by omega)))
    (fun i _ hi => away t hi), exact_gap]

/-- Identical source readings can overestimate or underestimate total energy. -/
theorem opposite (r : ℕ) (hr : 1 ≤ r) :
    (∀ t, Stage1.FreelyEvolves h (fun n => fields (history (older t) crest n))) ∧
    (∀ i, observed (older 0) crest (after 0) i = observed (older (-1)) crest (after (-1)) i) ∧
    0 < sumAt r (gap 0) ∧ sumAt r (gap (-1)) < 0 := by
  refine ⟨fun t => coupled_free _ _, fun i => (readout _ _ _).trans (readout _ _ _).symm,?_⟩
  rw [all_sites _ _ hr, all_sites _ _ hr]; norm_num

end Dent.Dynamic
