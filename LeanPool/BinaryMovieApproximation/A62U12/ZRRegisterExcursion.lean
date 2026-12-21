/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZQCensoredVisit

/-! Disintegration of an entrance-indexed *entire timed visit* at the register
row of CP2. Includes nonnegative observables without any cut on the jump count. -/

@[expose] public section
noncomputable section
namespace A62U12.Stopped
open A62U12.Palm MeasureTheory Set
open scoped ENNReal
variable {W M L : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  {Y : Type*} [MeasurableSpace Y]
/-- Readout measure of one machine visit, mixing conditioned branch laws over entrance states. -/
def visit (A : Machine W M L X) (u : W) (O : (l : L) → Readout (X (A.mark u) l) Y) :
    Measure Y := ∑ l, mixture (A.entry u l) (conditioned (A.D (A.mark u) l) (O l))
/-- Measure obtained by pooling marked stopped paths over the original branch entrance weights. -/
def markedPool (A : Machine W M L X) (m : M) (O : (l : L) → Readout (X m l) Y) :
    Measure Y := ∑ l, mixture (A.D m l).a (weighted (A.D m l) (O l))

theorem register_visit_law (A : Machine W M L X) (u : W)
    (O : (l : L) → Readout (X (A.mark u) l) Y)
    (hO : ∀ l n i v, Measurable (O l n i v)) :
    IsProbabilityMeasure (visit A u O) ∧
      ENNReal.ofReal (A.p (A.mark u)) • visit A u O = markedPool A (A.mark u) O := by
  have hp := A.ppos (A.mark u)
  have ep (l : L) (i : X (A.mark u) l) : 0 ≤ A.entry u l i :=
    div_nonneg (mul_nonneg ((A.D _ _).startNonneg i) ((A.D _ _).pos i).le) hp.le
  constructor
  · constructor
    have un (l : L) (i : X (A.mark u) l) : conditioned (A.D _ l) (O l) i univ = 1 :=
      (conditioned_probability _ _ (hO l) i).measure_univ
    simp only [visit,mixture,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,un,mul_one]
    simp only [←ENNReal.ofReal_sum_of_nonneg (fun i _ => ep _ i),
      ←ENNReal.ofReal_sum_of_nonneg (fun l _ => Finset.sum_nonneg (fun i _ => ep l i)),
      A.entry_law, ENNReal.ofReal_one]
  · unfold visit markedPool mixture
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro i _
    rw [←from_change_of_law (A.D _ l) (O l) i,smul_smul,smul_smul,
      ←ENNReal.ofReal_mul hp.le,←ENNReal.ofReal_mul ((A.D _ _).startNonneg i)]
    congr 2; unfold Machine.entry Branch.start; field_simp [hp.ne']

/-- Includes actual work (choose the jump count reported by O), however large.
No integrability or prior equality of expected counts is postulated. -/
theorem register_visit_work (A : Machine W M L X) (u : W)
    (O : (l : L) → Readout (X (A.mark u) l) Y)
    (hO : ∀ l n i v, Measurable (O l n i v)) (f : Y → ℝ≥0∞) :
    ENNReal.ofReal (A.p (A.mark u)) * (∫⁻ y, f y ∂visit A u O) =
      ∫⁻ y, f y ∂markedPool A (A.mark u) O := by
  rw [←(register_visit_law A u O hO).2,lintegral_smul_measure]; rfl
end A62U12.Stopped
