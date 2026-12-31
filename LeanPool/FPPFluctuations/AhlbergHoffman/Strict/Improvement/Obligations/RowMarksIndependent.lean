/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowMarksIndependentAux

/-!
# Independence classes of the block marks

Source: Part V, Section 6.3 ("For all sufficiently large `b`, the parity of `v` and the residue of
`k` modulo a fixed integer greater
than `2l/σ + 2` give a fixed number of independence classes: the supports of distinct tests in each
class are disjoint rectangles.").
Generic probability. Inputs `ξ j` (independent, located at `loc j ∈ ℝ²`), observations `W i k`
measurable with respect to the inputs
within max-distance `l` of `(i d, k σ)`, `0 < d₀ ≤ d`, `σ > 0`. The mark of the block `v` (columns
`v b, …, v b + b - 1`) on the constant row
`k` is `A (v, k) = {t < |block average - mBar|}`. If `M > 2l/σ` and `b d₀ ≥ 2 l` there is a coloring
`col` of the pairs `(v, k)` with `2 M`
colors (parity of `v`, residue of `k` modulo `M`) such that the marks of one color are mutually
independent (`iIndepSet`). Blocks of one
parity are `≥ 2` apart, so their input sets are separated in the first coordinate by `≥ b d - 2l + d
> 0`, and equal blocks on rows
congruent mod `M` and different are separated by `M σ > 2 l` in the second coordinate; functions of
independent inputs in disjoint
index sets are independent (`indep_iSup_of_disjoint`).
Used by `row_concentration` (applying `sparse_path`, with `q = 2M`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The marks of the blocks of one color are independent (Part V, Section 6.3). -/
theorem row_marks_independent.{v} (l σ d₀ d : ℝ) (hl : 0 ≤ l) (hσ : 0 < σ) (hd₀ : 0 < d₀) (hdd : d₀
  ≤ d)
    (M b : ℕ) (hM : 2 * l / σ < M) (hb : 2 * l ≤ (b : ℝ) * d₀) (_hb0 : 0 < b)
    (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    (ι : Type v) (β : ι → Type v) [∀ j, MeasurableSpace (β j)] (ξ : ∀ j, Ω → β j)
    (loc : ι → ℝ × ℝ) (hξm : ∀ j, Measurable (ξ j)) (hξ : iIndepFun ξ P)
    (W : ℤ → ℤ → Ω → ℝ)
    (hW : ∀ i k : ℤ,
      @Measurable Ω ℝ
        (⨆ j ∈ {j : ι | max (|(loc j).1 - (i : ℝ) * d|) (|(loc j).2 - (k : ℝ) * σ|) ≤ l},
          MeasurableSpace.comap (ξ j) inferInstance) inferInstance (W i k))
    (mbar t : ℝ) :
    ∃ col : ℤ × ℤ → Fin (2 * M),
      ∀ r : Fin (2 * M),
        iIndepSet (fun p : {p : ℤ × ℤ // col p = r} =>
          {ω | t < |(∑ i ∈ Finset.Ico (p.val.1 * (b : ℤ)) (p.val.1 * (b : ℤ) + (b : ℤ)),
              W i p.val.2 ω) /
            (b : ℝ) - mbar|}) P := by
  classical
  have hMpos : 0 < M := by
    have h0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast h0
  refine ⟨RowMarksIndependentAux.col M hMpos, fun r => ?_⟩
  let m : ι → MeasurableSpace Ω := fun j => MeasurableSpace.comap (ξ j) inferInstance
  have hle : ∀ j, m j ≤ ‹MeasurableSpace Ω› := fun j => (hξm j).comap_le
  have hind : iIndep m P := (iIndepFun_iff_iIndep (fun j => inferInstance) ξ P).1 hξ
  let S : {p : ℤ × ℤ // RowMarksIndependentAux.col M hMpos p = r} → Set ι :=
    fun p => RowMarksIndependentAux.blockRegion loc l σ d b p.val
  have hS : Pairwise fun p p' => Disjoint (S p) (S p') := fun p p' hpp' =>
    RowMarksIndependentAux.disjoint_blockRegion_of_col_eq loc hσ hd₀ hdd hM hMpos hb
      (fun h => hpp' (Subtype.ext h)) (p.property.trans p'.property.symm)
  have hgroup := WorldLawIndep.iIndep_iSup_of_pairwise_disjoint hle hind S hS
  rw [iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le hgroup fun p => MeasurableSpace.generateFrom_le ?_
  rintro _ rfl
  refine RowMarksIndependentAux.measurableSet_mark (m := ⨆ j ∈ S p, m j) (W · p.val.2) _ _ _ mbar t
    ?_
  intro i hi
  refine (hW i p.val.2).mono (iSup₂_mono' fun j hj => ⟨j, ?_, le_rfl⟩) le_rfl
  exact mem_iUnion₂.2 ⟨i, hi, hj⟩

end AhlbergHoffman.Strict.Improvement
