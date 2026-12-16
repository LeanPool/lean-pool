/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Defs
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Removing crossing cells from a finite family of line segments -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open scoped ENNReal

namespace FPPFluctuations.Fast

/-- Left and right parameters of the trimmed cell at position `j`. -/
noncomputable def fastCellLeft (N j : ℕ) (ε : ℝ) : ℝ := ((j : ℝ) + ε) / N
/-- Right endpoint of a scaled fast-cell interval after allowing the tolerance `ε`. -/
noncomputable def fastCellRight (N j : ℕ) (ε : ℝ) : ℝ := ((j : ℝ) + 1 - ε) / N

/-- The trimmed subsegment of the `j`-th cell. -/
noncomputable def fastCell (a d : Pt 1) (N j : ℕ) (ε : ℝ) : Set (Pt 1) :=
  AffineMap.lineMap a d '' Icc (fastCellLeft N j ε) (fastCellRight N j ε)

theorem fast_cell_eq_segment (a d : Pt 1) {N j : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2) :
    fastCell a d N j ε =
      segment ℝ (AffineMap.lineMap a d (fastCellLeft N j ε))
        (AffineMap.lineMap a d (fastCellRight N j ε)) := by
  have h : fastCellLeft N j ε ≤ fastCellRight N j ε := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    linarith
  rw [fastCell, ← segment_eq_Icc h, image_segment]

theorem fast_cell_subset_segment {a d : Pt 1} {N j : ℕ} (hj : j < N) {ε : ℝ}
    (hε : 0 ≤ ε) : fastCell a d N j ε ⊆ segment ℝ a d := by
  rw [fastCell, segment_eq_image_lineMap]
  apply image_mono
  intro t ht
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hlo : 0 ≤ fastCellLeft N j ε := div_nonneg (by positivity) hN.le
  have hhi : fastCellRight N j ε ≤ 1 := by
    apply (div_le_one hN).mpr
    have hc : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    linarith only [hc, hε]
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

private theorem fast_cell_subset_line (a d : Pt 1) (N j : ℕ) (ε : ℝ) :
    fastCell a d N j ε ⊆ line[ℝ, a, d] := by
  rintro x ⟨t, _, rfl⟩
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private theorem fast_cell_disjoint {a d : Pt 1} (had : a ≠ d)
    {N j l : ℕ} (hN : 0 < N) (hjl : j ≠ l) {ε : ℝ} (hε : 0 < ε) :
    Disjoint (fastCell a d N j ε) (fastCell a d N l ε) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have haux {i k : ℕ} (hik : i < k) : fastCellRight N i ε < fastCellLeft N k ε := by
    apply div_lt_div_of_pos_right _ hN'
    have hcast : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    linarith only [hcast, hε]
  rw [fastCell, fastCell, disjoint_image_iff]
  · apply Set.disjoint_left.mpr
    intro t htj htl
    rcases lt_or_gt_of_ne hjl with hjl | hlj
    · exact (not_lt_of_ge (htl.1.trans htj.2)) (haux hjl)
    · exact (not_lt_of_ge (htj.1.trans htl.2)) (haux hlj)
  · intro t u he
    have hdist := congrArg (dist (AffineMap.lineMap a d t)) he
    simp only [dist_self, dist_lineMap_lineMap] at hdist
    exact dist_eq_zero.mp ((mul_eq_zero.mp hdist.symm).resolve_right (dist_ne_zero.mpr had))

/-- A cell is retained if it meets no other supporting line. -/
def FastCellClear {ι : Type} (a d : ι → Pt 1) (N : ℕ) (ε : ℝ) (i : ι) (j : Fin N) : Prop :=
  ∀ l, l ≠ i → Disjoint (fastCell (a i) (d i) N j ε) (line[ℝ, a l, d l] : Set (Pt 1))

/-- The retained cells are disjoint, including their boundaries. -/
theorem fast_clear_cells_disjoint {ι : Type} (a d : ι → Pt 1) (had : ∀ i, a i ≠ d i)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    Pairwise (Function.onFun Disjoint fun ij : {ij : ι × Fin N // FastCellClear a d N ε ij.1 ij.2}
      =>
      fastCell (a ij.val.1) (d ij.val.1) N ij.val.2 ε) := by
  intro i j hij
  by_cases he : i.val.1 = j.val.1
  · have hne : (i.val.2 : ℕ) ≠ j.val.2 := by
      intro hh
      exact hij (Subtype.ext (Prod.ext he (Fin.ext hh)))
    rcases i with ⟨⟨i, k⟩, _⟩
    rcases j with ⟨⟨j, l⟩, _⟩
    change i = j at he
    subst j
    exact fast_cell_disjoint (had i) hN hne hε
  · exact (i.property _ (Ne.symm he)).mono_right
      (fast_cell_subset_line _ _ _ _ _)

/-- On each line, at most one cell is lost per other line. -/
theorem fast_bad_cell_card {ι : Type} [Fintype ι] (a d : ι → Pt 1)
    (had : ∀ i, a i ≠ d i) (hline : Function.Injective fun i => line[ℝ, a i, d i])
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (i : ι)
    [DecidablePred fun j : Fin N => ¬FastCellClear a d N ε i j] :
    (Finset.univ.filter fun j => ¬FastCellClear a d N ε i j).card ≤ Fintype.card ι := by
  classical
  rw [← Fintype.card_subtype]
  let Bad := {j : Fin N // ¬FastCellClear a d N ε i j}
  have hw (j : Bad) : ∃ l : ι, l ≠ i ∧ ∃ x ∈ fastCell (a i) (d i) N j.val ε,
      x ∈ line[ℝ, a l, d l] := by
    have h := j.property
    unfold FastCellClear at h
    push Not at h
    obtain ⟨l, hli, hl⟩ := h
    rw [Set.disjoint_left, not_forall] at hl
    obtain ⟨x, hx⟩ := hl
    push Not at hx
    exact ⟨l, hli, x, hx.1, hx.2⟩
  choose f hf x hx hxl using hw
  refine Fintype.card_le_of_injective f ?_
  intro j l he
  have hxeq : x j = x l := by
    by_contra hne
    have hj₁ := fast_cell_subset_line _ _ _ _ _ (hx j)
    have hl₁ := fast_cell_subset_line _ _ _ _ _ (hx l)
    have hl₂ : x l ∈ line[ℝ, a (f j), d (f j)] := he.symm ▸ hxl l
    have h₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne hj₁ hl₁ hne
    have h₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne (hxl j) hl₂ hne
    exact hf j (hline (h₂.symm.trans h₁))
  by_contra hne
  have hdiff : (j.val : ℕ) ≠ l.val := fun he => hne (Subtype.ext (Fin.ext he))
  exact Set.disjoint_left.mp (fast_cell_disjoint (had i) hN hdiff hε) (hx j) (hxeq ▸ hx l)

end FPPFluctuations.Fast
