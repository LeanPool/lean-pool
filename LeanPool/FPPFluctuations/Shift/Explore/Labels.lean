/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Explore.Search
import LeanPool.FPPFluctuations.Strip.Metric

/-! Strict labels off the source ties and the neighboring-cell description of conflicts. -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric


namespace FPPFluctuations.Shift

open Strip

/-- Label a cell by its least original arrival time, choosing A in the strict A case. -/
def explorationLab {m M : ℝ} (Fr : Frame m M) (c : ℝ) (i : ℤ × ℤ) : Bool :=
  decide (explorationCellTime M Fr.σ Fr.n (pt 0 Fr.a) i <
    explorationCellTime M Fr.σ Fr.n (pt 0 Fr.b) i + c)

theorem explorationLab_typeA {m M : ℝ} (Fr : Frame m M) (c : ℝ) (i : ℤ × ℤ)
    (hi : relevantCell Fr.n i) (hl : explorationLab Fr c i = true) :
    ∃ x ∈ cellK Fr.n i, Fr.IsTypeA c x := by
  have hn := zero_le_one.trans Fr.one_le_n
  obtain ⟨x, hx, he⟩ :=
    exploration_cellTime_attain Fr.bounds _ (pt_zero_mem_strip hn Fr.a) hi
  refine ⟨x, hx, ?_⟩
  have hlt := of_decide_eq_true hl
  change stripDist M Fr.σ Fr.n (pt 0 Fr.a) x < stripDist M Fr.σ Fr.n (pt 0 Fr.b) x + c
  rw [he]
  exact hlt.trans_le (add_le_add (exploration_cellTime_le Fr.bounds _ (pt_zero_mem_strip hn Fr.b)
    hx) le_rfl)

theorem explorationLab_typeB {m M : ℝ} (Fr : Frame m M) (c : ℝ) (i : ℤ × ℤ)
    (hi : relevantCell Fr.n i) (hl : explorationLab Fr c i = false)
    (ht : explorationCellTime M Fr.σ Fr.n (pt 0 Fr.a) i ≠
      explorationCellTime M Fr.σ Fr.n (pt 0 Fr.b) i + c) :
    ∃ x ∈ cellK Fr.n i, Fr.IsTypeB c x := by
  have hn := zero_le_one.trans Fr.one_le_n
  obtain ⟨x, hx, he⟩ :=
    exploration_cellTime_attain Fr.bounds _ (pt_zero_mem_strip hn Fr.b) hi
  refine ⟨x, hx, ?_⟩
  have hlt := lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hl)) ht.symm
  change stripDist M Fr.σ Fr.n (pt 0 Fr.b) x + c < stripDist M Fr.σ Fr.n (pt 0 Fr.a) x
  rw [he]
  exact hlt.trans_le (exploration_cellTime_le Fr.bounds _ (pt_zero_mem_strip hn Fr.a) hx)

theorem explorationLab_eq_source {m M : ℝ} (Fr : Frame m M) (c : ℝ)
    (p : ExplorationIndex Fr.n × Bool)
    (ht : explorationCellTime M Fr.σ Fr.n (pt 0 Fr.a) p.1 ≠
      explorationCellTime M Fr.σ Fr.n (pt 0 Fr.b) p.1 + c)
    (hmin : explorationScore M Fr.σ Fr.a Fr.b c p ≤
      explorationScore M Fr.σ Fr.a Fr.b c (p.1, !p.2)) :
    explorationLab Fr c p.1 = p.2 := by
  rcases p with ⟨i, l⟩
  cases l
  · have hle : explorationCellTime M Fr.σ Fr.n (pt 0 Fr.b) i + c ≤
        explorationCellTime M Fr.σ Fr.n (pt 0 Fr.a) i := by
      simpa [explorationScore, explorationSource, explorationOffset] using hmin
    exact decide_eq_false (not_lt_of_ge hle)
  · have hle : explorationCellTime M Fr.σ Fr.n (pt 0 Fr.a) i ≤
        explorationCellTime M Fr.σ Fr.n (pt 0 Fr.b) i + c := by
      simpa [explorationScore, explorationSource, explorationOffset] using hmin
    exact decide_eq_true (lt_of_le_of_ne hle ht)

private theorem exploration_shift_cell (i : ℤ × ℤ) :
    (fun x => pt 0 1 + x) '' Array.cell i = Array.cell (i + (0, 1)) := by
  let w := pt 0 1
  have hwlon : Pt.lon w = 0 := by simp [w, pt]
  have hwtr : Pt.tr w 0 = 1 := by simp [w, pt, Pt.tr_mk, EuclideanSpace.single]
  change (fun x => w + x) '' Array.cell i = _
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Array.cell, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Int.cast_add,
      Int.cast_one, add_zero, Pt.lon_add, Pt.tr_add, PiLp.add_apply, hwlon,
      hwtr, zero_add, mem_Ico] at hx ⊢
    exact ⟨hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
  · intro hy
    refine ⟨y - w, ?_, by abel_nf⟩
    simp only [Array.cell, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Int.cast_add,
      Int.cast_one, add_zero, Pt.lon_sub, Pt.tr_sub, PiLp.sub_apply, hwlon,
      hwtr, sub_zero, mem_Ico] at hy ⊢
    exact ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2]⟩

theorem exploration_relevant_add_step {n : ℝ} (i : ExplorationIndex n) (l : Bool) :
    relevantCell n (if l then i.val + (0, 1) else i.val) := by
  cases l
  · exact i.property
  simp only [ite_true]
  obtain ⟨x, hx, hs⟩ := i.property
  refine ⟨pt 0 1 + x, ?_, ?_⟩
  · rw [mem_cthickening_iff, ← exploration_shift_cell, infEDist_image (isometry_add_left _)]
    exact mem_cthickening_iff.mp hx
  · simpa [strip, Pt.lon_add, pt] using hs

theorem exploration_dest_conflict (lab : ℤ × ℤ → Bool) {i j : ℤ × ℤ}
    (hne : j ≠ i) (he : dest lab j = dest lab i) :
    lab (i + (0, 1)) ≠ lab i ∨ lab (i - (0, 1)) ≠ lab i := by
  unfold dest at he
  cases hi : lab i <;> cases hj : lab j
  · exact (hne (by simpa only [hi, hj, Bool.false_eq_true, ite_false] using he)).elim
  · right
    have hji : j + (0, 1) = i := by
      simpa only [hi, hj, Bool.false_eq_true, ite_false, ite_true] using he
    have hj' : j = i - (0, 1) := eq_sub_of_add_eq hji
    rw [← hj', hj]
    decide
  · left
    have hj' : j = i + (0, 1) := by
      simpa only [hi, hj, Bool.false_eq_true, ite_false, ite_true] using he
    rw [← hj', hj]
    decide
  · exact (hne (by simpa [hi, hj] using he)).elim

end FPPFluctuations.Shift
