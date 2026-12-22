/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! The residual bound follows directly from coverage and the checked signs.
Each term at a pentagon key vanishes. At a different key, one term supplies
the strict bound and every other term at that key is nonpositive. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

private theorem sum_nonpos_of_mem (terms : List ℚ) (hn : ∀ x ∈ terms, x ≤ 0) : terms.sum ≤ 0 := by
  induction terms with
  | nil => simp
  | cons a rest ih =>
    exact add_nonpos (hn a (List.mem_cons_self ..))
      (ih fun x hx => hn x (List.mem_cons_of_mem _ hx))

private theorem sum_le_term_of_nonpos (terms : List ℚ) (q : ℚ)
    (hn : ∀ x ∈ terms, x ≤ 0) (hq : q ∈ terms) : terms.sum ≤ q := by
  induction terms with
  | nil => simp at hq
  | cons x rest ih =>
    have hn' : ∀ y ∈ rest, y ≤ 0 := fun y hy => hn y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact add_le_of_nonpos_right (sum_nonpos_of_mem _ hn')
    · exact (add_le_of_nonpos_left (hn _ (List.mem_cons_self ..))).trans (ih hn' hrest)

theorem replayResidualOK_coeffBounds (rows : ReplayTerms)
    (hcover : ∀ K : Pattern, serialize K ∈ rows.map Prod.fst)
    (hcheck : replayResidualOK ReplayPentagon.isPentagon rows = true) :
    (∀ K ∈ P5, coefficient (replayTermsTable rows) K = 0) ∧
      (∀ K ∉ P5, coefficient (replayTermsTable rows) K ≤ -strictSlack) := by
  constructor
  · intro K hK
    rw [coefficient_replayTermsTable, sparseCoefficient]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨p, q⟩, hmem, rfl⟩ := List.mem_map.mp hx
    by_cases hp : p = serialize K
    · subst p
      have bit := (ReplayPentagon.isPentagon_iff K).mpr hK
      have h := List.all_eq_true.mp hcheck _ hmem
      simpa [bit] using h
    · exact ite_eq_right hp
  · intro K hK
    rw [coefficient_replayTermsTable, sparseCoefficient]
    have bit : ReplayPentagon.isPentagon (serialize K) = false :=
      Bool.eq_false_iff.mpr fun h => hK ((ReplayPentagon.isPentagon_iff K).mp h)
    have hrow (q : ℚ) (hq : (serialize K, q) ∈ rows) : q ≤ -strictSlack := by
      have h := List.all_eq_true.mp hcheck _ hq
      simpa [bit] using h
    obtain ⟨⟨p, q⟩, hq, hp⟩ := List.mem_map.mp (hcover K)
    change p = serialize K at hp
    subst p
    refine (sum_le_term_of_nonpos _ q ?_ ?_).trans (hrow q hq)
    · intro x hx
      obtain ⟨⟨p, r⟩, hmem, rfl⟩ := List.mem_map.mp hx
      by_cases h : p = serialize K
      · subst p
        rw [ite_eq_left rfl]
        exact (hrow r hmem).trans (by norm_num [strictSlack, Rat.mkRat_eq_div])
      · simp [h]
    · exact List.mem_map.mpr ⟨(serialize K, q), hq, by simp⟩

universe u

theorem mainInequality_of_stagedMerge_support
    (objective : ReplayTerms) (degree blocks : List (ℚ × ReplayTerms)) (residual : ReplayTerms)
    (hcover : ∀ K : Pattern, serialize K ∈ residual.map Prod.fst)
    (hmerge : ReplayCoefficientsEq (combinedReplayTerms objective degree blocks) residual)
    (hcheck : replayResidualOK ReplayPentagon.isPentagon residual = true)
    (hobjective : ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ), w ≠ 0 →
      evaluate (replayTermsTable objective) (fun K => tK K H w D) = objectiveExpansion H w D)
    (hdegree : ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ), 0 < D →
      (degree.map (fun (q, l) => (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w
        D))).sum = 0)
    (hblocks : ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ), 0 < D → H.maxDegree ≤ D → w ≠ 0 →
      0 ≤ (blocks.map (fun (q, l) => (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w
        D))).sum) :
    MainInequality.{u} := by
  obtain ⟨hp5, hslack⟩ := replayResidualOK_coeffBounds residual hcover hcheck
  refine mainInequality_of_replay _ _ (degree.map fun (q, l) => (q, replayTermsTable l))
    (blocks.map fun (q, l) => (q, replayTermsTable l)) ?_ hp5 hslack hobjective ?_ ?_
  · intro K
    simp only [List.map_map, Function.comp_def, coefficient_replayTermsTable, ← hmerge
      (serialize K),
      sparseCoefficient_combinedReplayTerms]
  · intro V _ _ H _ w D hD
    simpa only [List.map_map, Function.comp_def] using hdegree H w D hD
  · intro V _ _ H _ w D hD hmax hw
    simpa only [List.map_map, Function.comp_def] using hblocks H w D hD hmax hw

end EN.Certificate
