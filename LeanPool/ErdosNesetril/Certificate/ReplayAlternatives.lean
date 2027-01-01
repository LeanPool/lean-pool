/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Alternative assembly statements for complete and staged coefficient replays. -/

@[expose] public section

namespace EN.Certificate

universe u

/-- A successful exact merge and sign check yield the residual data needed
by the unconditional argument. -/
theorem replayResidual_assembly (comparison : PatternKey → PatternKey → Bool)
    (isPentagon : PatternKey → Bool) (objective : ReplayTerms)
    (degree blocks : List (ℚ × ReplayTerms))
    (catalogue : List PatternKey) (rows : ReplayTerms)
    (hcatalogue : ∀ K : Pattern, serialize K ∈ catalogue)
    (hkeys : rows.map Prod.fst = catalogue) (hnd : catalogue.Nodup)
    (hmerge : replayCollect comparison (combinedReplayTerms objective degree blocks) = rows)
    (hpentagon : ∀ K : Pattern, isPentagon (serialize K) = true ↔ K ∈ P5)
    (hcheck : replayResidualOK isPentagon rows = true) :
    (∀ K : Pattern, coefficient (replayTermsTable rows) K =
      coefficient (replayTermsTable objective) K +
        (degree.map (fun (q, l) => q * coefficient (replayTermsTable l) K)).sum +
        (blocks.map (fun (q, l) => q * coefficient (replayTermsTable l) K)).sum) ∧
    (∀ K ∈ P5, coefficient (replayTermsTable rows) K = 0) ∧
    (∀ K ∉ P5, coefficient (replayTermsTable rows) K ≤ -strictSlack) := by
  refine ⟨?_, replayResidualOK_bounds isPentagon rows _ ?_ hpentagon hcheck⟩
  · intro K
    simp only [coefficient_replayTermsTable, ← hmerge, coefficient_replayCollect,
      sparseCoefficient_combinedReplayTerms]
  · exact replayResidual_coverage catalogue rows hcatalogue hkeys hnd

/-- Compare the final staged residual with the checked objective, degree and
square terms, then verify each residual sign. -/
theorem replayResidual_of_stagedMerge
    (objective : ReplayTerms) (degree blocks : List (ℚ × ReplayTerms))
    (catalogue : List PatternKey) (rows : ReplayTerms)
    (hcatalogue : ∀ K : Pattern, serialize K ∈ catalogue)
    (hkeys : rows.map Prod.fst = catalogue) (hnd : catalogue.Nodup)
    (hmerge : ReplayCoefficientsEq (combinedReplayTerms objective degree blocks) rows)
    (hcheck : replayResidualOK ReplayPentagon.isPentagon rows = true) :
    (∀ K : Pattern, coefficient (replayTermsTable rows) K =
      coefficient (replayTermsTable objective) K +
        (degree.map (fun (q, l) => q * coefficient (replayTermsTable l) K)).sum +
        (blocks.map (fun (q, l) => q * coefficient (replayTermsTable l) K)).sum) ∧
    (∀ K ∈ P5, coefficient (replayTermsTable rows) K = 0) ∧
    (∀ K ∉ P5, coefficient (replayTermsTable rows) K ≤ -strictSlack) := by
  refine ⟨?_, replayResidualOK_bounds _ rows _
    (replayResidual_coverage catalogue rows hcatalogue hkeys hnd) ReplayPentagon.isPentagon_iff
      hcheck⟩
  intro K
  simp only [coefficient_replayTermsTable, ← hmerge (serialize K),
    sparseCoefficient_combinedReplayTerms]

/-- Assemble the weighted loss inequality after the component replays and
the exact staged residual checks. -/
theorem mainInequality_of_stagedMerge
    (objective : ReplayTerms) (degree blocks : List (ℚ × ReplayTerms))
    (catalogue : List PatternKey) (residual : ReplayTerms)
    (hcatalogue : ∀ K : Pattern, serialize K ∈ catalogue)
    (hkeys : (residual.map Prod.fst).Perm catalogue) (hnd : catalogue.Nodup)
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
  obtain ⟨hid, hp5, hslack⟩ := replayResidual_of_stagedMerge objective degree blocks
    (residual.map Prod.fst) residual (fun K => hkeys.mem_iff.mpr (hcatalogue K)) rfl
    (hkeys.nodup_iff.mpr hnd) hmerge hcheck
  exact mainInequality_of_replay _ _
    (degree.map fun (q, l) => (q, replayTermsTable l))
    (blocks.map fun (q, l) => (q, replayTermsTable l))
    (by simpa only [List.map_map, Function.comp_def] using hid)
    hp5 hslack hobjective
    (by
      intro V _ _ H _ w D hD
      simpa only [List.map_map, Function.comp_def] using hdegree H w D hD)
    (by
      intro V _ _ H _ w D hD hmax hw
      simpa only [List.map_map, Function.comp_def] using hblocks H w D hD hmax hw)

/-- Combine the replayed objective, degree identities, positive square
contributions and exact residual rows. -/
theorem mainInequality_of_replayTerms
    (comparison : PatternKey → PatternKey → Bool) (objective : ReplayTerms)
    (degree blocks : List (ℚ × ReplayTerms))
    (catalogue : List PatternKey) (residual : ReplayTerms)
    (hcatalogue : ∀ K : Pattern, serialize K ∈ catalogue)
    (hkeys : residual.map Prod.fst = catalogue) (hnd : catalogue.Nodup)
    (hmerge : replayCollect comparison (combinedReplayTerms objective degree blocks) = residual)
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
  exact mainInequality_of_stagedMerge objective degree blocks catalogue residual hcatalogue
    (List.Perm.of_eq hkeys) hnd (replayCoefficientsEq_collect comparison _ _ hmerge)
    hcheck hobjective hdegree hblocks

end EN.Certificate
