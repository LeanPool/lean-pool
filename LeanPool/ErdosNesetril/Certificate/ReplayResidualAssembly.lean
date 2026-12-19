/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayResidual
public import LeanPool.ErdosNesetril.Certificate.ReplaySparse

/-! Sum the checked lists of rational terms and relate the merged residual
rows to the coefficient identity. -/

@[expose] public section

namespace EN.Certificate

/-- A finite list of canonical pattern keys paired with exact rational coefficients. -/
abbrev ReplayTerms := List (PatternKey × ℚ)

/-- Accumulate a finite list of weighted pattern rows into its sparse coefficient table. -/
def replayTermsTable (rows : ReplayTerms) : CoefficientTable :=
  rows.foldl addSparseTerm ∅

theorem coefficient_replayTermsTable (rows : ReplayTerms) (p : Pattern) :
    coefficient (replayTermsTable rows) p = sparseCoefficient (serialize p) rows := by
  exact getD_sparseSum rows (serialize p)

/-- Multiply each rational coefficient in the replay terms by a common factor. -/
def scaleReplayTerms (q : ℚ) (rows : ReplayTerms) : ReplayTerms :=
  rows.map fun (p, r) => (p, q * r)

/-- Combine the objective, degree identities and square terms for the residual check. -/
def combinedReplayTerms (objective : ReplayTerms) (degree blocks : List (ℚ × ReplayTerms)) :
    ReplayTerms :=
  objective ++ degree.flatMap (fun (q, rows) => scaleReplayTerms q rows) ++
    blocks.flatMap (fun (q, rows) => scaleReplayTerms q rows)

private theorem sparseCoefficient_append (p : PatternKey) (u v : ReplayTerms) :
    sparseCoefficient p (u ++ v) = sparseCoefficient p u + sparseCoefficient p v := by
  simp [sparseCoefficient]

theorem sparseCoefficient_combinedReplayTerms (objective : ReplayTerms)
    (degree blocks : List (ℚ × ReplayTerms)) (p : PatternKey) :
    sparseCoefficient p (combinedReplayTerms objective degree blocks) =
      sparseCoefficient p objective +
        (degree.map (fun (q, rows) => q * sparseCoefficient p rows)).sum +
        (blocks.map (fun (q, rows) => q * sparseCoefficient p rows)).sum := by
  simp only [combinedReplayTerms, sparseCoefficient_append, sparseCoefficient_flatMap,
    scaleReplayTerms, sparseCoefficient_scale]

private theorem sparseCoefficient_of_nodup {rows : ReplayTerms} {p : PatternKey} {q : ℚ}
    (hunique : (rows.map Prod.fst).Nodup) (h : (p, q) ∈ rows) :
    sparseCoefficient p rows = q := by
  induction rows with
  | nil => simp at h
  | cons head rest ih =>
    obtain ⟨hhead, hrest⟩ := List.nodup_cons.mp hunique
    rcases List.mem_cons.mp h with he | ht
    · subst head
      have hzero : sparseCoefficient p rest = 0 := by
        unfold sparseCoefficient
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hv
        exact ite_eq_right (fun he => hhead (List.mem_map.mpr ⟨row, hm, he⟩))
      simp only [sparseCoefficient, List.map_cons, List.sum_cons, ↓reduceIte]
      change q + sparseCoefficient p rest = q
      rw [hzero, add_zero]
    · have hne : head.1 ≠ p := fun he =>
        hhead (List.mem_map.mpr ⟨(p, q), ht, he.symm⟩)
      change (if head.1 = p then head.2 else 0) + sparseCoefficient p rest = q
      rw [ite_eq_right hne, zero_add, ih hrest ht]

/-- Every catalogue key has a residual row, with its coefficient uniquely
determined by that row. -/
theorem replayResidual_coverage (catalogue : List PatternKey) (rows : ReplayTerms)
    (hcatalogue : ∀ K : Pattern, serialize K ∈ catalogue)
    (hkeys : rows.map Prod.fst = catalogue) (hnd : catalogue.Nodup) :
    ∀ K : Pattern, (serialize K, coefficient (replayTermsTable rows) K) ∈ rows := by
  intro K
  obtain ⟨⟨p, q⟩, hrow, hp⟩ := List.mem_map.mp (hkeys.symm ▸ hcatalogue K)
  change p = serialize K at hp
  subst p
  rw [coefficient_replayTermsTable, sparseCoefficient_of_nodup (hkeys.symm ▸ hnd) hrow]
  exact hrow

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

end EN.Certificate
