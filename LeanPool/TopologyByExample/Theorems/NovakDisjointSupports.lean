/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.NovakUltrafilterEmbedding
public import LeanPool.TopologyByExample.Theorems.StoneCechClosedCopies

/-!
# Disjoint supports in an infinite set of ultrafilters

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter
namespace TopologyByExample.NovakDisjointSupports

/-- Every infinite collection of ultrafilters contains a disjointly supported sequence. -/
theorem exists_disjoint_supports {S : Set (Ultrafilter ℕ)} (hS : S.Infinite) :
    ∃ (p : ℕ → Ultrafilter ℕ) (A : ℕ → Set ℕ),
      (∀ n, p n ∈ S) ∧ (∀ n, A n ∈ p n) ∧
        Pairwise (fun a b ↦ Disjoint (A a) (A b)) := by
  obtain ⟨p, A, hpA, hA⟩ := StoneCechNaturals.exists_disjoint_supports hS
  exact ⟨fun n ↦ (p n).val, A, fun n ↦ (p n).property, hpA, hA⟩

/-- Every infinite closed subset of beta N has cardinality two to the continuum. -/
theorem cardinal_infinite_closed {S : Set (Ultrafilter ℕ)} (hS : IsClosed S)
    (hI : S.Infinite) : Cardinal.mk S = 2 ^ Cardinal.continuum := by
  obtain ⟨p, A, hpS, hpA, hA⟩ := exists_disjoint_supports hI
  exact NovakUltrafilterEmbedding.cardinal_closed_of_disjoint_supports hS p hpS A hA hpA

end TopologyByExample.NovakDisjointSupports
