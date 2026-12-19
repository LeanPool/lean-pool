/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.FiberPinnedGraphCores.FiberPinning
public import LeanPool.FiberPinnedGraphCores.Grotzsch

/-!
# Disproof of Conjecture 3 of Okrasa and Rzazewski (`arXiv:1906.08371v3`)

This top-level module assembles the complete disproof of Conjecture 3 of Okrasa and Rzazewski
(*Fine-grained complexity of the graph homomorphism problem for bounded-treewidth graphs*,
`arXiv:1906.08371v3`, Section 5, PDF p. 19; *SIAM J. Comput.* 50(2):487–508, 2021):

> **Conjecture 3 (`ProductCoreConjecture`).** If `H₁` and `H₂` are finite, connected, directly
> indecomposable, homomorphically incomparable cores, then their direct product `H₁ × H₂` is a
> core.

## Proof architecture

1. `LowDegreeIndecomposable`: proves Lemma 3 (`indecomposable_of_core_deg_le_three`) — every
   finite, connected, non-2-colourable core with a vertex of degree at most `3` is directly
   indecomposable — together with core extraction (`exists_core`) and the admissibility of `K₃`.
2. `FiberPinning`: proves Theorem 1 (`theorem_fiberPinned_counterexample`) — starting from any
   finite, connected, triangle-free graph `M` with `χ(M) ≥ 4` and any vertex `w ∈ V(M)`, a core
   `B` of the fiber-pinned extension `B₀(M, w) = (K₃ × M) ∪ {z}` satisfies all hypotheses of
   Conjecture 3 together with `K₃`, has `|V(B)| ≤ 3 |V(M)| + 1`, and fails corehood in `K₃ × B`.
3. `Grotzsch`: constructs the 11-vertex Grötzsch graph `μ(C₅)` and proves it is connected,
   triangle-free, and not 3-colourable.
4. This file: instantiates Theorem 1 with `M = μ(C₅)` to obtain Corollary 2
   (`corollary_grotzsch_counterexample`, giving `|V(H₁)| = 3` and `|V(H₂)| ≤ 34`) and closes
   `main_target` with `answer = false`.
-/

@[expose] public section

namespace OkrasaRzazewski1906

/-- **Corollary 2 (Explicit counterexample to Conjecture 3).** Instantiating Theorem 1 with the
11-vertex Grötzsch graph `M = μ(C₅)` and its apex `w` yields a pair `(H₁, H₂) = (K₃, B)` of
finite, connected, directly indecomposable, incomparable cores with `|V(H₁)| = 3` and
`|V(H₂)| ≤ 34` whose direct product `H₁ × H₂` is not a core. -/
theorem corollary_grotzsch_counterexample :
    ∃ (W : Type) (_ : Finite W) (B : SimpleGraph W),
      Nat.card (Fin 3) = 3 ∧
      Nat.card W ≤ 34 ∧
      (⊤ : SimpleGraph (Fin 3)).Connected ∧ B.Connected ∧
      IsCore (⊤ : SimpleGraph (Fin 3)) ∧ IsCore B ∧
      Indecomposable (⊤ : SimpleGraph (Fin 3)) ∧ Indecomposable B ∧
      Incomparable (⊤ : SimpleGraph (Fin 3)) B ∧
      ¬ IsCore (directProd (⊤ : SimpleGraph (Fin 3)) B) := by
  obtain ⟨W, hFin, B, hCard, hK3Conn, hBConn, hK3Core, hBCore, hK3Ind, hBInd, hInc, hNotCore⟩ :=
    theorem_fiberPinned_counterexample grotzschGraph GrotzschVertex.apex
      grotzsch_connected grotzsch_triangleFree grotzsch_not_three_colorable
  rw [grotzschVertex_card] at hCard
  exact ⟨W, hFin, B, Nat.card_fin 3, hCard,
    hK3Conn, hBConn, hK3Core, hBCore, hK3Ind, hBInd, hInc, hNotCore⟩

/-- Truth polarity of Conjecture 3 (`ProductCoreConjecture`): `false`, refuted by the fiber-pinned
Grötzsch counterexample `(K₃, B)`. -/
def answer : Bool := false

/-- Main target: Conjecture 3 of Okrasa and Rzazewski (`arXiv:1906.08371v3`, Section 5, PDF p. 19)
is false. -/
theorem productCoreConjecture_false : ¬ ProductCoreConjecture := by
  intro hConj
  obtain ⟨W, hFin, B, _, _, hK3Conn, hBConn, hK3Core, hBCore, hK3Ind, hBInd, hInc, hNotCore⟩ :=
    corollary_grotzsch_counterexample
  exact hNotCore (hConj (Fin 3) W (⊤ : SimpleGraph (Fin 3)) B
    hK3Conn hBConn hK3Core hBCore hK3Ind hBInd hInc)

/-- Comparator statement with the upstream Boolean answer. -/
theorem main_target :
    if answer then ProductCoreConjecture else ¬ ProductCoreConjecture :=
  productCoreConjecture_false

end OkrasaRzazewski1906

end
