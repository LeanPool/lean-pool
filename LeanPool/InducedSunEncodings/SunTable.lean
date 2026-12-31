/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunCoding
public import LeanPool.InducedSunEncodings.SunUniform

/-!
# Prescribing one common order without changing the assignments

The new graph has three ordered clauses per original clause. The two
extra clauses are tautologies. Their placement balances every choice.
-/

@[expose] public section
namespace SunCoding
open SunFormula SunAdjacency SunCanonical SunHost SunEqualize SunEnumeration

variable {q r : Nat}

theorem exact_order (F : Formula q r) (k : Nat) (S : Index q (3*r) → Prop)
    (h : Induces (SunAdjacency.Adj (padded F)) k S) : k = 3*q + 43*r + 3 := by
  obtain ⟨hk, f, hf, _⟩ := h
  apply SunUniform.embedding_size F hk (fun i => hostAt (padded F) (f i))
  constructor
  · intro i j he
    exact hf.inj i j ((hostNumbering (padded F)).read_injective _ _ he)
  · intro i j
    exact (query_spec (padded F) (f i) (f j)).symm.trans (hf.adj_iff i j)

theorem same_models (F : Formula q r) : Satisfies (padded F) = Satisfies F :=
  funext fun a => propext (satisfies_iff F a)

/-- The fixed order is prescribed in advance, including for repeated literals.
    All images are counted once, independently of their possible embeddings. -/
theorem uniformSunCoding (q r : Nat) (F : Formula q r) :
    ∃ A : Fin (11*q + 228*r + 6) → Fin (11*q + 228*r + 6) → Bool,
      let R := fun i j => A i j = true
      (∃ B, SunWeak.CliqueMatching R B) ∧ SunWeak.WeaklyChordal R ∧
      (∀ k S, Induces R k S → k = 3*q + 43*r + 3) ∧
      (∃ (p : Fin q → Fin (11*q + 228*r + 6))
         (f : Assignment q → Fin (11*q + 228*r + 6) → Prop)
         (g : (Fin (11*q + 228*r + 6) → Prop) → Assignment q),
        (∀ i j, p i = p j → i = j) ∧
        (∀ a i, f a (p i) ↔ a i = true) ∧
        (∀ S i, g S i = true ↔ S (p i)) ∧
        InverseOn (Satisfies F) (SunImage R) f g) ∧
      (∀ n, HasCount (Satisfies F) n ↔ HasCount (SunImage R) n) ∧
      (∃ n, n ≤ 2 ^ q ∧ HasCount (Satisfies F) n ∧ HasCount (SunImage R) n) := by
  have inv := inverse (padded F)
  rw [same_models F] at inv
  obtain ⟨n, bound, count, _⟩ := SunReduction.common_count F
  rw [show 11*q + 228*r + 6 = 11*q + 76*(3*r) + 6 by omega]
  let P := padded F
  exact ⟨query P, ⟨_, SunAdjacency.cliqueMatching P⟩, SunAdjacency.weakly_chordal P,
    exact_order F, ⟨markedBit P, encode P, decode P, bit_inj P, bit_iff P, read_iff P, inv⟩,
    inv.count_iff, n, bound, count, inv.transfer count⟩

end SunCoding
end
