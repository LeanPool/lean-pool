/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunCanonical
public import LeanPool.InducedSunEncodings.SunAdjacency
public import LeanPool.InducedSunEncodings.SunPadding

/-!
# A linear-size encoding by induced sun images

A Boolean matrix on an explicit interval presents the graph. Each input
bit is readable at one specified vertex, independently of the assignment.
The canonical sun condition imposes all edges and all nonedges, and only
the image is counted. Complexity classes are outside this statement.
-/

@[expose] public section
namespace SunCoding
open SunFormula SunAdjacency SunCanonical SunHost

variable {q r : Nat}

theorem image_iff (F : Formula q r) (S : Index q r → Prop) :
    SunImage (SunAdjacency.Adj F) S ↔ SunAdjacency.IsSun F S := by
  have G : Simple (SunAdjacency.Adj F) :=
    ⟨(SunAdjacency.cliqueMatching F).symm, (SunAdjacency.cliqueMatching F).irrefl⟩
  exact exists_congr fun k => induces_iff G k S

/-- The host vertex index whose membership in the encoding records bit j of the assignment. -/
def markedBit (F : Formula q r) (j : Fin q) : Index q r :=
  SunFinite.hostCode F (.inr (SunReduction.probe F j))

/-- The set of host vertex indices encoding the assignment a for F. -/
def encode (F : Formula q r) (a : Assignment q) : Index q r → Prop :=
  toIndices F (SunReduction.encode F a)

/-- The assignment obtained by testing membership of each marked vertex index in S. -/
noncomputable def decode (F : Formula q r) (S : Index q r → Prop) : Assignment q :=
  SunReduction.decode F (toNodes F S)

theorem bit_iff (F : Formula q r) (a : Assignment q) (i : Fin q) :
    encode F a (markedBit F i) ↔ a i = true := by
  unfold encode markedBit toIndices
  rw [SunEnumeration.hostAt_hostCode]
  exact SunReduction.probe_iff F a i

theorem read_iff (F : Formula q r) (S : Index q r → Prop) (i : Fin q) :
    decode F S i = true ↔ S (markedBit F i) :=
  SunReduction.decode_true F (toNodes F S) i

theorem bit_inj (F : Formula q r) (i j : Fin q) (e : markedBit F i = markedBit F j) :
    i = j := by
  let a : Assignment q := fun t => decide (i = t)
  have hi := (bit_iff F a i).mpr (by simp [a])
  rw [e] at hi
  exact of_decide_eq_true ((bit_iff F a j).mp hi)

theorem inverse (F : Formula q r) :
    InverseOn (Satisfies F) (SunImage (SunAdjacency.Adj F)) (encode F) (decode F) := by
  have h := SunPadding.compose (SunReduction.bijection F) (renumbering F)
  have eq : SunImage (SunAdjacency.Adj F) = SunAdjacency.IsSun F :=
    funext fun S => propext (image_iff F S)
  rw [eq]
  exact h

/-- Exact host size, a clique with a matching outside it, explicit bit
    coordinates and one unordered induced copy per satisfying assignment. -/
theorem inducedSunCoding (q r : Nat) (F : Formula q r) :
    ∃ A : Fin (11*q + 76*r + 6) → Fin (11*q + 76*r + 6) → Bool,
      let R := fun i j => A i j = true
      (∃ B, SunWeak.CliqueMatching R B) ∧ SunWeak.WeaklyChordal R ∧
      (∃ (p : Fin q → Fin (11*q + 76*r + 6))
         (f : Assignment q → Fin (11*q + 76*r + 6) → Prop)
         (g : (Fin (11*q + 76*r + 6) → Prop) → Assignment q),
        (∀ i j, p i = p j → i = j) ∧
        (∀ a i, f a (p i) ↔ a i = true) ∧
        (∀ S i, g S i = true ↔ S (p i)) ∧
        InverseOn (Satisfies F) (SunImage R) f g) ∧
      (∀ n, HasCount (Satisfies F) n ↔ HasCount (SunImage R) n) ∧
      (∃ n, n ≤ 2 ^ q ∧ HasCount (Satisfies F) n ∧ HasCount (SunImage R) n) := by
  have inv := inverse F
  obtain ⟨n, bound, count, _⟩ := SunReduction.common_count F
  exact ⟨query F, ⟨_, SunAdjacency.cliqueMatching F⟩, SunAdjacency.weakly_chordal F,
    ⟨markedBit F, encode F, decode F, bit_inj F, bit_iff F, read_iff F, inv⟩,
    inv.count_iff, n, bound, count, inv.transfer count⟩

end SunCoding
end
