/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem

/-!
# Witnessing basis partitions (Definition 11.1, Lemma 14.2)

Lemma 14.2 (aec.tex 5278) chooses "witnessing global basis partitions (H_s⁻) and (H_s⁺)"; a
basis partition is a family of pieces whose union, read in the top, is a basis split into
disjoint parts (Definition 11.1, "a witnessing basis partition (H_s : s ∈ L)"). The spanning
half is stated separately in Lemma 14.2's Lean statement; this predicate is the basis half, in
the same form as `GeometricSystem.IsPointed.piece_disjoint` / `piece_indep`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The pieces `H` are pairwise disjoint in the top and their union there is independent in the
sense of Definition 10.3 (every finite subset is finitely independent). -/
def GeometricSystem.IsPointed.IsBasisPartition {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L}
    (PX : X.IsPointed D) (H : ∀ s, s ∈ L → Set (X.vertex s).carrier) : Prop :=
  (∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
    Disjoint (X.le (Finset.subset_univ s) '' H s hs) (X.le (Finset.subset_univ t) '' H t ht)) ∧
  ∀ F : Set (X.vertex Finset.univ).carrier, F.Finite →
    F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ H s hs ∧ X.le (Finset.subset_univ s) z = y} →
    pointIndep D (X.vertex Finset.univ) (PX.copy Finset.univ) F

end
end AEC
