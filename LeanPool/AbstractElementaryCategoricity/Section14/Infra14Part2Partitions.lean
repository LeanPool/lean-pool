/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2Minus
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2Plus

/-!
One can choose witnessing global basis partitions (Hₛ⁻) and (Hₛ⁺) such that hₛ[Hₛ⁻] = Hₛ⁺ for every
proper face s.

Choose the pieces on the minus side. For each proper active s, the isomorphism hₛ takes its lower
span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps
on every lower vertex. Thus hₛ[Hₛ⁻] is a relative basis at s. By Lemma 11.4, these relative bases
assemble in the plus system. Complete them by a relative basis at its top. Their cardinalities have
the required values because relative rank is invariant under isomorphism. This gives the claimed
partitions.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_2_partitions (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ) :
    ∃ (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
      (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
      (∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s) ∧
      (∀ t, X.inP t = PointClosureOf (X.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      PX.IsBasisPartition HX ∧ PY.IsBasisPartition HY ∧
      ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs := by
  obtain ⟨HX, hcardX, hspanX, hbasX⟩ :=
    infra_14_2_minus K D hD γ κ A X Y PX PY h hpt hassign htop hmax hreach
  obtain ⟨HY, hcardY, hspanY, hbasY, hface⟩ :=
    infra_14_2_plus K D hD γ κ A X Y PX PY h hpt hassign htop hγ hls0 hmax hreach
      HX hcardX hspanX hbasX
  refine ⟨HX, HY, ?_, hspanX, hspanY, hbasX, hbasY, hface⟩
  intro s hs
  exact ⟨hcardX s hs, hcardY s hs⟩

end
end AEC
