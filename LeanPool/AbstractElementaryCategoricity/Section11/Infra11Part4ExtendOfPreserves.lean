/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4PieceRelbasis
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4ExtendRelbasis
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4Assemble

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), partitions extend along
  relative-independence preserving embeddings
- excerpt: aec.tex 4364 "Conversely, let (B_s) be an arbitrary witnessing partition of the domain,
  viewed as a subsystem of Y. Preservation implies that B_s is independent over D_s(Y). Extend it
  to a relative basis B_s ∪ C_s of P(Y_s) over D_s(Y). The first assertion, applied to Y, says that
  these choices assemble into a witnessing partition of Y. This proves both the equivalence and the
  final assertion."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem GeometricSystem.IndepOver.mono {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} {t : Finset (Fin n)}
    {F G : Set (X.vertex t).carrier} (hF : X.IndepOver t F) (hG : G ⊆ F) : X.IndepOver t G :=
  ⟨hG.trans hF.1, Set.disjoint_of_subset_left hG hF.2.1,
    fun G' hG' => hF.2.2 G' (hG'.trans hG)⟩

/-- Preservation of finite relative independence gives preservation for arbitrary sets: the
definition of relative independence is finitary. -/
theorem PointedSystemEmb.PreservesRelIndep.image {K : AbstractElementaryClass.{u}}
    {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {f : PointedSystemEmb PX PY}
    (hf : f.PreservesRelIndep) {t : Finset (Fin n)} {F : Set (X.vertex t).carrier}
    (hF : X.IndepOver t F) : Y.IndepOver t (f.onVertex t '' F) := by
  have hpt : ∀ x ∈ F, Y.IndepOver t {f.onVertex t x} := fun x hx => by
    have := hf t {x} (Set.finite_singleton x) (hF.mono (Set.singleton_subset_iff.2 hx))
    rwa [Set.image_singleton] at this
  refine ⟨?_, ?_, fun G hG hGfin J hJ hJfin hJi => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (hpt x hx).1 rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Set.disjoint_left.1 (hpt x hx).2.1 rfl
  · obtain ⟨G', hG'F, hG'fin, rfl⟩ : ∃ G', G' ⊆ F ∧ G'.Finite ∧ f.onVertex t '' G' = G := by
      refine ⟨f.onVertex t ⁻¹' G ∩ F, Set.inter_subset_right,
        (hGfin.preimage (f.onVertex t).injective.injOn).subset Set.inter_subset_left, ?_⟩
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx.1
      · intro hy; obtain ⟨x, hx, rfl⟩ := hG hy; exact ⟨x, ⟨hy, hx⟩, rfl⟩
    exact (hf t G' hG'fin (hF.mono hG'F)).2.2 _ subset_rfl (hGfin) J hJ hJfin hJi

theorem infra_11_4_extend_of_preserves (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y : GeometricSystem K n L) (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemEmb PX PY) (hf : f.PreservesRelIndep)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hR : X.IsWitnessingPartition R) :
    ∃ Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier, Y.IsWitnessingPartition Q ∧
      ∀ s (hs : s ∈ L), f.onVertex s '' R s hs ⊆ Q s hs := by
  -- aec.tex 4364: "Preservation implies that B_s is independent over D_s(Y). Extend it to a
  -- relative basis B_s ∪ C_s of P(Y_s) over D_s(Y). The first assertion, applied to Y, says that
  -- these choices assemble into a witnessing partition of Y."
  have hind : ∀ s (hs : s ∈ L), Y.IndepOver s (f.onVertex s '' R s hs) := fun s hs =>
    hf.image (infra_11_4_piece_relbasis K D hD hls0 X PX hX R hR s hs).1
  choose Q hRQ hQ using fun s (hs : s ∈ L) =>
    infra_11_4_extend_relbasis K D hD hls0 Y PY hY s _ (hind s hs)
  exact ⟨Q, infra_11_4_assemble K D hD hls0 Y PY hY Q hQ, hRQ⟩

end
end AEC
