/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support

/-!
- result: Claim 11.12, final assertion: the new pieces are independent
- source: source/openai-tex/build/sections/11-geometric-systems.tex:825-827
- step: "These sets are independent, together with the pieces of X, because they are subsets of the
  target partition."
- A family of sets `P` of a pointed system `U` whose images under an arrow `h : U → Y` of `G_L`
  lie in a witnessing partition `Q` of `Y` is disjoint and independent in the top of `U`: the top
  vertex map preserves and reflects point independence (Theorem 10.5, aec.tex 4012 "Strong
  embeddings over M₀ preserve and reflect both membership in P and finite independence").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_12_cu_indep {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
    {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
    (Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (hQ : Y.IsWitnessingPartition Q)
    (P : ∀ s, s ∈ L → Set (U.vertex s).carrier)
    (hPQ : ∀ s hs, h.onVertex s '' P s hs ⊆ Q s hs) :
    (∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
      Disjoint (U.le (Finset.subset_univ s) '' P s hs) (U.le (Finset.subset_univ t) '' P t ht)) ∧
    (∀ F : Set (U.vertex Finset.univ).carrier, F.Finite →
      F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ P s hs ∧ U.le (Finset.subset_univ s) z = y} →
      U.indep Finset.univ F) := by
  have hYL : Y.LargeVertices D := by
    intro t
    exact (hU t).trans (Cardinal.mk_le_of_injective (h.onVertex t).injective)
  have hcomm : ∀ s (z : (U.vertex s).carrier),
      h.onVertex Finset.univ (U.le (Finset.subset_univ s) z) =
        Y.le (Finset.subset_univ s) (h.onVertex s z) := by
    intro s z
    simpa only [Language.Embedding.comp_apply] using
      DFunLike.congr_fun (h.comm (Finset.subset_univ s)) z
  constructor
  · intro s hs t ht hne
    refine Set.disjoint_left.2 ?_
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
    have haQ : h.onVertex s a ∈ Q s hs := hPQ s hs ⟨a, ha, rfl⟩
    have hbQ : h.onVertex t b ∈ Q t ht := hPQ t ht ⟨b, hb, rfl⟩
    have heqTop : Y.le (Finset.subset_univ s) (h.onVertex s a) =
        Y.le (Finset.subset_univ t) (h.onVertex t b) := by
      calc
        Y.le (Finset.subset_univ s) (h.onVertex s a) =
            h.onVertex Finset.univ (U.le (Finset.subset_univ s) a) :=
          (hcomm s a).symm
        _ = h.onVertex Finset.univ (U.le (Finset.subset_univ t) b) :=
          congrArg (h.onVertex Finset.univ) heq.symm
        _ = Y.le (Finset.subset_univ t) (h.onVertex t b) :=
          hcomm t b
    exact Set.disjoint_left.1 (hQ.1 s hs t ht hne)
      ⟨h.onVertex s a, haQ, rfl⟩ ⟨h.onVertex t b, hbQ, heqTop.symm⟩
  · intro F hF hFsub
    have hImageSub :
        h.onVertex Finset.univ '' F ⊆
          {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Q s hs ∧
            Y.le (Finset.subset_univ s) z = y} := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, hs, z, hz, rfl⟩ := hFsub hx
      refine ⟨s, hs, h.onVertex s z, hPQ s hs ⟨z, hz, rfl⟩, ?_⟩
      exact (hcomm s z).symm
    have hTargetIndep : Y.indep Finset.univ (h.onVertex Finset.univ '' F) :=
      hQ.2.1 _ (hF.image (h.onVertex Finset.univ)) hImageSub
    apply (PU.indep_eq Finset.univ F).2
    exact (pointIndep_map_iff K D hD (U.vertex Finset.univ) (Y.vertex Finset.univ)
      (PU.copy Finset.univ) (PY.copy Finset.univ) (h.onVertex Finset.univ)
      (U.inK Finset.univ) (Y.inK Finset.univ) (PU.copy_strong Finset.univ)
      (h.onVertex_strong Finset.univ) (h.pointed Finset.univ) (hU Finset.univ) hls0 F).2
      ((PY.indep_eq Finset.univ _).1 hTargetIndep)

end
end AEC
