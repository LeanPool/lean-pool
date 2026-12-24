/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.FaceTransport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.iv) reading off the lift: a pointed lift e of the boundary prescription of (d1.iii)
  gives, at the upper vertex withLast univ, the isomorphism b₂⁻¹ ∘ e ∘ b₁ of the top vertices of
  the two upper layers; it is strong, pointed, extends α along the two arrows and extends every β_t
  along the inclusions.
- excerpt: aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality. Consider the
  restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i →
  R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is
  either a restriction of that map or one of the upper maps already constructed at a proper subset
  of s. These maps commute on all indicated subfaces by construction. The restriction has at most n
  - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex.";
  4364 (Lemma 11.5) "Restriction to any subset of axes preserves systems and arrows, and splitting
  off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the
  complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_plus_face` (restriction,
  gluing, boundary prescription, read-off, and the assembly); no hypothesis beyond
  `infra_12_3_plus_face`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_pf_readoff (K : AbstractElementaryClass.{u})
    (D : MinimalData K) {k : ℕ} {L Q : Set (Finset (Fin k))}
    {X1 Y1 X2 Y2 : GeometricSystem K k L} (PX1 : X1.IsPointed D) (PY1 : Y1.IsPointed D)
    (PX2 : X2.IsPointed D) (PY2 : Y2.IsPointed D)
    (f1 : GeometricArrow K X1 Y1) (f2 : GeometricArrow K X2 Y2)
    {Z1 Z2 : GeometricSystem K (k + 1) (extendFamily k L Q)} (PZ1 : Z1.IsPointed D)
    (PZ2 : Z2.IsPointed D)
    (a1 : ∀ s, (X1.vertex s).carrier ≃[K.τ] (Z1.vertex (castUp k s)).carrier)
    (b1 : ∀ s, (Y1.vertex s).carrier ≃[K.τ] (Z1.vertex (withLast k s)).carrier)
    (a2 : ∀ s, (X2.vertex s).carrier ≃[K.τ] (Z2.vertex (castUp k s)).carrier)
    (b2 : ∀ s, (Y2.vertex s).carrier ≃[K.τ] (Z2.vertex (withLast k s)).carrier)
    (_ha1 : ∀ {s t} (h : s ⊆ t) x, a1 t (X1.le h x) = Z1.le (castUp_mono h) (a1 s x))
    (hb1 : ∀ {s t} (h : s ⊆ t) y, b1 t (Y1.le h y) = Z1.le (withLast_mono h) (b1 s y))
    (hab1 : ∀ s x, b1 s (f1.onVertex s x) = Z1.le (castUp_subset_withLast s) (a1 s x))
    (_hpa1 : ∀ s c, a1 s (PX1.copy s c) = PZ1.copy (castUp k s) c)
    (hpb1 : ∀ s c, b1 s (PY1.copy s c) = PZ1.copy (withLast k s) c)
    (_ha2 : ∀ {s t} (h : s ⊆ t) x, a2 t (X2.le h x) = Z2.le (castUp_mono h) (a2 s x))
    (hb2 : ∀ {s t} (h : s ⊆ t) y, b2 t (Y2.le h y) = Z2.le (withLast_mono h) (b2 s y))
    (hab2 : ∀ s x, b2 s (f2.onVertex s x) = Z2.le (castUp_subset_withLast s) (a2 s x))
    (_hpa2 : ∀ s c, a2 s (PX2.copy s c) = PZ2.copy (castUp k s) c)
    (hpb2 : ∀ s c, b2 s (PY2.copy s c) = PZ2.copy (withLast k s) c)
    (α : ∀ s, (X1.vertex s).carrier ≃[K.τ] (X2.vertex s).carrier)
    (_hαp : ∀ s c, α s (PX1.copy s c) = PX2.copy s c)
    (_hαc : ∀ {s t} (h : s ⊆ t) x, α t (X1.le h x) = X2.le h (α s x))
    (β : ∀ s, s ≠ Finset.univ → (Y1.vertex s).carrier ≃[K.τ] (Y2.vertex s).carrier)
    (_hβp : ∀ s hs c, β s hs (PY1.copy s c) = PY2.copy s c)
    (_hβc : ∀ s t (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (h : s ⊆ t) y,
      β t ht (Y1.le h y) = Y2.le h (β s hs y))
    (_hβα : ∀ s hs x, β s hs (f1.onVertex s x) = f2.onVertex s (α s x))
    (h : PrescribedBoundaryIso K Z1 Z2)
    (hcast : ∀ s x, h.onFace (castUp k s) (castUp_ne_univ s) (a1 s x) = a2 s (α s x))
    (hwith : ∀ s (hs : s ≠ Finset.univ) y,
      h.onFace (withLast k s) (withLast_ne_univ hs) (b1 s y) = b2 s (β s hs y))
    (e : ∀ t, (Z1.vertex t).carrier ≃[K.τ] (Z2.vertex t).carrier)
    (he : ∀ t a, e t (PZ1.copy t a) = PZ2.copy t a)
    (heh : ∀ (s : Finset (Fin (k + 1))) (hs : s ≠ Finset.univ) (x : (Z1.vertex s).carrier),
      e s x = h.onFace s hs x)
    (hec : ∀ (s t : Finset (Fin (k + 1))) (hst : s ⊆ t) (x : (Z1.vertex s).carrier),
      e t (Z1.le hst x) = Z2.le hst (e s x)) :
    ∃ βt : (Y1.vertex Finset.univ).carrier ≃[K.τ] (Y2.vertex Finset.univ).carrier,
      K.Strong βt.toEmbedding ∧ (∀ c, βt (PY1.copy Finset.univ c) = PY2.copy Finset.univ c) ∧
      (∀ x, βt (f1.onVertex Finset.univ x) = f2.onVertex Finset.univ (α Finset.univ x)) ∧
      ∀ t (ht : t ≠ Finset.univ) y,
        βt (Y1.le (Finset.subset_univ t) y) = Y2.le (Finset.subset_univ t) (β t ht y) := by
  let βt : (Y1.vertex Finset.univ).carrier ≃[K.τ] (Y2.vertex Finset.univ).carrier :=
    (b2 Finset.univ).symm.comp ((e (withLast k Finset.univ)).comp (b1 Finset.univ))
  have hβt : ∀ y, βt y = (b2 Finset.univ).symm (e (withLast k Finset.univ) (b1 Finset.univ y)) :=
    fun y => rfl
  refine ⟨βt, strong_of_equiv K βt (Y1.inK _), fun c => ?_, fun x => ?_, fun t ht y => ?_⟩
  · rw [hβt, hpb1, he, ← hpb2]
    exact (b2 _).symm_apply_apply _
  · rw [hβt, hab1, hec, heh _ (castUp_ne_univ _), hcast, ← hab2]
    exact (b2 _).symm_apply_apply _
  · rw [hβt, hb1, hec, heh _ (withLast_ne_univ ht), hwith, ← hb2]
    exact (b2 _).symm_apply_apply _

end
end AEC
