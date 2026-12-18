/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Glue

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.ii) gluing a pointed uniform step of shape Q on k axes into a pointed uniform
  (k+1)-axis system of shape extendFamily k L Q (Lemma 11.5 glue, with the complementary pieces as
  the new pieces), with layer isomorphisms respecting inclusions, the arrow and both copies.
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

theorem infra_12_3_pf_glue (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {k : ℕ} {L Q : Set (Finset (Fin k))} (hL : Admissible k L) (hQ : Q ⊆ L)
    (hup : UpwardClosed L Q) {μ : Cardinal.{u}}
    {X Y : GeometricSystem K k L} (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hX : X.UniformAt μ) (hY : Y.UniformAt μ)
    (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY) (hfQ : f.IsStepOfShape Q μ) :
    ∃ (Z : GeometricSystem K (k + 1) (extendFamily k L Q)) (PZ : Z.IsPointed D), Z.UniformAt μ ∧
      ∃ (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp k s)).carrier)
        (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast k s)).carrier),
        (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
        (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
        (∀ s x, b s (f.onVertex s x) = Z.le (castUp_subset_withLast s) (a s x)) ∧
        (∀ s c, a s (PX.copy s c) = PZ.copy (castUp k s) c) ∧
        (∀ s c, b s (PY.copy s c) = PZ.copy (withLast k s) c) := by
  have hC : IsPieceExtension f (fun s hs => f.complementaryPiece s hs) := fun s hs =>
    ⟨Set.disjoint_sdiff_right, by
      ext y
      constructor
      · rintro (h | h)
        · exact f.extends_piece s hs h
        · exact h.1
      · intro hy
        by_cases h : y ∈ f.onVertex s '' X.piece s hs
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩⟩
  have hCQ : ∀ s (hs : s ∈ L), s ∈ Q → #(f.complementaryPiece s hs) = μ :=
    fun s hs hsQ => hfQ.2.2.1 s hs hsQ
  have hCn : ∀ s (hs : s ∈ L), s ∉ Q → f.complementaryPiece s hs = ∅ :=
    fun s hs hsQ => Cardinal.mk_set_eq_zero_iff.mp (hfQ.2.2.2 s hs hsQ)
  obtain ⟨Z, a, b, hZ⟩ := infra_11_5_glue_system K D hD hls0 hL μ Q hQ hup X Y hX hY f _ hC hCQ hCn
  obtain ⟨PZ, hPZ⟩ :=
    infra_11_5_glue_pointed K D hD hls0 hL Q hQ hup X Y f _ hC hCn PX PY hf Z a b hZ.2
  obtain ⟨hU, hla, hlb, hab, -⟩ := hZ
  refine ⟨Z, PZ, hU, a, b, hla, hlb, hab, hPZ, fun s c => ?_⟩
  rw [← DFunLike.congr_fun (hf s) c]
  change b s (f.onVertex s (PX.copy s c)) = _
  rw [hab, hPZ]
  exact DFunLike.congr_fun (PZ.copy_comm (castUp_subset_withLast s)) c

end
end AEC
