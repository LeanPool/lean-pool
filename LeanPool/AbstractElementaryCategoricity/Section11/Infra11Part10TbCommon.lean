/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.GLComplementaryRank
public import LeanPool.AbstractElementaryCategoricity.Section11.GLRichExtension

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:634-643
- step: the common system U with reserved coordinates.
- excerpt: aec.tex 4498 "There is a common system U with the same property: present any system and
  make a rich extension, transporting it over X using categoricity. For each level η < ε reserve in
  U a finite tuple c_η of coordinates with the same labels as the marked tuple at that level.
  Choose all of these coordinates from complementary pieces over X. Their total number is at most
  χ."
- note: "the same property" is root complementary rank µ over X_∅ (4496,
  `GeometricArrow.RootRich`); the reserved coordinates are a jointly fresh list (Definition 11.8:
  "a sublist of the complementary pieces") indexed by any type of size below µ.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Common system (aec.tex 4498): an extension `U` of `X` at `μ`, root-rich over `X_∅`, with a
jointly fresh list of reserved coordinates of any prescribed labels, fewer than `μ` of them. -/
theorem infra_11_10_tb_common (K : AbstractElementaryClass.{u})
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (D : MinimalData K) (_hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (_hL : Admissible n L) (_hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (_hSL : μ.IsStrongLimit) (_hext : ClassifyExtend D n L μ)
    (_hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
    (X : W.Object μ hμ) {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n))
    (hlab : ∀ i, lab i ∈ L) :
    ∃ (U : W.Object μ hμ) (gU : GeometricArrow K (Gb.G X) (Gb.G U)),
      gU.IsPointed (Gb.P X) (Gb.P U) ∧ gU.RootRich μ ∧
      ∃ mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier, JointlyFreshIndexed gU lab hlab mU := by
  classical
  obtain ⟨Y, PY, g0, hY, hgp0, hgr0⟩ := hrich (Gb.G X) (Gb.P X) (Gb.uniform μ hμ X)
  -- the extension is isomorphic to the face of an object (aec.tex 4428 "every object at an input
  -- level is isomorphic to its presentation"); compose the extension with that isomorphism
  obtain ⟨U, φ, hφp, -, honto⟩ := Gb.realize μ hμ Y PY hY
  obtain ⟨g, hg⟩ := GeometricArrow.exists_comp K (Gb.G X) Y (Gb.G U) g0 φ
  have hgp : g.IsPointed (Gb.P X) (Gb.P U) := by
    intro t
    rw [hg, Language.Embedding.comp_assoc, hgp0 t, hφp t]
  have hgr : g.IsRichExtension μ := GeometricArrow.isRichExtension_comp_iso g0 φ g hg honto hgr0
  -- reserve the coordinates in the complementary pieces, which have size `μ` (Definition 11.8)
  have he : ∀ s (hs : s ∈ L), Nonempty ({i // lab i = s} ↪ g.complementaryPiece s hs) :=
    fun s hs => Cardinal.le_def _ _ |>.mp (((mk_subtype_le _).trans hι.le).trans (hgr s hs).ge)
  let e : ∀ s (hs : s ∈ L), {i // lab i = s} ↪ g.complementaryPiece s hs := fun s hs =>
    (he s hs).some
  let mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier := fun i => (e (lab i) (hlab i) ⟨i, rfl⟩).val
  refine ⟨U, g, hgp, hgr.rootRich, mU,
    ⟨fun s hs => g.complementaryPiece s hs, fun s hs => Set.disjoint_sdiff_right,
      fun s hs => Set.union_sdiff_cancel (g.extends_piece s hs),
      fun i => (e (lab i) (hlab i) ⟨i, rfl⟩).property⟩, ?_⟩
  let ψ : (Σ s : {s // s ∈ L}, {i // lab i = s.val}) → Σ t, ((Gb.G U).vertex t).carrier :=
    fun p => ⟨p.1.val, (e p.1.val p.1.property p.2).val⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨⟨s, hs⟩, a⟩ ⟨⟨s', hs'⟩, a'⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    have := (e s hs).injective (Subtype.ext (eq_of_heq h2))
    subst this
    rfl
  intro i j hij
  have := hψ (a₁ := ⟨⟨lab i, hlab i⟩, ⟨i, rfl⟩⟩) (a₂ := ⟨⟨lab j, hlab j⟩, ⟨j, rfl⟩⟩) hij
  exact congrArg (fun p => p.2.val) this

end
end AEC
