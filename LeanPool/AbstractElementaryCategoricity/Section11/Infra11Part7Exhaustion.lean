/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Saturation
public import LeanPool.AbstractElementaryCategoricity.Section11.GLPreScheme
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union

/-!
- result: Proposition 11.7, the exhaustion condition (Stage B9)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:484-495
- excerpt: "It remains to check the additional exhaustion condition, which Proposition 5.8
  explicitly leaves as a separate obligation. A finite tuple independent modulo the proper
  lower vertices stays so when its target diagram agrees with a tuple placed along an actual
  presentation arrow: the comparison is realized by a system isomorphism, and such an
  isomorphism preserves relative independence. Every tuple in an exhaustive sequence is handled
  at a stage containing it. The finite relative-independence criterion in Lemma 11.4 then
  supplies the additional arrow condition. Componentwise strongness is the conclusion of the
  same proposition's exhaustion argument."

**Organisation.**
- `RouteScheme.Receiving.scheme_exhaustion`: the clause `SatisfiesExhaustion` for the scheme of
  the first route, from the finite character of the arrow condition (`RouteScheme.loc`).
  "Every tuple in an exhaustive sequence is handled at a stage containing it": a finite set of
  occurrences lies in one stage, whose diagram match "is realized by a system isomorphism"
  (homogeneity, `Receiving.DEq_iff_iso`).
- `GLPreScheme.permitted_of_local`: the finite character of the arrow condition of `G_L`.
  A system embedding which on every finite set is implemented by arrows through subobjects
  preserves the copies of `M₀` and relative independence of finite tuples, so it is an arrow
  by the finite criterion of Lemma 11.4 (`infra_11_4_extend_of_preserves`). Arrows preserve
  relative independence (`PointedSystemMap.preservesRelIndep`) and reflect it
  (`PointedSystemEmb.indepOver_reflect`).

**Fidelity.**
- Componentwise strongness is a hypothesis of `SatisfiesExhaustion` (the map is given as a
  `SystemArrow`), so only the additional arrow condition is proved, as in the text.
- The same finite-character statement is used for the union of the alternating chain of matches
  in the proof of homogeneity (`RouteScheme.exists_iso_of_match`), where the text says "The
  union is a bijection preserving and reflecting every atomic formula, hence an isomorphism of
  systems"; there the stages are implemented through sections of a smaller input level, so
  reflection of relative independence along the section `X' → X` is used as well.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

namespace RouteScheme.Receiving

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {A : RouteScheme K S}
  (E : Receiving A)

/-- **The exhaustion criterion** (Definition 5.2(4)) for the scheme of the first route. -/
theorem scheme_exhaustion (F : TermTemplate K S) : SatisfiesExhaustion (E.scheme F) where
  exhaustion := by
    intro μ hμ X Y f α xs hα hmono hcov hdiag
    refine A.loc X Y f (fun s => ?_)
    have hrange : ∀ m n, m ≤ n → ∀ i, ∃ j, xs n j = xs m i := by
      intro m n hmn
      induction hmn with
      | refl => exact fun i => ⟨i, rfl⟩
      | step _ ih =>
        rename_i k _
        intro i
        obtain ⟨j, hj⟩ := ih i
        obtain ⟨e, he⟩ := hmono k
        exact ⟨e j, (he j).trans hj⟩
    choose N idx hN using hcov
    obtain ⟨g, ⟨hg, -⟩, hgf⟩ := (E.DEq_iff_iso hμ (xs (s.sup N)) _ (hα (s.sup N))).mp
      (hdiag (s.sup N))
    refine ⟨μ, E.sub hμ, X, Y, SystemArrow.refl _, SystemArrow.refl _, g, A.permitted_refl X,
      A.permitted_refl Y, hg, fun o ho => ⟨o, rfl, ?_⟩⟩
    obtain ⟨j, hj⟩ := hrange (N o) (s.sup N) (Finset.le_sup ho) (idx o)
    have hjo : xs (s.sup N) j = o := hj.trans (hN o)
    rw [← hjo]
    exact (hgf j).symm

end RouteScheme.Receiving

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **Finite character of the arrows of `G_L`** (Lemma 11.4, finite relative-independence
criterion; `AEC/Section11/text.md:130`). A system embedding between two objects which, on every
finite set of occurrences, is implemented by arrows through subobjects `X' → X`, `X' → Y'`,
`Y' → Y` is an arrow. -/
theorem GLPreScheme.permitted_of_local [CategoricalUnbounded K] (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hμ0 : D.lam0 ≤ μ) (X Y : P.Object μ hμ)
    (F : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y))
    (hloc : ∀ s : Finset (Occurrence K (glShape n) (P.asSystem hμ X)),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : D.lam0 ≤ κ) (X' Y' : P.Object κ hκ)
        (i : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hμ X))
        (j : SystemArrow K (glShape n) (P.asSystem hκ Y') (P.asSystem hμ Y))
        (h : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hκ Y')),
        P.permitted X' X i ∧ P.permitted Y' Y j ∧ P.permitted X' Y' h ∧
        ∀ o ∈ s, ∃ o' : Occurrence K (glShape n) (P.asSystem hκ X'),
          i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) :
    P.permitted X Y F := by
  classical
  have hXl : (P.face hμ X).LargeVertices D := (P.uniform hμ X).largeVertices hμ0
  have hYl : (P.face hμ Y).LargeVertices D := (P.uniform hμ Y).largeVertices hμ0
  -- the vertexwise form of the local implementation, for a finite set at one vertex
  have himp : ∀ (t : Finset (Fin n)) (Fs : Finset ((P.face hμ X).vertex t).carrier),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : D.lam0 ≤ κ) (X' Y' : P.Object κ hκ)
        (fi : PointedSystemMap (P.point hκ X') (P.point hμ X))
        (fj : PointedSystemMap (P.point hκ Y') (P.point hμ Y))
        (fh : PointedSystemMap (P.point hκ X') (P.point hκ Y')),
        ∀ x ∈ Fs, ∃ x' : ((P.face hκ X').vertex t).carrier, fi.onVertex t x' = x ∧
          fj.onVertex t (fh.onVertex t x') = F.onVertex ⟨t⟩ x := by
    intro t Fs
    obtain ⟨κ, hκ, hκ0, X', Y', i, j, h, ⟨fi, rfl⟩, ⟨fj, rfl⟩, ⟨fh, rfl⟩, hs⟩ :=
      hloc (Fs.image (fun x => (⟨⟨t⟩, x⟩ : Occurrence K (glShape n) (P.asSystem hμ X))))
    refine ⟨κ, hκ, hκ0, X', Y', fi, fj, fh, fun x hx => ?_⟩
    obtain ⟨⟨w, x'⟩, e₁, e₂⟩ := hs _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨rfl, e₁⟩ := Sigma.mk.inj_iff.mp e₁
    exact ⟨x', eq_of_heq e₁, eq_of_heq (Sigma.mk.inj_iff.mp e₂).2⟩
  let emb : PointedSystemEmb (P.point hμ X) (P.point hμ Y) :=
    { onVertex := fun t => F.onVertex ⟨t⟩
      onVertex_strong := fun t => F.onVertex_strong ⟨t⟩
      comm := fun {s t} hst => F.comm (i := ⟨s⟩) (j := ⟨t⟩) hst
      pointed := by
        intro t
        ext m
        obtain ⟨κ, hκ, hκ0, X', Y', fi, fj, fh, hx⟩ := himp t {(P.point hμ X).copy t m}
        obtain ⟨x', e₁, e₂⟩ := hx _ (Finset.mem_singleton_self _)
        have hx' : x' = (P.point hκ X').copy t m := by
          apply (fi.onVertex t).injective
          rw [e₁]
          exact (DFunLike.congr_fun (fi.pointed t) m).symm
        change F.onVertex ⟨t⟩ ((P.point hμ X).copy t m) = (P.point hμ Y).copy t m
        rw [← e₂, hx']
        have e₃ := DFunLike.congr_fun (fh.pointed t) m
        have e₄ := DFunLike.congr_fun (fj.pointed t) m
        simp only [Language.Embedding.comp_apply] at e₃ e₄
        rw [e₃, e₄] }
  have hpres : emb.PreservesRelIndep := by
    intro t Fs hFs hind
    obtain ⟨κ, hκ, hκ0, X', Y', fi, fj, fh, hx⟩ := himp t hFs.toFinset
    have hX'l : (P.face hκ X').LargeVertices D := (P.uniform hκ X').largeVertices hκ0
    have hY'l : (P.face hκ Y').LargeVertices D := (P.uniform hκ Y').largeVertices hκ0
    let Fs' : Set ((P.face hκ X').vertex t).carrier := fi.onVertex t ⁻¹' Fs
    have hFs' : Fs'.Finite := hFs.preimage (fi.onVertex t).injective.injOn
    have himg : fi.onVertex t '' Fs' = Fs := by
      ext x
      constructor
      · rintro ⟨x', hx', rfl⟩
        exact hx'
      · intro hxF
        obtain ⟨x', e₁, -⟩ := hx x (hFs.mem_toFinset.mpr hxF)
        exact ⟨x', by rw [Set.mem_preimage, e₁]; exact hxF, e₁⟩
    obtain ⟨R, Q, hR, hQ, hRQ⟩ := fi.extends_witness
    have h1 : (P.face hκ X').IndepOver t Fs' :=
      PointedSystemEmb.indepOver_reflect hD hls0 hX'l hXl fi.toEmb hR hQ hRQ t Fs'
        (by rw [show fi.toEmb.onVertex t '' Fs' = Fs from himg]; exact hind)
    have h2 : (P.face hκ Y').IndepOver t (fh.onVertex t '' Fs') :=
      PointedSystemMap.preservesRelIndep K D hD hls0 hX'l hY'l fh t Fs' hFs' h1
    have h3 : (P.face hμ Y).IndepOver t (fj.onVertex t '' (fh.onVertex t '' Fs')) :=
      PointedSystemMap.preservesRelIndep K D hD hls0 hY'l hYl fj t _ (hFs'.image _) h2
    have himg' : fj.onVertex t '' (fh.onVertex t '' Fs') = emb.onVertex t '' Fs := by
      ext y
      constructor
      · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
        obtain ⟨x'', e₁, e₂⟩ := hx (fi.onVertex t x') (hFs.mem_toFinset.mpr hx')
        obtain rfl : x'' = x' := (fi.onVertex t).injective e₁
        exact ⟨fi.onVertex t x'', hx', e₂.symm⟩
      · rintro ⟨x, hxF, rfl⟩
        obtain ⟨x', e₁, e₂⟩ := hx x (hFs.mem_toFinset.mpr hxF)
        exact ⟨fh.onVertex t x', ⟨x', by rw [Set.mem_preimage, e₁]; exact hxF, rfl⟩, e₂⟩
    rw [← himg']
    exact h3
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 _ _ (P.point hμ X)
    (P.point hμ Y) hXl hYl emb hpres (P.face hμ X).piece (P.point hμ X).piece_witnessing
  let psm : PointedSystemMap (P.point hμ X) (P.point hμ Y) :=
    { onVertex := emb.onVertex
      onVertex_strong := emb.onVertex_strong
      comm := emb.comm
      pointed := emb.pointed
      extends_witness := ⟨(P.face hμ X).piece, Q, (P.point hμ X).piece_witnessing, hQ, hRQ⟩ }
  exact ⟨psm, SystemArrow.ext fun v => rfl⟩

end
end AEC
