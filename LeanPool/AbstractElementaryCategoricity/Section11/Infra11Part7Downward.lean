/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7DownwardOrder
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Reversal
public import LeanPool.AbstractElementaryCategoricity.Section11.GLPreScheme

/-!
- result: Proposition 11.7, mixed downward closure (Stage B7), and the reversal input for
  the pre-scheme
- source: source/openai-tex/build/sections/11-geometric-systems.tex:438-447
- excerpt: "Mixed Löwenheim–Skolem closure also has the required form. In a presentation,
  close the supports of a prescribed small set under finitely many intermediate and exterior
  positions in every tile and buffer, repeat countably many times, and pad each order to the
  chosen smaller eligible size. The resulting dense endpoint-free suborders give a small
  presentation containing the set. The initial pointed order is retained in full. Its
  inclusion is an arrow by Proposition 11.6. Transport through a presentation of an arbitrary
  large object gives mixed containment; coherence supplies comparisons between such
  subobjects."

**Organisation.**
- `exists_dense_suborder`, `TiledOrders.exists_small_embedding`
  (`infra_11_7_downward_order.lean`): the closure and padding in every tile and buffer.
- `infra_11_7_downward_presentation`: "The resulting dense endpoint-free suborders give a
  small presentation containing the set ... Its inclusion is an arrow by Proposition 11.6."
  No categoricity is used.
- `infra_11_7_downward_system`: "Transport through a presentation of an arbitrary large
  object gives mixed containment", for pointed uniform systems. Categoricity is used at the
  large level only, to identify the object with a presentation (`text.md:114`).
- `GLPreScheme.mixed_downward`: the clause `HasMixedDownward.downward` of Definition 5.2(2)
  for the objects and permitted arrows of the pre-scheme. The small presentation is realized
  by an object code through `GLPreScheme.realize`.
- `GLPreScheme.reversal_on`: `infra_11_7_reversal_on` for objects and permitted arrows of the
  pre-scheme, the reversal input of the first route of Proposition 5.8.

**Fidelity.**
- The set of `ν` occurrences is first written by terms; the prescribed positions are the
  finitely many support positions of each term (`text.md:122` "the supports of a prescribed
  small set").
- The text closes first and pads afterwards; `exists_dense_suborder` pads the prescribed set
  to size `ν` first and then closes `ω` times, which gives the same suborder property.
- "coherence supplies comparisons between such subobjects" is not part of the downward clause
  of Definition 5.2. It is `GLPreScheme.comparison` and `GLPreScheme.common_section` in
  `infra_11_7_downward_common.lean`, from `GLPreScheme.coherent` (Lemma 11.5).
- The threshold `b` is the one of Proposition 11.6 and Lemma 11.5 (`TiledFacts`); the levels
  of a pre-scheme are only known to be infinite, so it cannot be dropped. Both levels are
  above it since `b ≤ ν ≤ μ`.
- No hypothesis beyond categoricity on a class containing the levels of the pre-scheme is
  used; no closure property of the levels is needed for this clause.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **A small presentation inside a presentation** (`text.md:122`). Given `ν` elements of a
system presented over tiled orders at `μ ≥ ν`, there are tiled suborders at `ν` whose
presentation maps into the given one by the arrow of Proposition 11.6(2), and whose image
contains the given elements. -/
theorem infra_11_7_downward_presentation (T : PointedOrderTemplate D)
    {σ : ActiveLabel L ↪ ℕ} {μ ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνμ : ν ≤ μ)
    (hpres : Prop116Presents T n L ν) (hmaps : Prop116Arrows T n L ν μ)
    (d : TiledOrders T.J₀ σ) (hd : d.IsAt μ)
    {Z : GeometricSystem K n L} {PZ : Z.IsPointed D} (pZ : TiledPresentation T d PZ)
    {χ : Type u} (zs : χ → Σ s, (Z.vertex s).carrier) (hχ : #χ ≤ ν) :
    ∃ (d' : TiledOrders T.J₀ σ) (e : TiledOrders.Embedding d' d), d'.IsAt ν ∧
      ∃ (W : GeometricSystem K n L) (PW : W.IsPointed D) (pW : TiledPresentation T d' PW)
        (f : PointedSystemMap PW PZ),
        W.UniformAt ν ∧ (∀ s, Model.card (W.vertex s) = ν) ∧
        (∀ s (x : (W.vertex s).carrier),
          pZ.iso s (f.onVertex s x) = T.E.map (e.vertexMap s) (pW.iso s x)) ∧
        ∀ j, ∃ w : (W.vertex (zs j).1).carrier, f.onVertex (zs j).1 w = (zs j).2 := by
  classical
  choose terms hterms using fun j => T.E.realize_surjective (pZ.iso (zs j).1 (zs j).2)
  let Args := Σ j : χ, Fin (T.E.arity (terms j).label)
  have hargs : #Args ≤ ν := by
    let f : Args → χ × ULift.{u} ℕ := fun p => (p.1, ⟨p.2.val⟩)
    have hf : Function.Injective f := by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have hij : i = j := congrArg Prod.fst h
      subst j
      have hkl : k = l := Fin.ext (congrArg (fun p => p.2.down) h)
      subst l
      rfl
    calc
      #Args ≤ #(χ × ULift.{u} ℕ) := Cardinal.mk_le_of_injective hf
      _ = #χ * ℵ₀ := by simp
      _ ≤ ν * ν := mul_le_mul' hχ hν
      _ = ν := Cardinal.mul_eq_self hν
  obtain ⟨d', e, hd', hcover⟩ :=
    TiledOrders.exists_small_embedding hν hνμ d hd
      (fun p : Args => ((terms p.1).pos p.2).val) hargs
  obtain ⟨W, PW, hW, hcard, ⟨pW⟩⟩ := hpres σ d' hd'
  obtain ⟨f, hf⟩ := hmaps σ d' d hd' hd W Z PW PZ pW pZ e
  refine ⟨d', e, hd', W, PW, pW, f, hW, hcard, hf, fun j => ?_⟩
  have hpos : ∀ k, (terms j).pos k ∈ Set.range (e.vertexMap (zs j).1) := by
    intro k
    obtain ⟨q, hq⟩ := hcover ⟨j, k⟩
    have hret : d'.Retained (zs j).1 q := by
      intro i hi
      apply ((terms j).pos k).property i
      rw [← hq, e.tileOf_posMap]
      exact hi
    exact ⟨⟨q, hret⟩, Subtype.ext hq⟩
  choose pos hpos using hpos
  have hinc : StrictMono pos := by
    intro k l hkl
    apply (e.vertexMap (zs j).1).lt_iff_lt.mp
    rw [hpos, hpos]
    exact (terms j).increasing hkl
  let t := SupportTerm.mk (terms j).label pos hinc
  refine ⟨(pW.iso (zs j).1).symm (T.E.realize t), ?_⟩
  apply (pZ.iso (zs j).1).injective
  rw [hf, FirstOrder.Language.Equiv.apply_symm_apply, T.E.realize_map]
  have ht : SupportTerm.mk t.label ((e.vertexMap (zs j).1) ∘ t.pos)
      ((e.vertexMap (zs j).1).strictMono.comp t.increasing) = terms j :=
    SupportTerm.ext_of_label_eq rfl (fun k => hpos k)
  rw [ht, hterms]

/-- **Mixed containment for pointed systems** (`text.md:122`: "Transport through a
presentation of an arbitrary large object gives mixed containment"). At a categorical level
`μ`, any `ν` elements of a pointed uniform system lie in the image of an arrow of `G_L` from
a tiled presentation at `ν`, for `b ≤ ν ≤ μ`. -/
theorem infra_11_7_downward_system [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls : ls K ≤ D.lam0) {T : PointedOrderTemplate D} {b : Cardinal.{u}}
    (hT : TiledFacts T n L b) (σ : ActiveLabel L ↪ ℕ) {μ ν : Cardinal.{u}}
    (hbν : b ≤ ν) (hνμ : ν ≤ μ) (cat : GLCategoricalAt D n L μ)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    {χ : Type u} (xs : χ → Σ s, (X.vertex s).carrier) (hχ : #χ ≤ ν) :
    ∃ (d' : TiledOrders T.J₀ σ) (W : GeometricSystem K n L) (PW : W.IsPointed D)
      (_ : TiledPresentation T d' PW) (g : PointedSystemMap PW PX),
      d'.IsAt ν ∧ W.UniformAt ν ∧ (∀ s, Model.card (W.vertex s) = ν) ∧
      ∀ j, ∃ w : (W.vertex (xs j).1).carrier, g.onVertex (xs j).1 w = (xs j).2 := by
  have hinfν : ℵ₀ ≤ ν := hT.inf.trans hbν
  have hbμ : b ≤ μ := hbν.trans hνμ
  obtain ⟨I, inst, hdense, hmin, hmax, hcard, -⟩ := infra_11_6_strips μ (hT.inf.trans hbμ)
  let d : TiledOrders T.J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => inst, fun _ => inst⟩
  have hd : d.IsAt μ :=
    ⟨fun _ => ⟨hdense, hmin, hmax, hcard⟩, fun _ => ⟨hdense, hmin, hmax, hcard⟩⟩
  obtain ⟨Z, PZ, hZ, -, ⟨pZ⟩⟩ := hT.presents μ hbμ σ d hd
  obtain ⟨ψ, hψ⟩ := cat X Z PX PZ hX hZ
  obtain ⟨ψ', -, hψ'ψ, -⟩ :=
    ψ.exists_inverse_iso hD hls (hX.largeVertices (hT.lam.trans hbμ)) hψ
  obtain ⟨d', e, hd', W, PW, pW, f, hW, hWcard, -, hcov⟩ :=
    infra_11_7_downward_presentation T hinfν hνμ (hT.presents ν hbν)
      (hT.arrows ν μ hbν hbμ) d hd pZ (ψ.mapTuple xs) hχ
  refine ⟨d', W, PW, pW, PointedSystemMap.compAt (hT.comp ν hbν) hW f ψ', hd', hW, hWcard,
    fun j => ?_⟩
  obtain ⟨w, hw⟩ := hcov j
  have hw' : f.onVertex (xs j).1 w = ψ.onVertex (xs j).1 (xs j).2 := hw
  exact ⟨w, (PointedSystemMap.compAt_apply (hT.comp ν hbν) hW f ψ' (xs j).1 w).trans
    ((congrArg (ψ'.onVertex (xs j).1) hw').trans (hψ'ψ (xs j).1 (xs j).2))⟩

/-- **Mixed downward closure** (Definition 5.2(2), `HasMixedDownward.downward`; Proposition
11.7, `text.md:122`). Above one threshold, at most `ν` occurrences in an object of level `μ`
lie in the image of a permitted arrow from an object of level `ν ≤ μ`. -/
theorem GLPreScheme.mixed_downward (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (P : GLPreScheme D n L) (hPT : P.eligible ⊆ T) :
    ∃ b : Cardinal.{u}, ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
      (X : P.Object μ hμ) (ι : Type u)
      (occ : ι → Occurrence K (glShape n) (P.asSystem hμ X)),
      b ≤ ν → ν ≤ μ → #ι ≤ ν →
      ∃ Y : P.Object ν hν, ∃ f : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hμ X),
        P.permitted Y X f ∧ ∀ i, ∃ y : Occurrence K (glShape n) (P.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩ := by
  obtain ⟨E, b, hE⟩ := exists_tiledFacts K D hD hD0 hls0 hL
  obtain ⟨labels, hlabels⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨labels, hlabels⟩
  refine ⟨b, fun {μ ν} hμ hν X ι occ hbν hνμ hι => ?_⟩
  obtain ⟨d', W, PW, pW, g, -, hW, -, hcov⟩ :=
    infra_11_7_downward_system hD hls0 hE σ hbν hνμ (hcat μ (hPT hμ)) (P.point hμ X)
      (P.uniform hμ X)
      (fun i => (⟨(occ i).1.down, (occ i).2⟩ : Σ s, ((P.face hμ X).vertex s).carrier)) hι
  obtain ⟨Y, φ, hφ, bij, onto⟩ := P.realize ν hν W PW hW
  obtain ⟨φ', bij', onto', hφ'φ, -⟩ := φ.exists_inverse bij onto
  have hφ' : φ'.IsPointed (P.point hν Y) PW :=
    GeometricArrow.isPointed_of_leftInverse hφ hφ'φ
  obtain ⟨h, hh⟩ := PointedSystemMap.exists_iso_comp φ' hφ' bij' onto' g
  refine ⟨Y, h.toSystemArrow, ⟨h, rfl⟩, fun i => ?_⟩
  obtain ⟨w, hw⟩ := hcov i
  refine ⟨⟨(occ i).1, φ.onVertex (occ i).1.down w⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
  change (occ i).2 = h.onVertex (occ i).1.down (φ.onVertex (occ i).1.down w)
  rw [hh]
  change (occ i).2 = g.onVertex (occ i).1.down
    (φ'.onVertex (occ i).1.down (φ.onVertex (occ i).1.down w))
  rw [hφ'φ]
  exact hw.symm

/-- **Eventual reversal for the pre-scheme** (Proposition 5.8, first route,
`AEC/Section5/text.md:122`: "at all sufficiently large eligible levels, the relation of being
sent to another list by an arrow is reversible on lists of cardinality at most σ";
`AEC/Section11/text.md:120`, `124`). Above one threshold depending on `σ`, every permitted
arrow between two objects of a level is undone on every list of at most `σ` occurrences by a
permitted arrow back. This is `infra_11_7_reversal_on` read through `GLPreScheme.permitted`. -/
theorem GLPreScheme.reversal_on (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (P : GLPreScheme D n L) (hPT : P.eligible ⊆ T) (σ : Cardinal.{u}) :
    ∃ b : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ →
      ∀ (X Y : P.Object μ hμ)
        (f : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
        P.permitted X Y f →
        ∀ (ι : Type u) (xs : ι → Occurrence K (glShape n) (P.asSystem hμ X)), #ι ≤ σ →
          ∃ g : SystemArrow K (glShape n) (P.asSystem hμ Y) (P.asSystem hμ X),
            P.permitted Y X g ∧
            ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2 := by
  obtain ⟨b, hb⟩ := infra_11_7_reversal_on K D hD hD0 hls0 hL T hcat σ
  refine ⟨b, fun {μ} hμ hbμ X Y f hf ι xs hι => ?_⟩
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g, hg⟩ := hb μ (hPT hμ) hbμ ι hι (P.face hμ X) (P.face hμ Y) (P.point hμ X)
    (P.point hμ Y) (P.uniform hμ X) (P.uniform hμ Y) f'
    (fun i => (⟨(xs i).1.down, (xs i).2⟩ : Σ s, ((P.face hμ X).vertex s).carrier))
  refine ⟨g.toSystemArrow, ⟨g, rfl⟩, fun i => ?_⟩
  have h := congrFun hg i
  exact eq_of_heq (Sigma.mk.inj h).2

end
end AEC
