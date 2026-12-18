/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7TemplateDef
public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116
public import LeanPool.AbstractElementaryCategoricity.Section11.GLPreScheme
public import LeanPool.AbstractElementaryCategoricity.Section5.SingleModelScheme

/-!
- result: Proposition 11.7, term presentations (Stage B3)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "Proposition 11.6 supplies term presentations and mixed presentation arrows before
  categoricity. By the assumed categoricity, every object at an input level is isomorphic to its
  presentation."
- clause: Definition 5.2(2) (`AEC/Section5/text.md`): "For every well-order `I` of eligible
  cardinality `µ`, `F(I)` is an object of `C_µ`. Its elements are represented by labels applied
  to finite increasing lists from `I`; equality, the symbols of the system structure, and the
  specified maps are evaluated from the labels and the finite order and equality patterns.
  Substitution of positions along an order embedding induces an arrow, including when the source
  and target levels differ. Every object at a level is isomorphic to a well-ordered
  presentation."

`GLPreScheme.TermPresentations P b` is the data of `TermPresentationData` (Definition 5.2(2))
for a structural pre-scheme `P`, without the naturality clause of Definition 5.2(3) (which
mentions diagrams, not yet part of a pre-scheme), at the eligible levels `μ ≥ b`.
`GLPreScheme.exists_termPresentations` proves it from Proposition 11.6 and categoricity.

**Proof notes (Dec 14).**
- Route. The template is `glTemplate T σ` for the pointed order template `T` of Proposition 11.6
  and any fixed concatenation order `σ`: for an index order `I`, every tile and buffer is
  `I ×ₗ ℚ` (`text.md:108` "for a presentation indexed by a well-order H, one can use H × Q").
  `F(I)` is an object of `C_µ` by `Prop116Presents` and the realization clause of the pre-scheme
  (`GLPreScheme.realize`): the object is a code, identified with `F(I)` by a vertexwise
  isomorphism commuting with the specified maps (`e`, `e_edge`), not by equality. Substitution
  arrows are `Prop116Arrows` conjugated by these isomorphisms. "Every object at a level is
  isomorphic to a well-ordered presentation" is categoricity at the level, applied to the
  presentation of the well-order `lvlOrder μ`.
- Threshold. Proposition 11.6 holds for `μ ≥ μ₀` ("µ sufficiently large for the pointed
  pregeometry and the no-proper-pair conclusion"); the fields are therefore stated for the
  eligible `μ ≥ b`, with `b = μ₀`. Proposition 11.7 concludes "on an unbounded further class".
- Categoricity is used only in `onto`. The hypotheses `E`, `hT : EligibleSubclass E T` of
  Proposition 11.7 are not used.
- Finite supports. The pattern clauses of `TermTemplate.FiniteSupport` are not taken from
  `OrderPresentation.pattern_determines`; they follow from substitution and order amalgamation
  (`TermTemplate.FiniteSupport.ofSubstitution`), which is also the route of the naturality clause
  (`text.md:128` "Order embeddings and order amalgamation make the diagrams natural on term
  tuples").
- Naturality (Definition 5.2(3)) is not a field. In `infra_11_7_template_arrows`,
  `TermPresentations.exists_amalgam_arrows` gives, for term lists on `I` and their
  `ρ`-substitutes on `J`, two permitted arrows into the presentation of a well-ordered amalgam at
  level `max μ ν` that send the two lists to the same list, and
  `TermPresentations.natural_of_preserved` derives the clause for any relation on lists that is
  symmetric, transitive and preserved by permitted arrows on lists bounded at both levels
  (`WorkingScheme.diagram_preserved`). Remaining for the `natural` field of
  `TermPresentationData W`: the diagrams of `W` themselves (Stage B8).
- The same pointed template and threshold as the reversal argument can be used:
  `GLPreScheme.tiledTermPresentations P T σ b` takes the clauses `Prop116Presents`,
  `Prop116Arrows` above `b` as hypotheses (e.g. `TiledFacts.presents`, `TiledFacts.arrows`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
  {L : Set (Finset (Fin n))}

/-- **Definition 5.2(2) for a structural pre-scheme**, at the eligible levels `μ ≥ b`: a
finite-support term template; for every well-order `I` of eligible cardinality `μ`, an object
`pres I` identified with `F(I)` vertexwise, commuting with the specified maps; substitution along
an order embedding of such well-orders is a permitted arrow, also between different levels; and
every object is isomorphic to a well-ordered presentation. The fields are those of
`TermPresentationData`, except `natural`. -/
structure GLPreScheme.TermPresentations (P : GLPreScheme D n L) (b : Cardinal.{u}) where
  /-- The term template presenting geometric systems in the preliminary scheme. -/
  template : TermTemplate K (glShape n)
  /-- The finite-support operations of the chosen geometric template. -/
  fs : template.FiniteSupport
  /-- The preliminary scheme object realizing the template at an eligible level and order. -/
  pres : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (_ : b ≤ μ) (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I], #I = μ → P.Object μ hμ
  /-- The vertexwise identifications of the template with the chosen preliminary object. -/
  e : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hb : b ≤ μ) (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] (hI : #I = μ) (v : (glShape n).Vertex),
    ((template.present I).obj v).carrier ≃[K.τ]
      ((P.asSystem hμ (pres hμ hb I hI)).obj v).carrier
  e_edge : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hb : b ≤ μ) (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] (hI : #I = μ) {i j : (glShape n).Vertex}
    (h : (glShape n).specified i j) (x : ((template.present I).obj i).carrier),
    (P.asSystem hμ (pres hμ hb I hI)).edge h (e hμ hb I hI i x) =
      e hμ hb I hI j ((template.present I).edge h x)
  arrow : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible) (hbμ : b ≤ μ)
    (hbν : b ≤ ν) (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν) (f : I ↪o J),
    ∃ arr : SystemArrow K (glShape n) (P.asSystem hμ (pres hμ hbμ I hI))
        (P.asSystem hν (pres hν hbν J hJ)),
      P.permitted (pres hμ hbμ I hI) (pres hν hbν J hJ) arr ∧
      ∀ v x, arr.onVertex v (e hμ hbμ I hI v x) =
        e hν hbν J hJ v ((template.onOrder f).onVertex v x)
  onto : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hb : b ≤ μ) (X : P.Object μ hμ),
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I) (hI : #I = μ)
      (φ : SystemArrow K (glShape n) (P.asSystem hμ (pres hμ hb I hI)) (P.asSystem hμ X)),
      P.IsStructIso (pres hμ hb I hI) X φ

/-! ### The tiled presentation of an index order as an object of the pre-scheme -/

/-- A code of the tiled presentation of the index order `I` in the pre-scheme `P`: a pointed
system `X` presented by the template on `glTiled I` (Proposition 11.6), an object of `P`, and an
isomorphism of `X` with the face of that object (the realization clause of `P`). -/
structure GLPreScheme.TiledCode (P : GLPreScheme D n L) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (I : Type u)
    [LinearOrder I] where
  /-- The geometric system represented by the tiled code. -/
  X : GeometricSystem K n L
  /-- The pointed data of the geometric system represented by the tiled code. -/
  PX : X.IsPointed D
  /-- The presentation of the pointed system by the tiled order constructed from the input order. -/
  pX : TiledPresentation T (glTiled T.J₀ σ I) PX
  /-- The corresponding preliminary scheme object at the eligible level. -/
  obj : P.Object μ hμ
  /-- The geometric comparison from the coded system to the system of that scheme object. -/
  φ : GeometricArrow K X (P.face hμ obj)
  pointed : φ.IsPointed PX (P.point hμ obj)
  bij : ∀ t, Function.Bijective (φ.onVertex t)
  onto : ∀ s (hs : s ∈ L), φ.onVertex s '' X.piece s hs = (P.face hμ obj).piece s hs

/-- Proposition 11.6 ("The order template E gives a presentation in G_L") and the realization
clause of the pre-scheme: the tiled presentation of an index order of eligible size is coded. -/
theorem GLPreScheme.exists_tiledCode (P : GLPreScheme D n L) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (I : Type u)
    [LinearOrder I] (hI : #I = μ) (hpres : Prop116Presents T n L μ) :
    Nonempty (P.TiledCode T σ hμ I) := by
  obtain ⟨X, PX, hX, -, ⟨pX⟩⟩ :=
    hpres σ (glTiled T.J₀ σ I) (glTiled_isAt σ I hI (P.eligible_infinite μ hμ))
  obtain ⟨Y, φ, hφ, hbij, honto⟩ := P.realize μ hμ X PX hX
  exact ⟨⟨X, PX, pX, Y, φ, hφ, hbij, honto⟩⟩

namespace GLPreScheme.TiledCode

variable {P : GLPreScheme D n L} {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ}
  {μ ν : Cardinal.{u}} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible} {I J : Type u}
  [LinearOrder I] [LinearOrder J]

/-- The isomorphism of the presented system with the face of its code, at a vertex. -/
noncomputable def faceEquiv (c : P.TiledCode T σ hμ I) (t : Finset (Fin n)) :
    (c.X.vertex t).carrier ≃[K.τ] ((P.face hμ c.obj).vertex t).carrier where
  toEquiv := Equiv.ofBijective _ (c.bij t)
  map_fun' := fun f x => (c.φ.onVertex t).map_fun f x
  map_rel' := fun r x => (c.φ.onVertex t).map_rel r x

/-- The identification of `F(I)` with the coded object, at a vertex. -/
noncomputable def equiv (c : P.TiledCode T σ hμ I) [Nonempty I] (v : (glShape n).Vertex) :
    (((glTemplate T σ).present I).obj v).carrier ≃[K.τ]
      ((P.asSystem hμ c.obj).obj v).carrier :=
  (c.faceEquiv v.down).comp (c.pX.iso v.down).symm

theorem equiv_iso (c : P.TiledCode T σ hμ I) [Nonempty I] (s : Finset (Fin n))
    (y : (c.X.vertex s).carrier) :
    c.equiv ⟨s⟩ (c.pX.iso s y) = c.φ.onVertex s y := by
  change c.φ.onVertex s ((c.pX.iso s).symm (c.pX.iso s y)) = c.φ.onVertex s y
  rw [Language.Equiv.symm_apply_apply]

/-- The identifications commute with the specified maps. -/
theorem equiv_edge (c : P.TiledCode T σ hμ I) [Nonempty I] {i j : (glShape n).Vertex}
    (h : (glShape n).specified i j) (x : (((glTemplate T σ).present I).obj i).carrier) :
    (P.asSystem hμ c.obj).edge h (c.equiv i x) =
      c.equiv j (((glTemplate T σ).present I).edge h x) := by
  cases i with | up s
  cases j with | up t
  have hst : s ⊆ t := h
  obtain ⟨y, rfl⟩ := (c.pX.iso s).surjective x
  have h1 : ((glTemplate T σ).present I).edge h (c.pX.iso s y) = c.pX.iso t (c.X.le hst y) :=
    (c.pX.comm hst y).symm
  rw [h1, equiv_iso, equiv_iso]
  have hc := DFunLike.congr_fun (c.φ.comm hst) y
  simp only [Language.Embedding.comp_apply] at hc
  exact hc.symm

/-- **Substitution arrows** (Proposition 11.6(2), Definition 5.2(2)): an order embedding of index
orders induces a permitted arrow of the coded presentations, also between different levels,
which is the template map through the identifications. -/
theorem exists_arrow [Nonempty I] [Nonempty J] (cI : P.TiledCode T σ hμ I)
    (cJ : P.TiledCode T σ hν J) (harr : Prop116Arrows T n L μ ν) (hI : #I = μ) (hJ : #J = ν)
    (f : I ↪o J) :
    ∃ arr : SystemArrow K (glShape n) (P.asSystem hμ cI.obj) (P.asSystem hν cJ.obj),
      P.permitted cI.obj cJ.obj arr ∧
      ∀ v x, arr.onVertex v (cI.equiv v x) =
        cJ.equiv v (((glTemplate T σ).onOrder f).onVertex v x) := by
  obtain ⟨g, hg⟩ := harr σ (glTiled T.J₀ σ I) (glTiled T.J₀ σ J)
    (glTiled_isAt σ I hI (P.eligible_infinite μ hμ))
    (glTiled_isAt σ J hJ (P.eligible_infinite ν hν))
    cI.X cJ.X cI.PX cJ.PX cI.pX cJ.pX (glTiledEmb T.J₀ σ f)
  obtain ⟨ψ, ψbij, ψonto, hψφ, -⟩ := cI.φ.exists_inverse cI.bij cI.onto
  have hψ : ψ.IsPointed (P.point hμ cI.obj) cI.PX :=
    GeometricArrow.isPointed_of_leftInverse cI.pointed hψφ
  obtain ⟨g1, hg1⟩ := PointedSystemMap.exists_iso_comp ψ hψ ψbij ψonto g
  obtain ⟨g2, hg2⟩ := PointedSystemMap.exists_comp_iso g1 cJ.φ cJ.pointed cJ.bij cJ.onto
  refine ⟨g2.toSystemArrow, ⟨g2, rfl⟩, fun v x => ?_⟩
  cases v with | up s
  obtain ⟨y, rfl⟩ := (cI.pX.iso s).surjective x
  have h1 : ((glTemplate T σ).onOrder f).onVertex ⟨s⟩ (cI.pX.iso s y) =
      cJ.pX.iso s (g.onVertex s y) := (hg s y).symm
  rw [h1, equiv_iso, equiv_iso]
  change g2.onVertex s (cI.φ.onVertex s y) = cJ.φ.onVertex s (g.onVertex s y)
  rw [hg2, Language.Embedding.comp_apply, hg1, Language.Embedding.comp_apply, hψφ]

end GLPreScheme.TiledCode

/-- **Categoricity** (`text.md:114` "By the assumed categoricity, every object at an input level
is isomorphic to its presentation"): two objects of a categorical level are structurally
isomorphic. -/
theorem GLPreScheme.exists_structIso_of_categorical (P : GLPreScheme D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hcat : GLCategoricalAt D n L μ) (X Y : P.Object μ hμ) :
    ∃ φ : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y),
      P.IsStructIso X Y φ := by
  obtain ⟨f, hf⟩ := hcat _ _ (P.point hμ X) (P.point hμ Y) (P.uniform hμ X) (P.uniform hμ Y)
  exact ⟨f.toSystemArrow, ⟨f, rfl⟩, fun v => hf v.down⟩

/-- A chosen code of the tiled presentation of an index order. -/
noncomputable def GLPreScheme.tiledCode (P : GLPreScheme D n L) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (I : Type u)
    [LinearOrder I] (hI : #I = μ) (hpres : Prop116Presents T n L μ) : P.TiledCode T σ hμ I :=
  Classical.choice (P.exists_tiledCode T σ hμ I hI hpres)

/-- **The tiled term presentations of a pre-scheme** (Definition 5.2(2); `text.md:114`), from
the presentation and arrow clauses of Proposition 11.6 and categoricity, at the eligible levels
`μ ≥ b`. The template is `glTemplate T σ` with the finite supports `glFiniteSupport T σ`. -/
noncomputable def GLPreScheme.tiledTermPresentations (P : GLPreScheme D n L)
    (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (b : Cardinal.{u})
    (hpres : ∀ μ ∈ P.eligible, b ≤ μ → Prop116Presents T n L μ)
    (harr : ∀ μ ∈ P.eligible, ∀ ν ∈ P.eligible, b ≤ μ → b ≤ ν → Prop116Arrows T n L μ ν)
    (hcat : ∀ μ ∈ P.eligible, b ≤ μ → GLCategoricalAt D n L μ) : P.TermPresentations b where
  template := glTemplate T σ
  fs := glFiniteSupport T σ
  pres := fun {μ} hμ hb I _ _ _ hI => (P.tiledCode T σ hμ I hI (hpres μ hμ hb)).obj
  e := fun {μ} hμ hb I _ _ _ hI v => (P.tiledCode T σ hμ I hI (hpres μ hμ hb)).equiv v
  e_edge := fun {μ} hμ hb I _ _ _ hI {_i _j} h x =>
    (P.tiledCode T σ hμ I hI (hpres μ hμ hb)).equiv_edge h x
  arrow := fun {μ ν} hμ hν hbμ hbν I J _ _ _ _ _ _ hI hJ f =>
    (P.tiledCode T σ hμ I hI (hpres μ hμ hbμ)).exists_arrow
      (P.tiledCode T σ hν J hJ (hpres ν hν hbν)) (harr μ hμ ν hν hbμ hbν) hI hJ f
  onto := fun {μ} hμ hb X =>
    ⟨lvlOrder μ, inferInstance, inferInstance, inferInstance,
      mk_lvlOrder (P.eligible_infinite μ hμ),
      P.exists_structIso_of_categorical hμ (hcat μ hμ hb) _ X⟩


/-- **Proposition 11.7, term presentations** (`text.md:114`): "Proposition 11.6 supplies term
presentations and mixed presentation arrows before categoricity. By the assumed categoricity,
every object at an input level is isomorphic to its presentation." For a structural pre-scheme
`P` whose levels are categorical, Definition 5.2(2) holds at the eligible levels above the
threshold of Proposition 11.6. -/
theorem GLPreScheme.exists_termPresentations (K : AbstractElementaryClass.{u})
    [CategoricalUnbounded K] (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (hls0 : ls K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (P : GLPreScheme D n L) (T : Set Cardinal.{u}) (hPT : P.eligible ⊆ T)
    (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ b : Cardinal.{u}, Nonempty (P.TermPresentations b) := by
  obtain ⟨Tm, μ0, hlev, harr⟩ := proposition_11_6 K D hD hD0 hls0 hL
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ActiveLabel L)
  exact ⟨μ0, ⟨P.tiledTermPresentations Tm ⟨f, hf⟩ μ0
    (fun μ hμ hb => (hlev μ hb (P.eligible_infinite μ hμ)).1)
    (fun μ hμ ν hν hbμ hbν =>
      harr μ ν hbμ (P.eligible_infinite μ hμ) hbν (P.eligible_infinite ν hν))
    (fun μ hμ _ => hcat μ (hPT hμ))⟩⟩

end
end AEC
