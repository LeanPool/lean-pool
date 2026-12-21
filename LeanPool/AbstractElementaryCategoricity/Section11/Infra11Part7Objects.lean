/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledOrbitBound
public import LeanPool.AbstractElementaryCategoricity.Section11.GLShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7AssemblePackage

/-!
- result: Proposition 11.7 (Conditional working package)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- step: Proposition 11.6 supplies term presentations and mixed presentation arrows before
  categoricity.
- arrows: On an unbounded further class of sufficiently closed levels, it satisfies the full
  working package of Definition 5.2, with its actual system isomorphisms and its arrows from
  Definition 11.1. (The face `face X` is the scheme's own presentation of `X` as a pointed
  geometric system; permitted arrows are the pointed geometric arrows read through these faces.)
- excerpt: Proof. The structural conditions are Lemma 11.5. Proposition 11.6 supplies term
  presentations and mixed presentation arrows before categoricity. By the assumed categoricity,
  every object at an input level is isomorphic to its presentation.

**Proof notes (Dec 14, final).** The theorem is proved, with no `sorry` and no hypothesis beyond
those of the statement; the proof is `infra_11_7_package` (`infra_11_7_assemble_package.lean`).

*Statement.* Repaired earlier (Stage A of the 11.7 repair plan): the scheme lives on the fixed
shape `glShape n` of Definition 11.1, and a uniform pointed system is realized by an object up to
isomorphism (aec.tex 4428 "isomorphic to its presentation"), not literally. Unchanged here.

*Route, following `text.md:110`–`132`.*
1. "The structural conditions are Lemma 11.5": `infra_11_7_prescheme` (objects are codes, arrows
   are the `PointedSystemMap`s read through the faces), `GLPreScheme.chain_union_arrows_linear`
   (chain unions over arbitrary linear orders).
2. Term presentations and "every object ... is isomorphic to its presentation":
   `GLPreScheme.exists_termPresentations` (`infra_11_7_template*.lean`).
3. Orbit bound and reversal (`text.md:116`–`120`): `infra_11_7_orbit_bound`,
   `infra_11_7_reversal_on`, read for the pre-scheme by `GLPreScheme.orbit_bound`
   (`infra_11_7_assemble_route.lean`) and `GLPreScheme.reversal_on`.
4. Mixed downward closure (`text.md:122`): `GLPreScheme.mixed_downward`.
5. "We now apply the first route of Proposition 5.8" (`text.md:124`–`128`). The Lean
   `proposition_5_8` is only a residual, so the first route is formalized here, for an abstract
   input `RouteScheme` (objects, arrows, categoricity, mixed downward closure, reversal, orbit
   bound, finite character of the arrow condition):
   - `infra_11_7_diagrams.lean`: the level-`κ` comparison `RouteScheme.Cmp` (a list lies in a
     level-`κ` subobject; two choices lie in a third; reversal makes it symmetric);
   - `infra_11_7_diagrams_stab.lean`: stabilization of the comparisons by the `b⁺`-chain of
     strict refinements (`RouteScheme.Jump.false`, `exists_stab`), and the monotone bound `Theta`;
   - `infra_11_7_diagrams_iso.lean`: the stabilized comparison `SCmp` and homogeneity at a
     receiving level of countable cofinality by countable alternating matching
     (`exists_iso_of_match`);
   - `infra_11_7_diagrams_scheme.lean`: receiving levels, `Receiving.DEq`, the `WorkingScheme`
     `Receiving.scheme` with all diagram fields, including `diagram_iso` and
     `diagram_count_bound`;
   - `infra_11_7_saturation.lean`: `IsSaturated`;
   - `infra_11_7_natural.lean`: `HasTermPresentations`, with naturality from
     `TermPresentations.natural_of_preserved` (order amalgamation).
6. Exhaustion (`text.md:130`): `infra_11_7_exhaustion.lean`. `Receiving.scheme_exhaustion`
   handles each finite tuple at a stage containing it, where the diagram match is realized by a
   system isomorphism; `GLPreScheme.permitted_of_local` is the finite relative-independence
   criterion of Lemma 11.4 (`infra_11_4_extend_of_preserves`).
7. The output class: the levels `μ ≥ b` of the pre-scheme of countable cofinality with
   `upLevel σ < μ` for all `σ < μ`, where `upLevel σ` is an input level above the stabilization
   bound `Theta σ` (`text.md:128` "Choose receiving levels which remain eligible, are strictly
   closed under the resulting arity bounds, and have sufficiently large smaller input levels
   below them for every bounded request"). It is an eligible subclass of `T` by
   `EligibleSubclass.tail`, `.countableCofinality` and `.strictlyClosedUnder` (Convention 5.3).

*Differences from the wording of the text; none changes a hypothesis.*
- Projections between comparison levels are onto (`text.md:126`, `AEC/Section5/text.md:130`
  "an object at level κ embeds into one at level γ by identifying it with a chart and using an
  order arrow"): `RouteScheme.exists_up` uses categoricity at `κ` and a level-`κ` section of an
  object of level `γ` (mixed downward closure) instead of the chart.
- Lists are measured by the number of their distinct entries, so that reversal and
  stabilization apply to lists indexed by any type.
- `WorkingScheme.DiagramEq` is a relation on lists of every length and `IsSaturated` allows a
  witness in an object of any level, also a smaller one, where the witness need not be bounded.
  Definition 5.2(3) speaks of bounded lists and of witnesses at larger levels only. To meet the
  Lean clauses as stated, diagrams are read after one fixed arrow `X → lift X` into an object of
  a higher input level; on lists bounded at the level of their object this is the stabilized
  comparison of the text (`Receiving.DEq_iff_scmp`). The realization in the saturation clause is
  found in the given object (`Z = X`).
- "The union is a bijection preserving and reflecting every atomic formula, hence an
  isomorphism of systems" (`AEC/Section5/text.md:134`): that the union is an arrow of `G_L` is
  proved by the finite criterion of Lemma 11.4 (`GLPreScheme.permitted_of_local`), using that
  arrows preserve and reflect relative independence; the same statement gives exhaustion.
- Structural isomorphisms of the scheme are the arrows of `G_L` that are bijective at every
  vertex ("its actual system isomorphisms").

*Not used.* Theorem 1.3, Theorem 14.5, Proposition 5.9, and the `True` placeholders
`infra_11_7_*` of `ResultsSupport.lean`. Strong-limit closure of the receiving levels is not
needed by this proof and is not imposed.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_7_objects (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (E T : Set Cardinal.{u})
    (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ W : WorkingScheme K (glShape n), IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L,
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        (face μ hμ X).G.UniformAt μ ∧ (face μ hμ X).F.vertex = glVertex n) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
        G.UniformAt μ →
        ∃ (X : W.Object μ hμ) (φ : GeometricArrow K G (face μ hμ X).G),
          φ.IsPointed PG (face μ hμ X).PG ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
          ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face μ hμ X).G.piece s hs) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y)),
        W.permitted (X := X) (Y := Y) sf ↔
          ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
            SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
        ∃ sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y),
          SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) :=
  infra_11_7_package K D hD hD0 hls0 hL E T hT hcat

end
end AEC
