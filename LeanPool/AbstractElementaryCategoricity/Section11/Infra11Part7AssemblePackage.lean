/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Natural
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Prescheme
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7UnionLinear
public import LeanPool.AbstractElementaryCategoricity.Section11.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Downward
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
- result: Proposition 11.7 (Conditional working package), assembly (Stage B10)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:373-501
- excerpt: "On an unbounded further class of sufficiently closed levels, it satisfies the full
  working package of Definition 5.2, with its actual system isomorphisms and its arrows from
  Definition 11.1. The resulting diagrams, saturation, and calculus include mixed arrows between
  eligible levels, and the output class retains the eligible-subclass hypothesis."

`infra_11_7_package` has the statement of `infra_11_7_objects`. The steps follow the proof in
the text:
1. "The structural conditions are Lemma 11.5": the structural pre-scheme `P`
   (`infra_11_7_prescheme`) on a tail of the input class, and its chain unions
   (`GLPreScheme.chain_union_arrows_linear`).
2. "Proposition 11.6 supplies term presentations and mixed presentation arrows before
   categoricity. By the assumed categoricity, every object at an input level is isomorphic to
   its presentation": `GLPreScheme.exists_termPresentations`.
3. Uniform orbit bounds and eventual reversal at each arity: `GLPreScheme.orbit_bound`,
   `GLPreScheme.reversal_on`.
4. "Mixed Löwenheim–Skolem closure also has the required form": `GLPreScheme.mixed_downward`.
5. "We now apply the first route of Proposition 5.8": the pre-scheme above the thresholds is a
   `RouteScheme`; the receiving levels are the levels of countable cofinality of that tail that
   are strictly closed under the choice `upLevel` of an input level above the stabilization
   threshold ("Choose receiving levels which remain eligible, are strictly closed under the
   resulting arity bounds, and have sufficiently large smaller input levels below them for every
   bounded request"). The scheme is `RouteScheme.Receiving.scheme`, with diagrams, homogeneity,
   the count bound, saturation (`scheme_saturated`) and naturality
   (`TermPresentations.scheme_presentations`).
6. "It remains to check the additional exhaustion condition": `scheme_exhaustion`, with the
   finite criterion of Lemma 11.4 in `GLPreScheme.permitted_of_local`.
7. The output class is an eligible subclass of the input class (Convention 5.3: tail, countable
   cofinality, closure under a bound).

The faces are those of the pre-scheme: the object `X` is read as the pointed system
`P.face X`, with the identity identification of vertices, so `permitted` is literally "there
is an arrow of `G_L` with these vertex maps".
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

theorem infra_11_7_package (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
          SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) := by
  classical
  -- 1. the structural pre-scheme (Lemma 11.5)
  obtain ⟨P, hP⟩ := infra_11_7_prescheme K D hD hD0 hls0 hL E T hT hcat
  have hPT : P.eligible ⊆ T := hP.1
  have hcatP : ∀ μ ∈ P.eligible, GLCategoricalAt D n L μ := fun μ hμ => hcat μ (hPT hμ)
  -- 4. mixed downward closure; 2. term presentations
  obtain ⟨bd, hdown⟩ := GLPreScheme.mixed_downward K D hD hD0 hls0 hL T hcat P hPT
  obtain ⟨bT, ⟨Tp⟩⟩ := GLPreScheme.exists_termPresentations K D hD hD0 hls0 hL P T hPT hcat
  let b : Cardinal.{u} := bd ⊔ bT ⊔ D.lam0
  have hbd : bd ≤ b := le_sup_left.trans le_sup_left
  have hbT : bT ≤ b := le_sup_right.trans le_sup_left
  have hb0 : D.lam0 ≤ b := le_sup_right
  -- 5. the input of the first route of Proposition 5.8
  let A : RouteScheme K (glShape n) := P.routeScheme b hcatP
    (fun {μ ν} hμ hν X ι occ hb hνμ hι => hdown hμ hν X ι occ (hbd.trans hb) hνμ hι)
    (fun σ => GLPreScheme.reversal_on K D hD hD0 hls0 hL T hcat P hPT σ)
    (fun α => GLPreScheme.orbit_bound K D hD hD0 hls0 hL T hcat P hPT α)
    (fun {μ} hμ hb X Y F hF => P.permitted_of_local hD hls0 hμ (hb0.trans hb) X Y F (fun s => by
      obtain ⟨κ, hκ, hκb, rest⟩ := hF s
      exact ⟨κ, hκ, hb0.trans hκb, rest⟩))
  -- the receiving levels
  let R : Set Cardinal.{u} :=
    {μ ∈ {μ ∈ eligibleTail P.eligible b | Ordinal.cof μ.ord = ℵ₀} | ∀ σ < μ, A.upLevel σ < μ}
  have hR : EligibleSubclass T R :=
    ((hP.tail b).countableCofinality).strictlyClosedUnder A.upLevel
  let Ev : RouteScheme.Receiving A := RouteScheme.Receiving.ofLevels A R
    (fun μ hμ => hμ.1.1) hR.2.1 (fun μ hμ => hμ.1.2)
    (fun μ hμ σ hσ => ⟨A.upLevel σ, A.upLevel_mem σ, A.Theta_le_upLevel σ, hμ.2 σ hσ⟩)
  let W : WorkingScheme K (glShape n) := Ev.scheme Tp.template
  have hRP : ∀ {μ : Cardinal.{u}}, μ ∈ R → μ ∈ P.eligible := fun hμ => hμ.1.1.1
  have hR0 : ∀ {μ : Cardinal.{u}}, μ ∈ R → D.lam0 ≤ μ := fun hμ => hb0.trans hμ.1.1.2
  -- chain unions (Lemma 11.5)
  have hunion : HasChainUnions W :=
    { union := fun {μ} hμ index _ _ obj le hle hid hcomp hA => by
        obtain ⟨U, incl, h1, h2, h3, h4⟩ := P.chain_union_arrows_linear hD hls0 hL (hRP hμ)
          (hR0 hμ) index obj le hle hid hcomp hA
        exact ⟨U, incl, h1, h2, h3, fun {ν} hν Z toZ htoZ hc hμν =>
          h4 (hRP hν) Z toZ htoZ hc hμν⟩ }
  have hpres : HasTermPresentations W :=
    Tp.scheme_presentations b hbT hcatP _ _ _ _ Ev
  have hpack : IsWorkingPackage W :=
    ⟨hunion, Ev.scheme_mixedDownward Tp.template, Ev.scheme_saturated Tp.template,
      Ev.scheme_exhaustion Tp.template, hpres⟩
  refine ⟨W, hpack, hR, fun μ hμ => P.nonempty μ (hRP hμ),
    fun μ hμ X => ⟨P.face (hRP hμ) X, P.point (hRP hμ) X,
      ⟨glVertex n, fun v => Equiv.refl _⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact fun μ hμ X => ⟨P.uniform (hRP hμ) X, rfl⟩
  · exact fun μ hμ G PG hG => P.realize μ (hRP hμ) G PG hG
  · intro μ ν hμ hν X Y sf
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f, fun v => ⟨rfl, fun x => rfl⟩⟩
    · rintro ⟨f, hf⟩
      refine (P.permitted_iff X Y sf).mpr ⟨f, fun t => ?_⟩
      ext x
      obtain ⟨h, hx⟩ := hf ⟨t⟩
      exact (hx x).symm
  · intro μ ν hμ hν X Y f
    exact ⟨f.toSystemArrow, fun v => ⟨rfl, fun x => rfl⟩⟩

end
end AEC
