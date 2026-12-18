/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111

/-!
# Claim 11.12 — bounded rank cost, in the scheme `G_L`

aec.tex 4524: "Claim 11.12 (Bounded rank cost and chosen coordinates). Let X → Y be an arrow. A
finite tuple d of Y is contained in a subextension X → U → Y whose complementary pieces have finite
sizes. For an arbitrary bounded tuple d, their sizes can be bounded by max(|d|, ℵ₀). If specified
pieces of Y extend those of X, the subextension containing a bounded d can be chosen with all its
complementary pieces subsets of the specified complementary pieces of Y, still of bounded total
size."

The claim sits in Theorem 11.9's proof after "Refine the levels using Proposition 11.7" (4482) and
is stated, as Claims 11.11 and 11.13 are, for the scheme `G_L` (`GLSchemeData`): objects at a
refined level, scheme arrows, and their faces as pointed geometric systems with chosen pieces
(the pieces "once chosen", Theorem 11.9(2)). Interpretation, not a repair of the English proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The scheme occurrence of an element of a vertex of the face (any vertex, active or not). -/
def SchemeFace.occOf {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L}
    (F : SchemeFace W hμ X G) (t : Finset (Fin n)) (x : (G.vertex t).carrier) :
    Occurrence K S (W.asSystem hμ X) :=
  ⟨F.vertex.symm t,
    (F.carrier (F.vertex.symm t)).symm (castCarrier (F.vertex.apply_symm_apply t).symm x)⟩

/-- A one-point tuple over `X`, realized in `U` along `sg`. -/
abbrev singleOver {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X U : W.Object μ hμ}
    (sg : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U))
    (hsg : W.permitted (X := X) (Y := U) sg) (o : Occurrence K S (W.asSystem hμ U)) :
    TupleOver K S W hμ X :=
  asTuple sg hsg (fun _ : PUnit.{u + 1} => o)

/-- The same point as a (realized) one-point tuple over `U` itself: `tp(o/U)`. -/
abbrev selfTuple {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (U : W.Object μ hμ)
    (o : Occurrence K S (W.asSystem hμ U)) : TupleOver K S W hμ U :=
  asTuple (SystemArrow.refl _) (W.structural_iso U U _ (W.isStructIso_refl U))
    (fun _ : PUnit.{u + 1} => o)

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- `X → U → Y` is a subextension of `sf`/`f` in `G_L`: scheme arrows composing to `sf`, faces
agreeing with the geometric arrows, both pointed, and `extra` is a complementary partition of `X →
U`.
Interpretation (aec.tex 4524 "Let X → Y be an arrow"): `X → Y` and `U → Y` are arrows of `G_L`
(`PointedSystemMap`, Definition 11.1, aec.tex 4338), so `U` carries its own chosen pieces; only
`X → U` is required to extend pieces (its complementary pieces are those of the claim). -/
abbrev GLSubextension {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X U Y : W.Object μ hμ}
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (sg : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U))
    (sh : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : PointedSystemMap (Gd.P U) (Gd.P Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier) : Prop :=
  SystemArrow.comp sg sh = sf ∧ SchemeFacesAgree g sg (Gd.F X) (Gd.F U) ∧
    SchemeFacesAgreeP h sh (Gd.F U) (Gd.F Y) ∧ g.IsPointed (Gd.P X) (Gd.P U) ∧
    (∀ t, (h.onVertex t).comp (g.onVertex t) = f.onVertex t) ∧ IsPieceExtension g extra

/-- First assertion: a finite tuple `d` of `Y` lies in a subextension with finite complementary
pieces (aec.tex 4524). -/
abbrev FiniteRankCost (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y)),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) →
    ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      #ι < ℵ₀ →
      ∃ (U : W.Object μ (Tail.mem hT hμ))
        (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (_hsg : W.permitted (X := X) (Y := U) sg)
        (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
        (_hsh : W.permitted (X := U) (Y := Y) sh)
        (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
        (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
        GLSubextension K S W Gd sf sg sh f g h extra ∧ (∀ i, ∃ x, h.onVertex (d i).1 x = (d i).2) ∧
          ∀ s hs, #(↥(extra s hs)) < ℵ₀

/-- The hull step of the first assertion: an all-dominated object over `X + d`, embedded into `Y`
(aec.tex 4528 "For finite d, take an all-dominated object over X + d and embed it into Y by
Proposition 7.5. Call its image U"). -/
abbrev FiniteHullEmbeds (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y)),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) →
    ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      #ι < ℵ₀ →
      ∃ (U : W.Object μ (Tail.mem hT hμ))
        (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (hsg : W.permitted (X := X) (Y := U) sg)
        (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
        (_hsh : W.permitted (X := U) (Y := Y) sh)
        (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
        (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
        GLSubextension K S W Gd sf sg sh f g h extra ∧
        ∃ dU : ∀ i, ((Gd.G U).vertex (d i).1).carrier,
          (∀ i, h.onVertex (d i).1 (dU i) = (d i).2) ∧
          AllDominated sg hsg ι (fun i => (Gd.F U).occOf (d i).1 (dU i))

/-- Scheme half of the hull step: an all-dominated object `Z` over `X + d` (Theorem 7.9 for `G_L`)
embedded into `Y` over `X` sending its copy of `d` to `d` (Proposition 7.5) (aec.tex 4528 "take an
all-dominated object over X + d and embed it into Y by Proposition 7.5"). -/
abbrev FiniteHullScheme (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf)
    {ι : Type u} (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      #ι < ℵ₀ →
      ∃ (Z : W.Object μ (Tail.mem hT hμ))
        (sz : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
        (hsz : W.permitted (X := X) (Y := Z) sz)
        (sk : SystemArrow K S (W.asSystem _ Z) (W.asSystem _ Y))
        (_ : W.permitted (X := Z) (Y := Y) sk)
        (b : ι → Occurrence K S (W.asSystem _ Z)),
        SystemArrow.comp sz sk = sf ∧ AllDominated sz hsz ι b ∧
          ∀ i, sk.mapOcc (b i) = (Gd.F Y).occOf (d i).1 (d i).2

/-- Geometric half of the hull step: "Call its image U" (aec.tex 4528). The embedded hull, with a
chosen partition extending the pieces of `X`, is a subextension `X → U → Y` of `G_L` containing `d`
and all-dominated over `X + d`. Interpretation: `U` is the object of `G_L` (aec.tex 4332, every
pointed uniform system is an object) on the system of `Z` with pieces extending those of `X`.

**INTERPRETATION (Dec 15).** The tuple is finite (`#ι < ℵ₀`), as in the first assertion of Claim
11.12, aec.tex 4524: "A finite tuple d of Y is contained in a subextension X → U → Y whose
complementary pieces have finite sizes." The only caller (`infra_11_12_finite_hull`) has it; it
bounds the lists whose diagrams the isomorphism Z ≅ U must preserve (`diagram_preserved` is
stated for bounded lists). -/
abbrev FiniteHullImage (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Z Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf)
    (sz : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
    (hsz : W.permitted (X := X) (Y := Z) sz)
    (sk : SystemArrow K S (W.asSystem _ Z) (W.asSystem _ Y))
    (_hsk : W.permitted (X := Z) (Y := Y) sk) (f : PointedSystemMap (Gd.P X) (Gd.P Y)),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) → SystemArrow.comp sz sk = sf →
    ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier)
      (b : ι → Occurrence K S (W.asSystem _ Z)),
      #ι < ℵ₀ → AllDominated sz hsz ι b →
      (∀ i, sk.mapOcc (b i) = (Gd.F Y).occOf (d i).1 (d i).2) →
      ∃ (U : W.Object μ (Tail.mem hT hμ))
        (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (hsg : W.permitted (X := X) (Y := U) sg)
        (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
        (_hsh : W.permitted (X := U) (Y := Y) sh)
        (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
        (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
        GLSubextension K S W Gd sf sg sh f g h extra ∧
        ∃ dU : ∀ i, ((Gd.G U).vertex (d i).1).carrier,
          (∀ i, h.onVertex (d i).1 (dU i) = (d i).2) ∧
          AllDominated sg hsg ι (fun i => (Gd.F U).occOf (d i).1 (dU i))

/-- The bound step of the first assertion: if `U` is all-dominated over `X + d` for a finite `d`
in `U`, every complementary piece of `U` is finite (aec.tex 4528–4534, "Therefore every
complementary piece of U is finite"). -/
abbrev FiniteComplementBound (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X U Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf)
    (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsg : W.permitted (X := X) (Y := U) sg)
    (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
    (_hsh : W.permitted (X := U) (Y := Y) sh)
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : PointedSystemMap (Gd.P U) (Gd.P Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) →
    GLSubextension K S W Gd sf sg sh f g h extra →
    ∀ {ι : Type u} [Finite ι] (dU : ι → Occurrence K S (W.asSystem _ U)),
      AllDominated sg hsg ι dU →
      ∀ s hs, #(↥(extra s hs)) < ℵ₀

/-- The hypotheses of the bound step together with an `ω`-sequence from one complementary piece,
jointly fresh over `X` (aec.tex 4528 "Choose a sequence (a_i : i < ω) from that piece. It is
jointly fresh"). -/
abbrev FreshSequenceSetting {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X U Y : W.Object μ hμ}
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsg : W.permitted (X := X) (Y := U) sg)
    (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : PointedSystemMap (Gd.P U) (Gd.P Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier)
    {ι : Type u} (dU : ι → Occurrence K S (W.asSystem _ U))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ℕ → ((Gd.G U).vertex s).carrier) : Prop :=
  SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) ∧
    GLSubextension K S W Gd sf sg sh f g h extra ∧ Finite ι ∧
    AllDominated sg hsg ι dU ∧ (∀ i, a i ∈ extra s hs) ∧
    JointlyFreshIndexed g (fun _ : ℕ => s) (fun _ => hs) a

/-- The coordinate `a_k` as a scheme occurrence of `U`. -/
abbrev seqOcc {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {s : Finset (Fin n)} (hs : s ∈ L) (a : ℕ → ((Gd.G U).vertex s).carrier) (k : ℕ) :
    Occurrence K S (W.asSystem hμ U) :=
  (Gd.F U).toOccurrence (⟨s, hs, a k⟩ : Coordinate (Gd.G U))

/-- Some `a_n` and `d` have product over `X` (aec.tex 4530–4534: the witnessing chain of Theorem
7.13 inside `U`, Proposition 6.13 at the limit of cofinality ω, and "The base-change rule of
Proposition 6.12, together with the freeness of a_n over V_n from X, gives that a_n and d have
product over X"). -/
abbrev FreshSequenceProduct (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X U Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsg : W.permitted (X := X) (Y := U) sg)
    (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : PointedSystemMap (Gd.P U) (Gd.P Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier)
    {ι : Type u} (dU : ι → Occurrence K S (W.asSystem _ U))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ℕ → ((Gd.G U).vertex s).carrier),
    FreshSequenceSetting K S W Gd sf sg hsg sh f g h extra dU s hs a →
    ∃ k, General.IsProductTied (singleOver sg hsg (seqOcc K S W Gd hs a k)) (asTuple sg hsg dU)
      (asTuple sg hsg (Sum.elim (fun _ : PUnit.{u + 1} => seqOcc K S W Gd hs a k) dU))
      (Equiv.refl _)

/-- "Domination of U over X + d now makes tp(a_n/U) free from X" (aec.tex 4534): the realized
type of `a_k` over `U` is the tied free lift of its type over `X`. -/
abbrev FreshSequenceFree (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X U Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsg : W.permitted (X := X) (Y := U) sg)
    (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : PointedSystemMap (Gd.P U) (Gd.P Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier)
    {ι : Type u} (dU : ι → Occurrence K S (W.asSystem _ U))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ℕ → ((Gd.G U).vertex s).carrier),
    FreshSequenceSetting K S W Gd sf sg hsg sh f g h extra dU s hs a →
    ∃ k, General.IsTiedFree sg (singleOver sg hsg (seqOcc K S W Gd hs a k))
      (selfTuple W U (seqOcc K S W Gd hs a k)) (Equiv.refl _)

/-- Second assertion: a bounded tuple lies in a subextension of total complementary size at most
`max(|d|, ℵ₀)` (aec.tex 4524, 4536). -/
abbrev BoundedRankCost (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y)),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) →
    ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      #ι < μ →
      ∃ (U : W.Object μ (Tail.mem hT hμ))
        (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (_hsg : W.permitted (X := X) (Y := U) sg)
        (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
        (_hsh : W.permitted (X := U) (Y := Y) sh)
        (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
        (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
        GLSubextension K S W Gd sf sg sh f g h extra ∧ (∀ i, ∃ x, h.onVertex (d i).1 x = (d i).2) ∧
          complementTotal extra ≤ max (#ι) ℵ₀

/-- Third assertion: with specified complementary pieces `C` of `Y` over `X`, the subextension can
be taken with its pieces inside `C` (aec.tex 4526, 4538–4542). Interpretation: the specified pieces
are a witnessing partition `Q` of `Y` into which `X → Y` maps the pieces of `X` ("specified pieces
of
Y extend those of X"); the specified complementary pieces are `Q \ f '' (pieces of X)`. -/
abbrev ChosenRankCost (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y)),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) →
    ∀ (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier), (Gd.G Y).IsWitnessingPartition Q →
    (∀ s hs, f.onVertex s '' (Gd.G X).piece s hs ⊆ Q s hs) →
    ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      #ι < μ →
      ∃ (U : W.Object μ (Tail.mem hT hμ))
        (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (_hsg : W.permitted (X := X) (Y := U) sg)
        (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
        (_hsh : W.permitted (X := U) (Y := Y) sh)
        (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
        (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
        GLSubextension K S W Gd sf sg sh f g h extra ∧ (∀ i, ∃ x, h.onVertex (d i).1 x = (d i).2) ∧
          complementTotal extra ≤ max (#ι) ℵ₀ ∧ ∀ s hs,
            h.onVertex s '' extra s hs ⊆ Q s hs \ f.onVertex s '' (Gd.G X).piece s hs

variable {K S W Gd}

theorem FiniteRankCost.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FiniteRankCost K S W Gd T hT) : FiniteRankCost K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem BoundedRankCost.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : BoundedRankCost K S W Gd T hT) : BoundedRankCost K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem FiniteHullScheme.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FiniteHullScheme K S W Gd T hT) : FiniteHullScheme K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem FiniteHullImage.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FiniteHullImage K S W Gd T hT) : FiniteHullImage K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem FiniteHullEmbeds.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FiniteHullEmbeds K S W Gd T hT) : FiniteHullEmbeds K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem FreshSequenceProduct.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FreshSequenceProduct K S W Gd T hT) : FreshSequenceProduct K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

end
end AEC
