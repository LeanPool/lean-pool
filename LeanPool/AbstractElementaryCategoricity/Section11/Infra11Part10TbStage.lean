/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded
public import LeanPool.AbstractElementaryCategoricity.Section11.GLComplementaryRank
public import LeanPool.AbstractElementaryCategoricity.Section11.GLRichExtension

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-627
- step: the invariant of one stage of the branch construction (definitions only).
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X
  preserves the diagram of f. ... Transport the two witness extensions along this isomorphism to
  form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the
  two specified different values. At limit nodes take unions along the branch. Extend chosen basis
  pieces at every step."
- note: INTERPRETATION (Dec 14): the conclusion of `infra_11_10_tb_build` is per branch `b`, with
  no coherence between branches, so the tree is built one branch at a time. A stage is a node `V`
  on the branch `b` (an extension of `X` with its scheme arrow, pointed geometric arrow and
  agreeing faces), with complementary pieces `extra` over `X` ("Extend chosen basis pieces at every
  step"), the levels `done` already passed, their marked tuples `m` (distinct, in the complementary
  pieces) and, for each passed level `η`, the diagram of its marked tuple with the image of `f`
  equal to that of the witness `b^{b η}` with `f`. `TbWitness` packages the two witness extensions
  `Y0`, `Y1` of the statement as a family indexed by `Bool`. `TbLe` is an arrow between two stages
  of a branch (a permitted scheme arrow and an agreeing pointed geometric arrow over `X`, carrying
  marks and complementary pieces forward). The shared prefixes of the paper's tree are not used.
  Definitions only; no statement is changed.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The two witness extensions of Claim 11.10 (aec.tex 4494 "the two witness extensions"),
indexed by `Bool`: `m c` is a jointly fresh tuple of labels `labs` in `Y c` over `X`. -/
structure TbWitness (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (X : W.Object μ hμ) {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L) where
  /-- The two target scheme objects used for the paired comparison. -/
  Y : Bool → W.Object μ hμ
  /-- The system arrows from the common object to the two targets. -/
  sf : ∀ c, SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ (Y c))
  hf : ∀ c, W.permitted (X := X) (Y := Y c) (sf c)
  /-- The accompanying geometric arrows into the two target systems. -/
  g : ∀ c, GeometricArrow K (Gb.G X) (Gb.G (Y c))
  hp : ∀ c, (g c).IsPointed (Gb.P X) (Gb.P (Y c))
  hface : ∀ c, SchemeFacesAgree (g c) (sf c) (Gb.F X) (Gb.F (Y c))
  /-- The designated vertex points on each side of the comparison. -/
  m : ∀ c i, ((Gb.G (Y c)).vertex (labs i)).carrier
  hfr : ∀ c, JointlyFreshIndexed (g c) labs hlabs (m c)

/-- The diagram of a marked tuple `m` of an extension `sfV : X → V` together with the image of
`f` equals the diagram of the witness `b^c` with `f` (aec.tex 4494 "their diagrams with f
have the two specified different values"). -/
def TbDiag {Gb : GLSchemeBase W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {k : ℕ} {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L}
    (w : TbWitness Gb hμ X labs hlabs) {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (c : Bool) (V : W.Object μ hμ) (sfV : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (m : ∀ i : ULift.{u} (Fin k), ((Gb.G V).vertex (labs i.down)).carrier) : Prop :=
  W.DiagramEq (X := V) (Y := w.Y c)
    (Sum.elim (fun i => (Gb.F V).toOccurrence
      (⟨labs i.down, hlabs i.down, m i⟩ : Coordinate (Gb.G V)))
      (fun j => sfV.mapOcc (f j)))
    (typeJoint (p := asTuple (w.sf c) (w.hf c) (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f)

/-- A stage of the construction along the branch `b : J → Bool` (aec.tex 4494). -/
structure TbStage {Gb : GLSchemeBase W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {k : ℕ} {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L}
    (w : TbWitness Gb hμ X labs hlabs) {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    {J : Type u} (b : J → Bool) where
  /-- The intermediate object of the comparison construction at the current stage. -/
  V : W.Object μ hμ
  /-- The system arrow from the original object into the current stage. -/
  sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V)
  hsf : W.permitted (X := X) (Y := V) sf
  /-- The geometric arrow underlying the current comparison stage. -/
  g : GeometricArrow K (Gb.G X) (Gb.G V)
  hg : g.IsPointed (Gb.P X) (Gb.P V)
  hface : SchemeFacesAgree g sf (Gb.F X) (Gb.F V)
  /-- The extra points reserved at the selected faces of the current stage. -/
  extra : ∀ s, s ∈ L → Set ((Gb.G V).vertex s).carrier
  hextra : IsPieceExtension g extra
  /-- The indices for which designated points have already been chosen. -/
  done : Set J
  /-- The vertexwise assignments currently used for the designated points. -/
  m : ∀ p : J × ULift.{u} (Fin k), ((Gb.G V).vertex (labs p.2.down)).carrier
  hm_extra : ∀ p, p.1 ∈ done → m p ∈ extra (labs p.2.down) (hlabs p.2.down)
  hm_inj : ∀ p q, p.1 ∈ done → q.1 ∈ done →
    (⟨labs p.2.down, m p⟩ : Σ t : Finset (Fin n), ((Gb.G V).vertex t).carrier) =
      ⟨labs q.2.down, m q⟩ → p = q
  hdiag : ∀ η, η ∈ done → ∀ c, b η = c → TbDiag w f c V sf (fun i => m (η, i))

/-- An arrow from the stage `a` to the stage `a'` along the branch, with geometric part `kg`
(aec.tex 4494): a permitted scheme arrow with the same vertex maps, commuting with the arrows
from `X`, carrying the passed levels, their marks and the complementary pieces forward. -/
def TbLe {Gb : GLSchemeBase W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {k : ℕ} {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L}
    {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} (a a' : TbStage w f b)
    (kg : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)) : Prop :=
  ∃ sk : SystemArrow K S (W.asSystem hμ a.V) (W.asSystem hμ a'.V),
    W.permitted (X := a.V) (Y := a'.V) sk ∧ kg.IsPointed (Gb.P a.V) (Gb.P a'.V) ∧
    SchemeFacesAgree kg sk (Gb.F a.V) (Gb.F a'.V) ∧
    (∀ t, (kg.onVertex t).comp (a.g.onVertex t) = a'.g.onVertex t) ∧
    SystemArrow.comp a.sf sk = a'.sf ∧ a.done ⊆ a'.done ∧
    (∀ p, p.1 ∈ a.done → kg.onVertex _ (a.m p) = a'.m p) ∧
    ∀ s (hs : s ∈ L), kg.onVertex s '' a.extra s hs ⊆ a'.extra s hs

end
end AEC
