/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10Rank
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part1Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part4Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part8Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_1_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hν A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e) :
    ∀ j (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier),
      qB.incl.onVertex (qB.val j).1 y ≠ (qB.val j).2 := by
  exact infra_10_1_remaining W hW f hf hνμ p qB e hsingle hp seq hlong hτ hfree
/-- **Lemma 10.1** (Preservation of nonalgebraicity). Let `p` be a nonalgebraic singleton type
over an object `A` of a working scheme. Its free lift over an extension `B` is nonalgebraic. The
same holds for a mixed arrow whenever the input arity and the testing bounds lie below the
smaller level.

**Statement (restated Dec 8, interpretation, NOT a repair of the English proof):** `p` is a
singleton type over `A` (level `ν`) whose realization is not in the image of `A`; `qB` over `B`
(level `μ ≥ ν`; `ν = μ` is the one-level case) is its free lift in the sense of Theorem 6.10
(aec.tex 2710 "At every desired query size whose approximation and testing costs are bounded at
the originating level, it is computed by transporting sufficiently long approximations in A ... in
a mixed-level use the costs must remain below the level of A"): `General.IsTiedFreeMixed`
(queries below `ν`) together with a sufficiently long approximation sequence `seq` for `p` whose
query size admits the one test "equality with c" (3988 "Include equality with c among its
tests"). Conclusion: the realization of `qB` is not in the image of `B`. The former statement used
the untied `IsFreeLift`, which is vacuous (`AEC/Audit/FreeFromVacuous.lean`) and made the lemma
false. -/
theorem lemma_10_1 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hν A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e) :
    ∀ j (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier),
      qB.incl.onVertex (qB.val j).1 y ≠ (qB.val j).2 :=
  infra_10_1_assemble W hW f hf hνμ p qB e hsingle hp seq hlong hτ hfree
theorem infra_10_2_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 ∧ D.LamClosed := by
  exact infra_10_2_remaining K
/-- **Proposition 10.2** (A minimal type). There is a sufficiently closed level `λ₀`, a model
`M₀` of that size, and a nonalgebraic singleton type over `M₀` with exactly one nonalgebraic
extension to any model of size `λ₀`.

**Statement change:** now assumes the paper's standing hypothesis `CategoricalUnbounded K`.
The unconditional form is false (`AEC.Audit.proposition_10_2_unconditional_false`: an AEC
whose models have at most one element). -/
theorem proposition_10_2 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 ∧ D.LamClosed :=
  infra_10_2_assemble K
theorem infra_10_4_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K)
    (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x) :
    ¬ Forces D M incl {y | y ∈ xs} x ↔
      IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  exact infra_10_4_remaining K D hD M incl hM hincl hcard hls0 xs x hI hx
/-- **Lemma 10.4** (The containment test). For a finite independent set `S ⊆ P(M)` and
`x ∈ P(M)`, `S` fails to force `x` if and only if `S ∪ {x}` is independent with `x ∉ S`.

**Statement (restated, honest form, open):** adds the paper's standing hypotheses
(`CategoricalUnbounded K`, `M₀ ≤_K M` with `‖M‖ ≥ λ₀`), the product clauses of Definition 10.3
(`MinimalData.ProductAxioms`), and the missing hypothesis `x ∈ P(M)`. The former statement was
false for the abstract `productCopies` (`AEC.Audit.lemma_10_4_false`, `noPairs`, which violates
`ProductAxioms.step`). `LS(K) ≤ λ₀` (λ₀ is "a sufficiently closed single-model level",
Proposition 10.2; Definition 10.3: "Two sections lie in a third section of size λ₀, by the
Löwenheim–Skolem axiom and coherence") supplies the section holding `S` and `x` together; the
converse uses `ProductAxioms.tower` (Proposition 6.12's construction of `tp(S/M₀) ⊗ p₀`). -/
theorem lemma_10_4 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (D : MinimalData K)
    (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x) :
    ¬ Forces D M incl {y | y ∈ xs} x ↔
      IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} :=
  infra_10_4_assemble K D hD M incl hM hincl hcard hls0 xs x hI hx
theorem infra_10_5_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    -- pregeometry on `P(M)`
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) ∧
    -- (1) finite closure is forcing
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x)) ∧
    -- (2) strong embeddings over `M₀` preserve and reflect finite closure
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    -- (2) relative closedness of `P(A)`
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) ∧
    -- (3) cardinality bounds
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) := by
  exact infra_10_5_remaining K D hD M incl hM hstrong hcard hls0
/-- **Theorem 10.5** (The geometry of the minimal type). On `P(M)`, for every `M₀ ≤_K M` of size
at least `λ₀`, finite independence is the independence relation of a finitary pregeometry whose
closure `cl_M` satisfies: (1) for finite `F ⊆ P(M)`, `cl_M(F)` is the set of points forced by `F`;
(2) strong embeddings over `M₀` preserve and reflect finite closure, and `P(A)` is relatively closed
in `P(M)` for `M₀ ≤ A ≤ M`; (3) `|cl_M(F)| ≤ λ₀` for finite `F` and `|cl_M(F)| ≤ |F| + λ₀` for
infinite `F`.

**Statement (restated, honest form, open):** standing hypotheses and `ProductAxioms` added
(the former statement was false: `AEC.Audit.theorem_10_5_false`); the closure is taken on points
(`pointClosure`); the former finite clause ("some finite `t ∋ x` has `#t ≤ λ₀`") was vacuous and
is replaced by `#cl_M(F) ≤ λ₀`; the pregeometry axioms (monotone, idempotent, exchange) and
clauses (1)–(3) are stated, including clause (2)'s preserve/reflect under strong maps over `M₀`
(`fid_105_clause2`). `LS(K) ≤ λ₀` supplies the sections used for the closure bounds. -/
theorem theorem_10_5 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    -- pregeometry on `P(M)`
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) ∧
    -- (1) finite closure is forcing
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x)) ∧
    -- (2) strong embeddings over `M₀` preserve and reflect finite closure
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    -- (2) relative closedness of `P(A)`
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) ∧
    -- (3) cardinality bounds
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) :=
  infra_10_5_assemble K D hD M incl hM hstrong hcard hls0
theorem infra_10_6_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      -- Convention 5.3 (aec.tex 2130): the sufficiently closed levels contain an eligible subclass
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) ∧
      ∃ C : PointedCopies D W, C.IsPointedScheme ∧
      (∀ (B : PointedModel K D), C.RealizesDiagram B →
        (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
        ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
          (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
          (a2 : N2.carrier),
          K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
          K.Strong g1 → K.Strong g2 →
          D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
          (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
          ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
            (h2 : Language.Embedding K.τ N2.carrier N.carrier),
            K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      -- free-lift clauses for `p^B` (`fid_106_freelift`)
        -- existence of `p^B` over each pointed object
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ),
          ∃ q : TupleOver K oneVertexShape.{u} W hμ B,
            q.ν = μ ∧ Nonempty (q.idx ≃ PUnit.{u + 1}) ∧ q.NonAlg ∧ q.ExtendsP0 D C) ∧
        -- uniqueness of the nonalgebraic extension of `p₀` over the whole base
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
          Nonempty (q₁.idx ≃ PUnit.{u + 1}) → q₁.ν = μ → q₂.ν = μ →
          q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
          SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) ∧
        -- the family lifts freely along pointed arrows, including permitted mixed arrows
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (B : W.Object μ hμ) (B' : W.Object ν hν)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
          (_hf : W.permitted (X := B) (Y := B') f)
          (q : TupleOver K oneVertexShape.{u} W hμ B),
          Nonempty (q.idx ≃ PUnit.{u + 1}) → q.ν = μ → q.NonAlg → q.ExtendsP0 D C →
          ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
            q'.ν = ν ∧ q'.NonAlg ∧ q'.ExtendsP0 D C ∧ General.IsTiedFreeMixed f q q' e ∧
            ∃ (r : TupleOver K oneVertexShape.{u} W hμ B) (er : r.idx ≃ q'.idx),
              TupleOver.SectionRestrictOf f q' r er ∧
                SameGaloisType q r (e.trans er.symm) (Equiv.refl r.idx)) := by
  exact infra_10_6_remaining K D hD hD0
/-- **Proposition 10.6** (Pointed working levels). At all sufficiently closed levels above the
bounds for `|mBar₀| = λ₀`, models with a distinguished strong copy of `M₀` whose enumeration has
diagram `Δ` form a categorical working scheme; `p₀` has a unique nonalgebraic extension `p^B`
over each pointed model at such a level, and that extension is its free lift. The family lifts
freely along pointed arrows, including permitted mixed arrows. Naming further bounded data of a
fixed diagram within the base does not change type computation over the whole base.

**Statement (fixed-diagram form):** a one-vertex working package whose eligible levels
lie above `λ₀`, with objects at every eligible level (no object-free vacuity), every object a
pointed model, and exactly those pointed models whose full enumerations have the fixed stable
diagram (`C.RealizesDiagram`) isomorphic over the copy to objects at eligible levels,
whose sufficiently closed levels contain an eligible subclass in the sense of Convention 5.3
(aec.tex 2130: "a fixed definable unbounded subclass T closed under suprema of strictly
increasing countable sequences"), categorical (any two same-level objects are structurally
isomorphic), and uniqueness of the
nonalgebraic extension of `p₀` over each object (any two realizations outside it amalgamate over
it, identified), a choice of the indicated copies of `M₀` preserved pointwise by arrows
("Arrows preserve the indicated copy pointwise"), and for tuples over pointed objects whose entry
realizes `p₀` over that copy (`fid_106_freelift`): existence and uniqueness of the nonalgebraic
extension `p^B`, and its free lifting along permitted (mixed) arrows. The free-lift clauses were
stated for an unrelated `p₀` and for every nonalgebraic singleton, more than the paper claims.
The former statement was proved degenerately with `WorkingScheme.emptied`. The subsequent
unrestricted representation clause was also too broad: the opaque copy invariant
`MinimalData.Delta` (constructed as `True`) did not encode the English fixed full diagram.
`C.IsPointedScheme` now states the exact fixed-diagram representation equivalence. -/
theorem proposition_10_6 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      -- Convention 5.3 (aec.tex 2130): the sufficiently closed levels contain an eligible subclass
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) ∧
      ∃ C : PointedCopies D W, C.IsPointedScheme ∧
      (∀ (B : PointedModel K D), C.RealizesDiagram B →
        (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
        ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
          (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
          (a2 : N2.carrier),
          K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
          K.Strong g1 → K.Strong g2 →
          D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
          (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
          ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
            (h2 : Language.Embedding K.τ N2.carrier N.carrier),
            K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      -- free-lift clauses for `p^B` (`fid_106_freelift`)
        -- existence of `p^B` over each pointed object
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ),
          ∃ q : TupleOver K oneVertexShape.{u} W hμ B,
            q.ν = μ ∧ Nonempty (q.idx ≃ PUnit.{u + 1}) ∧ q.NonAlg ∧ q.ExtendsP0 D C) ∧
        -- uniqueness of the nonalgebraic extension of `p₀` over the whole base
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
          Nonempty (q₁.idx ≃ PUnit.{u + 1}) → q₁.ν = μ → q₂.ν = μ →
          q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
          SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) ∧
        -- the family lifts freely along pointed arrows, including permitted mixed arrows
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (B : W.Object μ hμ) (B' : W.Object ν hν)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
          (_hf : W.permitted (X := B) (Y := B') f)
          (q : TupleOver K oneVertexShape.{u} W hμ B),
          Nonempty (q.idx ≃ PUnit.{u + 1}) → q.ν = μ → q.NonAlg → q.ExtendsP0 D C →
          ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
            q'.ν = ν ∧ q'.NonAlg ∧ q'.ExtendsP0 D C ∧ General.IsTiedFreeMixed f q q' e ∧
            ∃ (r : TupleOver K oneVertexShape.{u} W hμ B) (er : r.idx ≃ q'.idx),
              TupleOver.SectionRestrictOf f q' r er ∧
                SameGaloisType q r (e.trans er.symm) (Equiv.refl r.idx)) :=
  infra_10_6_assemble K D hD hD0
theorem infra_10_7_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧ (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ C : PointedCopies D W, ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∃ T : Set Cardinal.{u}, StrongTail W.eligible T ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        C.IsLargeObject T lam B → K.Mem B.M → K.Mem N → K.Strong g → Model.card N = Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          ((∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) ↔
            IsProductOverBase D B N g xs) := by
  obtain ⟨W, hW, hlev, hne, hT5, -, -, C, hPS, -⟩ := proposition_10_6 K D hD hD0
  exact ⟨W, hW, hlev, hne, C, infra_10_7_remaining K D hD hD0 hls0 W hW hlev hne C hPS hT5⟩
/-- **Proposition 10.7** (Change of base for the geometry). Let `B` be a pointed model at a
sufficiently closed level much larger than `λ₀`. A finite list of points in an extension of `B`
is independent over the closed set `P(B)` iff its type over `B` is the product of the
corresponding copies of `p^B`.

**Statement (restated, honest form, open):** standing hypotheses and `ProductAxioms` added (the
former abstract form was false: `AEC.Audit.proposition_10_7_false`, `[a, a]`); the former Lean
compared independence over `M₀` inside `B` with `productCopies` over `M₀` (not the English
claim). Now: `xs` lives in a strong extension `g : B → N`; "independent over `P(B)`" means
`F.map g ++ xs` is independent for every finite independent `F ⊆ P(B)`; the product over `B` is
`IsProductOverBase`. `B` is "a pointed model at a sufficiently closed level much larger than λ₀"
(aec.tex 4074): an object of the pointed scheme `W` of Proposition 10.6 at an eligible level
`μ ≥ lam` with `lam > λ₀`, with its indicated copy of `M₀` from `C : PointedCopies D W`
(INTERPRETATION (Dec 8, NOT a repair of the English proof): "a sufficiently closed level much
larger than λ₀" (aec.tex 4074) means Prop 6.15's "closed under the bounds below with that cardinal
included in their fixed input data"; the converse ends "Bounded testing makes their full types
equal" (aec.tex 4090), which needs the level closed under the testing bounds. So B's level lies in
an unbounded class `T ⊆ W.eligible` (`Tail W.eligible T`) of sufficiently closed levels, the
closure tail of `general_tail_closed_under` built from Prop 10.6's eligible subclass (Convention
5.3, aec.tex 2130), `C.IsLargeObject T lam B`; see HOLES-NOTES). The former form took an arbitrary
pointed model of size `≥ lam`,
outside the scheme whose saturation and bounded testing the converse uses.

The extension `N` is at `B`'s level (`Model.card N = Model.card B.M`; INTERPRETATION (Dec 8), not
a repair): the type of the list over `B` is a type of the categorical working scheme of Prop 10.6,
and aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level, unless
a change of level is stated"; 10.7 states no change of level, and its converse ends with bounded
testing at one level (aec.tex 4090, Theorem 4.11(2)); the paper assumes no amalgamation above
closed levels (aec.tex 457). -/
theorem proposition_10_7 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧ (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ C : PointedCopies D W, ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∃ T : Set Cardinal.{u}, StrongTail W.eligible T ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        C.IsLargeObject T lam B → K.Mem B.M → K.Mem N → K.Strong g → Model.card N = Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          ((∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) ↔
            IsProductOverBase D B N g xs) :=
  infra_10_7_assemble K D hD hD0 hls0
theorem infra_10_8_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, ∃ hlam : SD.t β ≤ lam,
      ∃ τ : Cardinal.{u}, aleph0 ≤ τ ∧ τ < D.lam0 ∧ ∃ T : Set Cardinal.{u},
      (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T ∧ (∀ μ ∈ T, lam ≤ μ) ∧
      ∀ (A : PointedModel K D) (A' : Model K.τ)
        (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
        (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M) (_hAT : Model.card A.M ∈ T),
        K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
        ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β),
          τ < #ι ∧
          -- (2) the prescription at `A` is `r = tp(a/A)`
          MajorityPrescribed K D.lam0 τ c gA a ∧
          -- (1) a unique nonalgebraic prescribed type over every matching `B`
          (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
              (hBcard : lam ≤ Model.card B.M) (_hBT : Model.card B.M ∈ T),
              SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
                (Sum.elim c A.copy) (Sum.elim cB B.copy) →
              (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N ∧ Model.card N = Model.card B.M ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧
                MajorityPrescribed K D.lam0 τ cB g b) ∧
              (∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N → MajorityPrescribed K D.lam0 τ cB g b → ∀ x, g x ≠ b) ∧
              ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
                (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
                (b2 : N2.carrier),
                K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M →
                  Model.card N2 = Model.card B.M →
                K.Strong g1 → K.Strong g2 →
                MajorityPrescribed K D.lam0 τ cB g1 b1 → MajorityPrescribed K D.lam0 τ cB g2 b2 →
                ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                  (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                  K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ Model.card N = Model.card B.M ∧
                  h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
          -- (2) restriction along name-preserving arrows
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
            Model.card B.M ∈ T → Model.card B'.M ∈ T →
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
            ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
              MajorityPrescribed K D.lam0 τ cB' g b →
                MajorityPrescribed K D.lam0 τ cB (g.comp h) b) ∧
          -- (2) free lifting: queries matching over the names get the same prescribed answers
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (N N' : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
            (g' : Language.Embedding K.τ B'.M.carrier N'.carrier) (b : N.carrier) (b' : N'.carrier),
            K.Mem B.M → K.Mem B'.M → K.Mem N → K.Mem N' →
            D.lam0 ≤ Model.card B.M → D.lam0 ≤ Model.card B'.M → K.Strong g → K.Strong g' →
            MajorityPrescribed K D.lam0 τ cB g b → MajorityPrescribed K D.lam0 τ cB' g' b' →
            ∀ (γ : Type u), #γ ≤ τ → ∀ (Z : γ → B.M.carrier) (Z' : γ → B'.M.carrier),
              (∀ i, JointAgree (singleModelDataOfCategorical K).D D.lam0
                (fun _ : Fin 1 => cB i) (fun _ : Fin 1 => cB' i) Z Z') →
              JointAgree (singleModelDataOfCategorical K).D D.lam0
                (fun _ : Fin 1 => b) (fun _ : Fin 1 => b') (g ∘ Z) (g' ∘ Z')) ∧
          -- (3) the named diagram recurs at arbitrarily large closed levels
          ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
            (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
            Model.card B.M ∈ T ∧ κ ≤ Model.card B.M ∧
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  exact infra_10_8_remaining K D hD hD0 SD
/-- **Lemma 10.8** (Anchoring a singleton type). There is a fixed cardinal `β` such that for a
sufficiently closed pointed model `A` and a nonalgebraic singleton type `r` over `A`, a list
`c ⊆ A` of length at most `β` can be named so that (1) the stabilized diagram of `c, mBar₀`
together with a prescription defines a unique nonalgebraic singleton type `r^B` over every
sufficiently closed pointed `B` with that named diagram; (2) the prescription at `A` is `r`, and
the family is compatible along name-preserving arrows; (3) the prescription (named diagram)
occurs at arbitrarily large closed levels.

**Statement (restated, proved):** `r` is given by a realization `a` outside `A` in a strong
extension. The names `c` are a Lemma 6.9 approximation list of `r` at `A` of size `τ⁺`, where
`τ = prescriptionArity K` is the uniform testing arity (the singleton comparison size of
Proposition 10.7, below `lam0`). The prescription is the paper's majority rule, made explicit as
`MajorityPrescribed K lam0 τ cB g b`: for every query `Z` of arity at most `τ`, all but at most
`#Z + ℵ₀` names `cB i` have the same joint stabilized diagram with `Z` as `b` has. The named
diagram is equality in a stable diagram `SD` (Proposition 4.2) of `c ⊕ mBar₀`. Clauses: (1) over
every sufficiently closed `B` with that named diagram there is a prescribed realization at `B`'s
level, every prescribed realization is nonalgebraic, and any two prescribed realizations at `B`'s
level are identified by strong maps into a model of that level (uniqueness needs no
nonalgebraicity hypothesis); (2) the prescription at `A` is `r`, it restricts along every
name-preserving arrow, and query-matching over the names gives the same answers (free lifts
restrict to the original); (3) for every `κ` there is a pointed `B` of size `≥ max(κ, lam)`
carrying the same named diagram. The former conclusion used an abstract predicate `R` that
could ignore `c` (`AEC.Audit.lemma_10_8_statement_defect` records the earlier defect).

**Levels (Dec 8, interpretation, NOT a repair of the English proof).** "sufficiently closed" is an
unbounded, countably sup-closed class `T` of levels above `lam` (Convention 5.3's shape); `A`, `B`,
`B'` are
at levels in `T` and the recurrence (3) is at levels in `T`. The type `r^B` is computed at `B`'s
level:
aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level, unless a
change of
level is stated"; 457 no amalgamation hypothesis above closed levels. The old uniqueness clause
amalgamated
realizations in hosts `N1`, `N2` of any size over `B`, which the paper never proves; now
`Model.card N1 = Model.card N2 = Model.card B.M`, and the existence witness is at that level too. -/
theorem lemma_10_8 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, ∃ hlam : SD.t β ≤ lam,
      ∃ τ : Cardinal.{u}, aleph0 ≤ τ ∧ τ < D.lam0 ∧ ∃ T : Set Cardinal.{u},
      (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T ∧ (∀ μ ∈ T, lam ≤ μ) ∧
      ∀ (A : PointedModel K D) (A' : Model K.τ)
        (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
        (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M) (_hAT : Model.card A.M ∈ T),
        K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
        ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β),
          τ < #ι ∧
          -- (2) the prescription at `A` is `r = tp(a/A)`
          MajorityPrescribed K D.lam0 τ c gA a ∧
          -- (1) a unique nonalgebraic prescribed type over every matching `B`
          (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
              (hBcard : lam ≤ Model.card B.M) (_hBT : Model.card B.M ∈ T),
              SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
                (Sum.elim c A.copy) (Sum.elim cB B.copy) →
              (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N ∧ Model.card N = Model.card B.M ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧
                MajorityPrescribed K D.lam0 τ cB g b) ∧
              (∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N → MajorityPrescribed K D.lam0 τ cB g b → ∀ x, g x ≠ b) ∧
              ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
                (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
                (b2 : N2.carrier),
                K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M →
                  Model.card N2 = Model.card B.M →
                K.Strong g1 → K.Strong g2 →
                MajorityPrescribed K D.lam0 τ cB g1 b1 → MajorityPrescribed K D.lam0 τ cB g2 b2 →
                ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                  (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                  K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ Model.card N = Model.card B.M ∧
                  h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
          -- (2) restriction along name-preserving arrows
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
            Model.card B.M ∈ T → Model.card B'.M ∈ T →
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
            ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
              MajorityPrescribed K D.lam0 τ cB' g b →
                MajorityPrescribed K D.lam0 τ cB (g.comp h) b) ∧
          -- (2) free lifting: queries matching over the names get the same prescribed answers
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (N N' : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
            (g' : Language.Embedding K.τ B'.M.carrier N'.carrier) (b : N.carrier) (b' : N'.carrier),
            K.Mem B.M → K.Mem B'.M → K.Mem N → K.Mem N' →
            D.lam0 ≤ Model.card B.M → D.lam0 ≤ Model.card B'.M → K.Strong g → K.Strong g' →
            MajorityPrescribed K D.lam0 τ cB g b → MajorityPrescribed K D.lam0 τ cB' g' b' →
            ∀ (γ : Type u), #γ ≤ τ → ∀ (Z : γ → B.M.carrier) (Z' : γ → B'.M.carrier),
              (∀ i, JointAgree (singleModelDataOfCategorical K).D D.lam0
                (fun _ : Fin 1 => cB i) (fun _ : Fin 1 => cB' i) Z Z') →
              JointAgree (singleModelDataOfCategorical K).D D.lam0
                (fun _ : Fin 1 => b) (fun _ : Fin 1 => b') (g ∘ Z) (g' ∘ Z')) ∧
          -- (3) the named diagram recurs at arbitrarily large closed levels
          ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
            (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
            Model.card B.M ∈ T ∧ κ ≤ Model.card B.M ∧
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) :=
  infra_10_8_assemble K D hD hD0 SD
theorem infra_10_9_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f := by
  exact infra_10_9_remaining K D hD hD0
/-- **Theorem 10.9** (No proper pair with unchanged points at one level). There is a cardinal
`λ > λ₀` at which no proper strong inclusion of pointed models of size `λ` preserves the
point set.

**Statement change:** the point-set hypothesis is now `P(B) = f[P(A)]`
(`∀ y, y ∈ P(B) ↔ ∃ x ∈ P(A), f x = y`). The original `∀ x, x ∈ P(A) ↔ f x ∈ P(B)` does not
say that the points are unchanged and is refuted in the AEC of all sets
(`AEC.Audit.theorem_10_9_original_false`, `AEC.Audit.corollary_10_10_original_false`).
**Standing hypotheses (grokbot_01):** `[CategoricalUnbounded K]` and the product clauses
`D.ProductAxioms` of Definition 10.3 are now explicit, as in the paper's Section 10 setting. -/
theorem theorem_10_9 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f :=
  infra_10_9_assemble K D hD hD0
theorem infra_10_10_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      (∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M) ∧
      -- rank clause: "|P(M)| = rk(P(M)) = ‖M‖" (aec.tex 4146)
      ∀ M : PointedModel K D, K.Mem M.M → lam < Model.card M.M → ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M := by
  obtain ⟨lam, hlam, h1, h2⟩ := infra_10_10_remaining K D hD hD0 hls0 D.diagramRestricts
  exact ⟨lam, hlam, h1, h2, infra_10_10_rank K D hD hls0 hlam h2⟩
/-- **Corollary 10.10** (No-growth and rank on the entire tail). Above a threshold, a strong
inclusion of pointed models with the same point set is an isomorphism, and a pointed model
larger than the threshold has point-set cardinality equal to its own cardinality.

**Statement change:** the point-set hypothesis is now `P(B) = f[P(A)]`
(`∀ y, y ∈ P(B) ↔ ∃ x ∈ P(A), f x = y`). The original `∀ x, x ∈ P(A) ↔ f x ∈ P(B)` does not
say that the points are unchanged and is refuted in the AEC of all sets
(`AEC.Audit.theorem_10_9_original_false`, `AEC.Audit.corollary_10_10_original_false`).
**Standing hypotheses (grokbot_01):** `[CategoricalUnbounded K]` and the product clauses
`D.ProductAxioms` of Definition 10.3 are now explicit, as in the paper's Section 10 setting.
The level `λ₀` is at least `LS(K)`, so a point in the image of a strong map has a section of
size `λ₀` inside the domain. -/
theorem corollary_10_10 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      (∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M) ∧
      -- rank clause: "|P(M)| = rk(P(M)) = ‖M‖" (aec.tex 4146)
      ∀ M : PointedModel K D, K.Mem M.M → lam < Model.card M.M → ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M :=
  infra_10_10_assemble K D hD hD0 hls0

end
end AEC
