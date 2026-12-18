/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.Theorem713
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedListChain

/-!
# General vocabulary for Sections 6.15-7.13 (`fid_67_general_package`, cycle 102)

The Lean statements of Sections 6.15-7.13 use tied-freeness / product / list-chain vocabulary
that is stated only for `SingleModelData` (`P.scheme`, `oneVertexShape`). The paper states these
notions for an arbitrary working scheme. This file is the mechanical port of that vocabulary to
`WorkingScheme K S` (the definition bodies are unchanged; only `P.scheme ↦ W`, `oneVertexShape ↦ S`,
`P.eligible ↦ W.eligible`), plus the level-closure abstraction `LevelClosure W`.
Everything lives in `AEC.General` so that the `SingleModelData` originals keep their names.
-/

@[expose] public section

universe u

open Cardinal FirstOrder

namespace AEC.General

noncomputable section

variable {K : AbstractElementaryClass.{u}}

/-- **The closure tail.** Members of the eligible subclass `T` (Convention 5.3) closed at every
infinite `σ` below them (`infra73TailSet P σ`: profile-recursion closed at `σ` and above `h(σ)`),
and limits of members of `T`: the refined subclass of the second paragraph of Convention 5.3
(abstraction of `infra78ClosedTail P`). -/
def closureTail (P : SingleModelData K) (T : Set Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ ∈ T ∧ (∀ σ, ℵ₀ ≤ σ → σ < μ → μ ∈ infra73TailSet P σ) ∧
    ∀ θ, θ < μ → ∃ ℓ, ℓ ∈ T ∧ θ < ℓ ∧ ℓ < μ}

/-- **Level-closure abstraction.** The paper's "sufficiently closed eligible level" is relative to
  the
stable-diagram function `D` of Proposition 4.2, the placed-testing bound `g` of Proposition 4.8 and
the
order presentation of Theorem 2.6 (properties of `K`; in the single-model package they are the
fields
of `SingleModelData`, used here only through those fields). Given the eligible subclass `T` of
Convention 5.3, a level closure is such data `P` together with the unboundedness of the refined
subclass `closureTail P T` inside `T`. -/
structure LevelClosure {S : SystemShape.{u}} (W : WorkingScheme K S) (T : Set Cardinal.{u}) where
  /-- The single-model data that supply bounds and chart choices for the scheme. -/
  P : SingleModelData K
  tail_unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ closureTail P T

/-- The closure tail of a level closure. -/
def LevelClosure.tail {S : SystemShape.{u}} {W : WorkingScheme K S} {T : Set Cardinal.{u}}
    (C : LevelClosure W T) : Set Cardinal.{u} :=
  closureTail C.P T

/-- The joint of a free lift with a query from its base, read on the source index of `q`. -/
def infra612Anchored {qIdx yIdx ι : Type u} {XB XY : SystemObject K S}
    (e : qIdx ≃ yIdx) (incl : SystemArrow K S XB XY)
    (val : yIdx → Occurrence K S XY)
    (Z : ι → Occurrence K S XB) : qIdx ⊕ ι → Occurrence K S XY
  | Sum.inl i => val (e i)
  | Sum.inr j => ⟨(Z j).1, incl.onVertex (Z j).1 (Z j).2⟩

/-- A parameter list `Z` in `B` is a sequence-move of `Z₀` in `A` when every copy of the
approximation family keeps its diagram. -/
def infra73IsMove
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    {q : TupleOver K S W hμ A}
    (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hμ A)) : Prop :=
  ∀ i : seq.κIndex,
    W.DiagramEq (X := A) (Y := B)
      (seqJoint (seq.family i) Z0)
      (seqJoint
        (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩)
        Z)

/-- English free evaluation: on a long approximation sequence, every small sequence-move
`Z` of `Z₀` is answered by `q` on `Z₀`. The moved list `pushParams f Z₀` is what an
extension automatically matches; the clause here is the original query `Z`.

`SameDiagramAt` does not concatenate. A `DiagramEq` is one strong map of the hulls
matching that list (`SameStrongClass`), and `preserves_atomic` sees equalities only
inside the list. Separate equalities of a head and a tail therefore do not yield the
joint, so `DiagramEq (Sum.elim xs xs') (Sum.elim ys ys')` is not available from
`DiagramEq xs ys` and `DiagramEq xs' ys'`. The gap in `IsTiedFree` is exactly that
joint: `hExt` matches `typeJoint q Z₀` with `anchored (pushParams f Z₀)`, while a
sequence-move only identifies the parameter lists `Z₀` and `Z`. -/
def IsTiedFree
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (q : TupleOver K S W hμ A)
    (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) : Prop :=
  ∀ (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hμ A)),
    seq.τ + ℵ₀ < #(seq.κIndex) →
    #ι ≤ seq.τ → #ι < μ →
    infra73IsMove f seq Z Z0 →
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra612Anchored eB qB.incl qB.val Z)

/-- A **mixed-level sequence-move**: `Z` (in `B`, level `μ`) and `Z0` (in `A`, level `ν`) are
answered alike by every member of the approximation sequence, pushed along `f : A → B`. -/
def infra78IsMoveMixed
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible}
      {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q : TupleOver K S W hν A}
    (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hν A)) : Prop :=
  ∀ i : seq.κIndex,
    W.DiagramEq (X := A) (Y := B)
      (seqJoint (seq.family i) Z0)
      (seqJoint
        (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩)
        Z)

/-- **Mixed-level tied freeness**: `IsTiedFree` with the base `A` at level `ν` and `B` at level
`μ` (queries bounded below the smaller level `ν`). For `ν = μ` it has the same shape as
`IsTiedFree`. -/
def IsTiedFreeMixed
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible}
      {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (q : TupleOver K S W hν A)
    (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) : Prop :=
  ∀ (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hν A)),
    seq.τ + ℵ₀ < #(seq.κIndex) →
    #ι ≤ seq.τ → #ι < ν →
    infra78IsMoveMixed f seq Z Z0 →
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra612Anchored eB qB.incl qB.val Z)

/-- Transport a parameter tuple along a system arrow to the enlarged base. -/
def pushParams {S : SystemShape.{u}} {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {H : W.Object ν hν}
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν H))
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ A)) :
    ι → Occurrence K S (W.asSystem hν H)
  | j => ⟨(Z j).1, incl.onVertex (Z j).1 (Z j).2⟩

/-- Competitors over `B` that match the pushed fragment have the same restriction Galois
type as the free lift (English uniqueness through restrictions). -/
def IsRestrictIsolatingFragment
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (qB : TupleOver K S W hμ B) {uIdx cIdx ι : Type u}
    (e : qB.idx ≃ uIdx ⊕ cIdx)
    (Z : ι → Occurrence K S (W.asSystem hμ B)) : Prop :=
  #ι < μ ∧
    ∀ (qB' : TupleOver K S W hμ B) (e' : qB'.idx ≃ uIdx ⊕ cIdx),
      qB'.ν = μ →
      SameGaloisType (qB.marginal e) (qB'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
      W.DiagramEq (X := qB.host) (Y := qB'.host)
        (alignJoint e (typeJoint (p := qB) Z)) (alignJoint e' (typeJoint (p := qB') Z)) →
      SameGaloisType (qB.restrict f hf) (qB'.restrict f hf) e e'

/-- **Product of types (tied).** `joint` is `p ⊗ q`: the type over `A` of a realization `x`
of `p` followed by a tied free lift `y` of `q` to the host of `x`. -/
def IsProductTied {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}
    (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx) :
    Prop :=
  ∃ (x : TupleOver K S W hμ A) (ex : p.idx ≃ x.idx),
    SameGaloisType p x ex (Equiv.refl x.idx) ∧
    ∃ (y : TupleOver K S W x.hν x.host) (ey : q.idx ≃ y.idx),
      IsTiedFreeMixed x.incl q y ey ∧
      SameGaloisType joint (x.join y)
        (e.symm.trans (Equiv.sumCongr ex ey)) (Equiv.refl (x.idx ⊕ y.idx))

/-- **Finite products (tied).** `joint` is `b 0 ⊗ ⋯ ⊗ b (n-1)` (left-bracketed), with `E`
identifying the coordinates `Σ i, (b i).idx` with those of `joint`. -/
def IsFiniteProductTied {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} :
    (n : ℕ) → (b : Fin n → TupleOver K S W hμ A) →
    (joint : TupleOver K S W hμ A) →
    ((Σ i, (b i).idx) ≃ joint.idx) → Prop
  | 0, _, joint, _ => IsEmpty joint.idx
  | n + 1, b, joint, E =>
      ∃ (left : TupleOver K S W hμ A)
        (El : (Σ i : Fin n, (b i.castSucc).idx) ≃ left.idx),
        IsFiniteProductTied n (fun i => b i.castSucc) left El ∧
        ∃ e : left.idx ⊕ (b (Fin.last n)).idx ≃ joint.idx,
          IsProductTied left (b (Fin.last n)) joint e ∧
          (∀ (i : Fin n) (k : (b i.castSucc).idx), E ⟨i.castSucc, k⟩ = e (Sum.inl (El ⟨i, k⟩))) ∧
          (∀ k : (b (Fin.last n)).idx, E ⟨Fin.last n, k⟩ = e (Sum.inr k))

/-- The marks `b ⊆ Y`, read as a tuple over `X` hosted with `x`. -/
def infra75MarkOver {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hf : W.permitted (X := X) (Y := Y) f)
    (x : TupleOver K S W hμ Y) {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) :
    TupleOver K S W hμ X where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp f x.incl
  incl_arrow := W.comp f x.incl hf x.incl_arrow
  idx := bIdx
  val := fun k => x.incl.mapOcc (b k)

/-- The joint `(x, b)` over `X`. -/
def infra75JointOver {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hf : W.permitted (X := X) (Y := Y) f)
    (x : TupleOver K S W hμ Y) {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) :
    TupleOver K S W hμ X where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp f x.incl
  incl_arrow := W.comp f x.incl hf x.incl_arrow
  idx := x.idx ⊕ bIdx
  val := fun
    | Sum.inl k => x.val k
    | Sum.inr k => x.incl.mapOcc (b k)

/-- An increasing chain of objects at one eligible level, indexed by a nonzero limit
ordinal, together with a cocone whose legs jointly cover the union. -/
structure SameLevelChain {S : SystemShape.{u}} (W : WorkingScheme K S) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) where
  /-- The ordinal length of the chain, whose objects all lie at one eligible level. -/
  δ : Ordinal.{u}
  hlim : (0 : Ordinal.{u}) < δ ∧ Order.IsSuccLimit δ
  /-- The scheme object at a stage strictly below the length. -/
  obj : (i : Ordinal.{u}) → i < δ → W.Object μ hμ
  /-- The transition arrow from an earlier stage to a later one. -/
  le : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ), i ≤ j →
    SystemArrow K S
      (W.asSystem hμ (obj i hi)) (W.asSystem hμ (obj j hj))
  le_arrow : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    W.permitted (X := obj i hi) (Y := obj j hj) (le hi hj hij)
  le_comp : ∀ {i j k : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hk : k < δ)
    (hij : i ≤ j) (hjk : j ≤ k),
    SystemArrow.comp (le hi hj hij) (le hj hk hjk) = le hi hk (hij.trans hjk)
  /-- The object obtained by taking the union of the same-level chain. -/
  unionObj : W.Object μ hμ
  /-- The canonical arrow from a stage into the union object. -/
  toUnion : ∀ (i : Ordinal.{u}) (hi : i < δ),
    SystemArrow K S
      (W.asSystem hμ (obj i hi)) (W.asSystem hμ unionObj)
  toUnion_arrow : ∀ i (hi : i < δ),
    W.permitted (X := obj i hi) (Y := unionObj) (toUnion i hi)
  toUnion_comp : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    SystemArrow.comp (le hi hj hij) (toUnion j hj) = toUnion i hi
  joint : ∀ x : Occurrence K S (W.asSystem hμ unionObj),
    ∃ i : Ordinal.{u}, ∃ hi : i < δ,
      ∃ y : Occurrence K S (W.asSystem hμ (obj i hi)),
        (toUnion i hi).mapOcc y = x

/-- **Definition 7.7 at one level.** The continuity clause of Definition 7.7 at the eligible
level `μ'` (aec.tex 2928): along a same-level chain at `μ'` starting over `A`, stage-wise tied
freeness of a lift `b` of `p` gives tied freeness of `b` over the union. -/
@[reducible] def ContinuityTiedAt {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p : TupleOver K S W hμ A) {μ' : Cardinal.{u}} (hμ' : μ' ∈ W.eligible) : Prop :=
  ∀ (C' : SameLevelChain W hμ')
    (g : SystemArrow K S (W.asSystem hμ A)
      (W.asSystem hμ' (C'.obj 0 C'.hlim.1)))
    (_hg : W.permitted (X := A) (Y := C'.obj 0 C'.hlim.1) g)
    (b : TupleOver K S W hμ' C'.unionObj) (e : p.idx ≃ b.idx),
    b.ν = μ' →
    IsTiedFreeMixed g p (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
    (∀ (i : Ordinal.{u}) (hi : i < C'.δ),
      IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
        (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _)) →
    IsTiedFree (C'.toUnion 0 C'.hlim.1)
      (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) b (Equiv.refl _)

/-- **Definition 7.7 (continuity, tied), general scheme.** The clause `ContinuityTiedAt` holds
"at every sufficiently closed eligible level" (aec.tex 2928): on a refined eligible subclass `T`
of `T5` (Convention 5.3, 2130), inside the closure tail of `C`. -/
def SatisfiesContinuityTied {S : SystemShape.{u}} {W : WorkingScheme K S} {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p : TupleOver K S W hμ A) : Prop :=
  ∃ T, ∃ hT : Tail W.eligible T, EligibleSubclass T5 T ∧ T ⊆ C.tail ∧
    ∀ μ' (hμ' : μ' ∈ T), μ ≤ μ' → ContinuityTiedAt p (Tail.mem hT hμ')

section chain

variable {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}

/-- **Definition 7.10 (list-linked, tied).** A witnessing chain for the list `L = (bᵢ)_{i<δ}`
over `A`: stages `M_j` (`j ≤ δ`) with `M_0 = A`, continuous at limits, `bᵢ ∈ M_j` for every
`j > i`, `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}` (tied), and the configuration coupled with `L` in one
ambient `top`. -/
structure TiedListWitnessingChain (L : TupleList W hμ A) [LinearOrder L.δ] where
  /-- The object at each index of the tuple list, including the added top index. -/
  stage : WithTop L.δ → W.Object μ hμ
  /-- The compatible map from the base object to a witnessing stage. -/
  into : ∀ j, SystemArrow K S (W.asSystem hμ A)
    (W.asSystem hμ (stage j))
  into_arrow : ∀ j, W.permitted (X := A) (Y := stage j) (into j)
  /-- The arrow advancing a witnessing stage along the list. -/
  step : ∀ {i j : WithTop L.δ}, i ≤ j →
    SystemArrow K S (W.asSystem hμ (stage i)) (W.asSystem hμ (stage j))
  step_arrow : ∀ {i j : WithTop L.δ} (h : i ≤ j),
    W.permitted (X := stage i) (Y := stage j) (step h)
  step_comp : ∀ {i j k : WithTop L.δ} (hij : i ≤ j) (hjk : j ≤ k) (v : S.Vertex),
    ((step hjk).onVertex v).comp ((step hij).onVertex v) = (step (hij.trans hjk)).onVertex v
  into_step : ∀ {i j : WithTop L.δ} (h : i ≤ j) (v : S.Vertex),
    ((step h).onVertex v).comp ((into i).onVertex v) = (into j).onVertex v
  /-- `M_0 = A`: the first stage is `A` itself. -/
  first : ∀ i, (∀ k, i ≤ k) → ∀ v, Function.Bijective ((into i).onVertex v)
  /-- Continuity: at a stage that is neither first nor a successor, `M_j = ⋃_{i<j} M_i`. -/
  continuous : ∀ j, (∀ i, ¬ i ⋖ j) → (∃ i, i < j) →
    ∀ v (x : ((W.asSystem hμ (stage j)).obj v).carrier),
      ∃ i, ∃ h : i < j, ∃ y, (step h.le).onVertex v y = x
  /-- The ambient coupling the whole chain with the list. -/
  top : W.Object μ hμ
  /-- The arrow from the terminal stage to the common object witnessing tie conditions. -/
  toTop : SystemArrow K S (W.asSystem hμ (stage ⊤)) (W.asSystem hμ top)
  toTop_arrow : W.permitted (X := stage ⊤) (Y := top) toTop
  /-- Compare the list's original host with the common witnessing object. -/
  listToTop : SystemArrow K S (W.asSystem hμ L.host) (W.asSystem hμ top)
  listToTop_arrow : W.permitted (X := L.host) (Y := top) listToTop
  comm_A : ∀ v, (toTop.onVertex v).comp ((into ⊤).onVertex v) =
    (listToTop.onVertex v).comp (L.incl.onVertex v)
  /-- `bᵢ` lies in every stage `M_j`, `j > i`. -/
  mark : ∀ (i : L.δ) (j : WithTop L.δ), (i : WithTop L.δ) < j →
    L.indexAt i → Occurrence K S (W.asSystem hμ (stage j))
  mark_step : ∀ (i : L.δ) {j k : WithTop L.δ} (hj : (i : WithTop L.δ) < j) (hjk : j ≤ k)
    (a : L.indexAt i), (step hjk).mapOcc (mark i j hj a) = mark i k (lt_of_lt_of_le hj hjk) a
  /-- The mark is the list entry, in the common ambient. -/
  mark_spec : ∀ (i : L.δ) (a : L.indexAt i),
    toTop.mapOcc (mark i ⊤ (WithTop.coe_lt_top i) a) = listToTop.mapOcc (L.val i a)
  /-- `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}`, tied (Theorem 6.10's free lift). -/
  free : ∀ i : L.δ,
    IsTiedFree (into (i : WithTop L.δ))
      ((asTuple (step (le_top : (i : WithTop L.δ) ≤ ⊤)) (step_arrow _)
          (mark i ⊤ (WithTop.coe_lt_top i))).restrict (into (i : WithTop L.δ)) (into_arrow _))
      (asTuple (step (le_top : (i : WithTop L.δ) ≤ ⊤)) (step_arrow _)
        (mark i ⊤ (WithTop.coe_lt_top i)))
      (Equiv.refl _)

/-- **Definition 7.10 (tied).** The list is product-independent over `A` when each finite
sublist (injective selection) has the tied product (`IsFiniteProductTied`, Proposition 6.12) of
its marginal types over `A`. -/
def ProductIndependentTied (L : TupleList W hμ A) : Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    ∃ (joint : TupleOver K S W hμ A)
      (E : (Σ i, (L.one (ix i)).idx) ≃ joint.idx),
      IsFiniteProductTied n (fun i => L.one (ix i)) joint E ∧
      SameGaloisType (L.subConcat n ix) joint E (Equiv.refl joint.idx)

namespace TiedListWitnessingChain

variable {L : TupleList W hμ A} [LinearOrder L.δ]

/-- **Definition 7.10.** All-dominated increments: `M_{i+1}` is all-dominated over `Mᵢ + bᵢ`. -/
def AllDominatedIncrement (C : TiedListWitnessingChain L) : Prop :=
  ∀ (i : L.δ) (j : WithTop L.δ) (h : (i : WithTop L.δ) ⋖ j),
    AllDominated (C.step h.le) (C.step_arrow h.le) (L.indexAt i) (C.mark i j h.lt)

/-- The finite selection `(b_{ix s})_s` of marks, as a tuple over `A` hosted with a coupled
tuple `x` over `M_δ`. -/
def selectionOver (C : TiedListWitnessingChain L)
    (x : TupleOver K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : TupleOver K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := Σ s : Fin n, L.indexAt (ix s)
  val := fun p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

/-- Joint of a coupled tuple `x` with a finite selection of marks, over `A`. -/
def jointWith (C : TiedListWitnessingChain L)
    (x : TupleOver K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : TupleOver K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := x.idx ⊕ (Σ s : Fin n, L.indexAt (ix s))
  val := fun
    | Sum.inl k => x.val k
    | Sum.inr p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

end TiedListWitnessingChain

end chain

end

end AEC.General
