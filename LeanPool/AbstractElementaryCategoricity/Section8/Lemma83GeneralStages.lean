/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralBundle
public import LeanPool.AbstractElementaryCategoricity.Section8.HullTypes83
public import LeanPool.AbstractElementaryCategoricity.Section5.PaddedOrder
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section8.OrderSat83
public import LeanPool.AbstractElementaryCategoricity.Section8.LSSystem83
public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximateRetraction
public import LeanPool.AbstractElementaryCategoricity.Section8.LSExpansion83
public import LeanPool.AbstractElementaryCategoricity.Section8.DDFixed

/-!
# Lemma 8.3, any scheme: the stage data (general `Template83Data`)

The English proof of Lemma 8.3 (aec.tex 3341-3393) has the headings "The samples and their
language", "Homogeneous finite hulls", the evaluation on `H` (3362-3370), "Bounded horizontal
arity" and "Removing the arity restriction". This file states the data those stages produce for
an arbitrary working scheme `W` of shape `S` (the single-model `Template83Data` of
`Lemma83PieceMatch` fixes `oneVertexShape` and a `SingleModelData`). The colour layer reuses the
model-independent `Hull83` extraction (`TpColorB`, `TpSampleB`, `Joint`, `tpResB`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): replaces the trivially true
`_general` support stubs of `Lemma83StepsSupport`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **A directed cover by strong witness models** (3352-3354): "For each finite list in a vertex
choose a small strong submodel containing it and the models already chosen for its proper sublists
... these enumerated small submodels form a directed cover of each vertex intersection ... Thus the
intersection is strong by the directed-union axioms." The images of a directed system of models of
`K` with strong maps cover `A`, each strong in `N` through `f` (input of
`LS83.strong_of_directed_cover`). -/
def StrongCover83 {K : AbstractElementaryClass.{u}} {A N : Model K.τ}
    (f : A.carrier ↪[K.τ] N.carrier) : Prop :=
  ∃ (Sys : DirectedSystem K.τ) (g : ∀ i, (Sys.obj i).carrier ↪[K.τ] A.carrier),
    (∀ i, K.Mem (Sys.obj i)) ∧ (∀ {i j} (hij : Sys.rel i j), K.Strong (Sys.map hij)) ∧
    (∀ i, K.Strong (f.comp (g i))) ∧ (∀ {i j} (hij : Sys.rel i j), (g j).comp (Sys.map hij) = g i) ∧
    ∀ a, ∃ i y, g i y = a

/-- A nonempty linear order (the chart orders `J, Z, W` and `J_H, Z_H, W_H`). -/
structure NOrd83 : Type (u + 1) where
  /-- The carrier of the nonempty linearly ordered chart. -/
  α : Type u
  [lo : LinearOrder α]
  [ne : Nonempty α]

attribute [instance] NOrd83.lo NOrd83.ne

/-- `x` lies in the value of the template on the finite suborder `s` (its horizontal support is
contained in `s`; 3372 "a term representation using at most q horizontal indices"). -/
def InSupp83 {K : AbstractElementaryClass.{u}} {T : SystemShape.{u}} (F : TermTemplate K T)
    (I : Type u) [LinearOrder I] [Nonempty I] (s : Finset I) (w : T.Vertex)
    (x : ((F.present I).obj w).carrier) : Prop :=
  ∃ (_ : Nonempty {a // a ∈ s}), ∃ y, (F.onOrder (OrderEmbedding.subtype (· ∈ s))).onVertex w y = x

/-- **A sample** (proof of Lemma 8.3, 3341-3346): "At arbitrarily high closed input levels choose
a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y all-dominated over X + b. ... We may take J, Z, and a further
order W, to be padded dense orders. ... In addition, W has many disjoint convex substrips, each of
the level size. Proposition 6.15, in its presentation-invariant form, puts Y over X into
L = F(J + W)." Here `F` is the template of `C` (`W.template`). -/
structure Sample83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) (μ : Cardinal.{u}) :
    Type (u + 1) where
  /-- The marked pair whose presentations are recorded in the sample. -/
  M : MarkedPair K S W P
  level : M.μ = μ
  /-- The order used to present the base object. -/
  J : NOrd83.{u}
  /-- The order used to present the upper object. -/
  Z : NOrd83.{u}
  /-- The auxiliary order added on the right of the base chart. -/
  Wo : NOrd83.{u}
  padJ : IsPadded J.α
  padZ : IsPadded Z.α
  padW : IsPadded Wo.α
  denseJ : DenselyOrdered J.α
  denseZ : DenselyOrdered Z.α
  denseW : DenselyOrdered Wo.α
  cardJ : #J.α = μ
  cardZ : #Z.α = μ
  cardW : #Wo.α = μ
  /-- The subset assigned to each auxiliary strip index. -/
  strip : Wo.α → Set Wo.α
  strip_convex : ∀ w, (strip w).OrdConnected
  strip_card : ∀ w, #(strip w) = μ
  strip_disj : Pairwise fun w w' => Disjoint (strip w) (strip w')
  /-- Identify the base chart presentation with the base system vertexwise. -/
  eJ : ∀ v, ((W.template.present J.α).obj v).carrier ≃[K.τ] ((W.asSystem M.hμ M.X).obj v).carrier
  /-- Identify the upper chart presentation with the upper system vertexwise. -/
  eZ : ∀ v, ((W.template.present Z.α).obj v).carrier ≃[K.τ] ((W.asSystem M.hμ M.Y).obj v).carrier
  /-- The object presented by the sum of the base and auxiliary orders. -/
  L : W.Object M.μ M.hμ
  /-- The arrow from the upper system into the enlarged chart system. -/
  toL : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem M.hμ L)
  toL_arrow : W.permitted (X := M.Y) (Y := L) toL
  /-- Identify the extended chart presentation with the enlarged system vertexwise. -/
  eL : ∀ v, ((W.template.present (J.α ⊕ₗ Wo.α)).obj v).carrier ≃[K.τ]
    ((W.asSystem M.hμ L).obj v).carrier
  overX : ∀ v x, toL.onVertex v (M.incl.onVertex v (eJ v x)) =
    eL v ((W.template.onOrder (sumLexEmbedLeftIncl J.α Wo.α)).onVertex v x)
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the identifications are isomorphisms
  of systems (3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; 3343 "L = F(J + W)"), so they commute
  with the specified maps. -/
  eJ_edge : ∀ {i j : S.Vertex} (h : S.specified i j) x,
    (W.asSystem M.hμ M.X).edge h (eJ i x) = eJ j ((W.template.present J.α).edge h x)
  eZ_edge : ∀ {i j : S.Vertex} (h : S.specified i j) x,
    (W.asSystem M.hμ M.Y).edge h (eZ i x) = eZ j ((W.template.present Z.α).edge h x)
  eL_edge : ∀ {i j : S.Vertex} (h : S.specified i j) x,
    (W.asSystem M.hμ L).edge h (eL i x) = eL j ((W.template.present (J.α ⊕ₗ Wo.α)).edge h x)

/-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the sample is presented by `N`
(aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; aec.tex 3343 "L = F(J + W)").
`eJ` is an arrow of `W` applied to `N.e` on `J`; `eL` is an arrow of `W` applied to `N.e` on
`J ⊕ₗ W`. No distinguished data. -/
def Sample83G.PresBy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {μ : Cardinal.{u}}
    {fs : W.template.FiniteSupport}
    (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (Sm : Sample83G W P μ) : Prop :=
  (∃ (hpad : Fact (IsPadded Sm.J.α)) (hJ : #Sm.J.α = Sm.M.μ),
    letI : Fact (IsPadded Sm.J.α) := hpad
    ∃ e : SystemArrow K S
        (W.asSystem Sm.M.hμ (N.pres Sm.M.hμ Sm.J.α hJ))
        (W.asSystem Sm.M.hμ Sm.M.X),
      W.permitted (X := N.pres Sm.M.hμ Sm.J.α hJ) (Y := Sm.M.X) e ∧
      ∀ v x, Sm.eJ v x = e.onVertex v (N.e Sm.M.hμ Sm.J.α hJ v x)) ∧
  (∃ (hpad : Fact (IsPadded (Sm.J.α ⊕ₗ Sm.Wo.α))) (hLW : #(Sm.J.α ⊕ₗ Sm.Wo.α) = Sm.M.μ),
    letI : Fact (IsPadded (Sm.J.α ⊕ₗ Sm.Wo.α)) := hpad
    ∃ g : SystemArrow K S
        (W.asSystem Sm.M.hμ (N.pres Sm.M.hμ (Sm.J.α ⊕ₗ Sm.Wo.α) hLW))
        (W.asSystem Sm.M.hμ Sm.L),
      W.permitted (X := N.pres Sm.M.hμ (Sm.J.α ⊕ₗ Sm.Wo.α) hLW) (Y := Sm.L) g ∧
      ∀ v x, Sm.eL v x = g.onVertex v (N.e Sm.M.hμ (Sm.J.α ⊕ₗ Sm.Wo.α) hLW v x))

/-- **The samples and their language: the fixed language** (data part of `SampleLang83G`)
  (3346-3358): "Expand a sample by sorts for the orders and
charts, chart evaluation maps, the inclusions, and the mark. ... This is one fixed set-sized
finitary expansion." `Adm` marks the expanded samples; `large` is the availability of arbitrarily
large ones with `r` injective distinguished sequences ("a long ordinal-indexed sequence bundling an
increasing sequence in each order sort and a sequence of distinct retraction indices");
`expands` reads a sample, at a level of `R`, off every admissible structure.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): added the per-vertex reduct `red`
(the vertex `K`-structures are reducts of the expansion: 3346 "Expand a sample", 3352 "Finally
include finitary LS witness functions for the underlying K-vertices") and the order-saturation
demand `sat` (3343 "Choose the presentations sufficiently rich for any prescribed set-sized
order-saturation bound"; 3360 "Treat the requested homogeneous size and the requested order
saturation as one cardinal demand"). -/
structure SampleLangData83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) (R : Set Cardinal.{u}) :
    Type (u + 1) where
  /-- The expanded first-order language for naming the sample and its chart data. -/
  L : FirstOrder.Language.{u, u}
  /-- The number of designated positions in each homogeneous sample block. -/
  r : ℕ
  /-- the order saturation of the ambient chart orders of an expanded sample -/
  sat : ∀ (M : Type u) [L.Structure M], Cardinal.{u}
  /-- the per-vertex reduct: vertex `v`'s `K`-structure is read through `red v` -/
  red : S.Vertex → (K.τ →ᴸ L)
  /-- REPAIR OF STUB DECOMPOSITION (Dec 8 night, step 1; not of the paper): the retraction
  evaluation (3348 "Include a sort of retraction indices and an evaluation function for a family
  r_i: Y → X from Corollary 6.16. Distinct indices are retained as distinct indices, even if two
  of their maps happen to be equal"): `retFn v (i, y) = r_i(y)` at vertex `v`; slot `retSlot` of
  the distinguished sequence holds retraction indices -/
  retFn : S.Vertex → L.Functions 2
  /-- The position in a block reserved for the retraction index. -/
  retSlot : Fin r
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the chart slots of the distinguished
  sequence (3361 "a long ordinal-indexed sequence bundling an increasing sequence in each order sort
  and a sequence of distinct retraction indices"; 3366 "The increasing distinguished sequences pad
  the chart orders"): slot `jSlot` runs increasingly through the chart `J`, `zSlot` through `Z`,
  and `wSlot` through the `W` part of `J + W` -/
  jSlot : Fin r
  /-- The position in a block reserved for the upper chart. -/
  zSlot : Fin r
  /-- The position in a block reserved for the auxiliary chart. -/
  wSlot : Fin r
  /-- REPAIR OF STUB DECOMPOSITION (step 1): the mark as a sort (3346 "Expand a sample by sorts
  for the orders and charts, chart evaluation maps, the inclusions, and the mark") -/
  markRel : L.Relations 1
  /-- REPAIR OF STUB DECOMPOSITION (Dec 8 night, step 1b; not of the paper): the data stage 3
  needs to rebuild `Y_H`, all per vertex (3346-3352). `fs`: the finite-support labels of `F`.
  Chart sorts `isChart s`/`chartLt s` for `s = 0` (`J`, the chart of `X`), `1` (`Z`, of `Y`) and
  `2` (`J + W`, of `L`): 3346 "Expand a sample by sorts for the orders and charts". Chart evaluation
  `evalFn s v l` (label `l` at vertex `v` on chart positions, for the charts of `X` and `Y`):
  3346 "chart evaluation maps". Representation tags `repTag s v l` and coordinate functions
  `coord s k` (the role `Lab83.labLang` plays for one vertex): 3347 "For each element of a chart
  choose a representing label and its finite list of positions. Representation tags record the
  label arity; coordinate functions have default values outside their arity." `isX`: 3346 "the
  inclusions". `witW v`: the LS witness symbols of vertex `v` (a copy of `LS83.lsW K` per vertex,
  as `LS83.pairLangM3` for one vertex): 3352 "Finally include finitary LS witness functions for
  the underlying K-vertices ... Perform this in all the finitely many vertex occurrences".
  interpretation: the order-saturation demand is the size of a dedicated sort `satSort`
  (`sat_def`), 3343 "Choose the presentations sufficiently rich for any prescribed set-sized
  order-saturation bound", 3360 "Treat the requested homogeneous size and the requested order
  saturation as one cardinal demand". -/
  fs : W.template.FiniteSupport
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the fixed `0`-ary labels naming the
  distinguished data (Definition 5.2(2), aec.tex 2103 "Fixed distinguished data are included in this
  request"; aec.tex 4072 "adding them as constants"; `DDFixedAt`) -/
  ft : FixedTerms fs
  /-- Unary predicates distinguishing the three chart sorts inside the sample. -/
  isChart : Fin 3 → L.Relations 1
  /-- Binary symbols representing strict order on the chart sorts. -/
  chartLt : Fin 3 → L.Relations 2
  /-- The function symbols interpreting labeled terms of the base and upper charts. -/
  evalFn : Fin 2 → ∀ v (l : fs.Lab v), L.Functions (fs.arity v l)
  /-- Unary predicates recording the labels of representations in the chart sorts. -/
  repTag : Fin 3 → ∀ v, fs.Lab v → L.Relations 1
  /-- Unary functions extracting the indicated argument of a chart representation. -/
  coord : Fin 3 → ℕ → L.Functions 1
  /-- The predicate marking the base-system occurrences in the expansion. -/
  isX : L.Relations 1
  /-- The language maps supplying vertexwise Löwenheim–Skolem witnesses. -/
  witW : S.Vertex → (LS83.lsW K →ᴸ L)
  /-- The predicate whose interpretation tracks the requested order-saturation size. -/
  satSort : L.Relations 1
  sat_def : ∀ (M : Type u) [L.Structure M],
    sat M = #{x : M // Language.Structure.RelMap satSort ![x]}
  /-- interpretation (Dec 9) of 3346 "Expand a sample by sorts for ... the mark" and 3354
  "Designated entries keep the necessary sorts nonempty": the finitely many mark entries (indexed
  through `P.arity`, "adjoining a finite mark") are designated by constants `markC`, and each
  occurrence carries its vertex sort `vtx v` ("Perform this in all the finitely many vertex
  occurrences"). REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): without them the term
  hulls of the evaluation need not contain the mark, nor fix its vertices. -/
  markC : Fin P.n → L.Functions 0
  /-- A predicate for the occurrences belonging to each system vertex. -/
  vtx : S.Vertex → L.Relations 1
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the sort of retraction indices
  (3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X
  from Corollary 6.16"; 3361 "a sequence of distinct retraction indices"). Without it the
  `retSlot` entries of a homogeneous bundle need not be retraction indices, and `retFn` on them
  is uncontrolled. -/
  isRet : L.Relations 1

/-- The slot formulas of the distinguished sequence (REPAIR OF STUB DECOMPOSITION, Dec 9; 3361
"bundling an increasing sequence in each order sort"): a `jSlot` entry is a chart-`J` position, a
`zSlot` entry a chart-`Z` position, a `wSlot` entry a chart-`(J + W)` position outside `J`. -/
def SampleLangData83G.slotθ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) (i : Fin D.r) : D.L.Formula (Fin 1) :=
  (if i = D.jSlot then (D.isChart 0).formula₁ (Language.Term.var 0) else ⊤) ⊓
  (if i = D.zSlot then (D.isChart 1).formula₁ (Language.Term.var 0) else ⊤) ⊓
  (if i = D.wSlot then (D.isChart 2).formula₁ (Language.Term.var 0) ⊓
    ∼((D.isChart 0).formula₁ (Language.Term.var 0)) else ⊤) ⊓
  (if i = D.retSlot then D.isRet.formula₁ (Language.Term.var 0) else ⊤)

/-- The increasing-pair formulas of the distinguished sequence (REPAIR OF STUB DECOMPOSITION,
Dec 9; 3361 "an increasing sequence in each order sort"). -/
def SampleLangData83G.slotρ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) (i : Fin D.r) : D.L.Formula (Fin 2) :=
  (if i = D.jSlot then (D.chartLt 0).formula₂ (Language.Term.var 0) (Language.Term.var 1) else ⊤) ⊓
  (if i = D.zSlot then (D.chartLt 1).formula₂ (Language.Term.var 0) (Language.Term.var 1) else ⊤) ⊓
  (if i = D.wSlot then (D.chartLt 2).formula₂ (Language.Term.var 0) (Language.Term.var 1) else ⊤)

theorem SampleLangData83G.realize_slotθ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (i : Fin D.r) (x : M) :
    (D.slotθ i).Realize (fun _ => x) ↔
      (i = D.jSlot → Language.Structure.RelMap (D.isChart 0) ![x]) ∧
      (i = D.zSlot → Language.Structure.RelMap (D.isChart 1) ![x]) ∧
      (i = D.wSlot → Language.Structure.RelMap (D.isChart 2) ![x] ∧
        ¬ Language.Structure.RelMap (D.isChart 0) ![x]) ∧
      (i = D.retSlot → Language.Structure.RelMap D.isRet ![x]) := by
  unfold SampleLangData83G.slotθ
  simp only [Language.Formula.realize_inf, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> split_ifs with h <;> simp [h]

theorem SampleLangData83G.realize_slotρ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (i : Fin D.r) (x y : M) :
    (D.slotρ i).Realize ![x, y] ↔
      (i = D.jSlot → Language.Structure.RelMap (D.chartLt 0) ![x, y]) ∧
      (i = D.zSlot → Language.Structure.RelMap (D.chartLt 1) ![x, y]) ∧
      (i = D.wSlot → Language.Structure.RelMap (D.chartLt 2) ![x, y]) := by
  unfold SampleLangData83G.slotρ
  simp only [Language.Formula.realize_inf, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_) <;> split_ifs with h <;> simp [h]

/-- **An expanded sample** (3346-3358): the `D.L`-structure `M` is an expansion of a sample at a
level of `R` by the symbols of `D` (the body of `SampleLang83G.expands`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night, step 1c; not of the paper): split out of
`SampleLang83G` so that the admissible structures can be taken to be exactly the expanded samples.
-/
def SampleLangData83G.ExpandsBy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) (M : Type u) [D.L.Structure M]
    (μ : Cardinal.{u}) (Sm : Sample83G W P μ) : Prop :=
      ∃ occ : Occurrence K S (W.asSystem Sm.M.hμ Sm.M.Y) → M, Function.Injective occ ∧
      (∀ v {n} (fn : K.τ.Functions n) (xs : Fin n → ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier),
        occ ⟨v, Language.Structure.funMap fn xs⟩ =
          Language.Structure.funMap ((D.red v).onFunction fn) (fun i => occ ⟨v, xs i⟩)) ∧
      (∀ v {n} (rl : K.τ.Relations n) (xs : Fin n → ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          Language.Structure.RelMap ((D.red v).onRelation rl) (fun i => occ ⟨v, xs i⟩)) ∧
      OrderSat83.OrderSaturated (D.sat M) Sm.J.α ∧ OrderSat83.OrderSaturated (D.sat M) Sm.Z.α ∧
      OrderSat83.OrderSaturated (D.sat M) Sm.Wo.α ∧
      (∀ y, Language.Structure.RelMap D.markRel ![y] ↔ ∃ k, y = occ (Sm.M.b k)) ∧
      (∃ (cJ : Sm.J.α → M) (cZ : Sm.Z.α → M) (cL : (Sm.J.α ⊕ₗ Sm.Wo.α) → M),
        Function.Injective cJ ∧ Function.Injective cZ ∧ Function.Injective cL ∧
        (∀ j, cL (toLex (Sum.inl j)) = cJ j) ∧
        (∀ x, Language.Structure.RelMap (D.isChart 0) ![x] ↔ x ∈ Set.range cJ) ∧
        (∀ x, Language.Structure.RelMap (D.isChart 1) ![x] ↔ x ∈ Set.range cZ) ∧
        (∀ x, Language.Structure.RelMap (D.isChart 2) ![x] ↔ x ∈ Set.range cL) ∧
        (∀ a b, Language.Structure.RelMap (D.chartLt 0) ![cJ a, cJ b] ↔ a < b) ∧
        (∀ a b, Language.Structure.RelMap (D.chartLt 1) ![cZ a, cZ b] ↔ a < b) ∧
        (∀ a b, Language.Structure.RelMap (D.chartLt 2) ![cL a, cL b] ↔ a < b) ∧
        (∀ v (l : D.fs.Lab v) (pos : Fin (D.fs.arity v l) → Sm.J.α) (h : StrictMono pos),
          Language.Structure.funMap (D.evalFn 0 v l) (cJ ∘ pos) =
            occ ⟨v, Sm.M.incl.onVertex v (Sm.eJ v (D.fs.realize v ⟨l, pos, h⟩))⟩) ∧
        (∀ v (l : D.fs.Lab v) (pos : Fin (D.fs.arity v l) → Sm.Z.α) (h : StrictMono pos),
          Language.Structure.funMap (D.evalFn 1 v l) (cZ ∘ pos) =
            occ ⟨v, Sm.eZ v (D.fs.realize v ⟨l, pos, h⟩)⟩) ∧
        (∀ y, Language.Structure.RelMap D.isX ![y] ↔
          ∃ v x, y = occ ⟨v, Sm.M.incl.onVertex v x⟩) ∧
        (∀ v x, ∃ t : SupportTerm (D.fs.Lab v) (D.fs.arity v) Sm.J.α,
          Language.Structure.RelMap (D.repTag 0 v t.label) ![occ ⟨v, Sm.M.incl.onVertex v x⟩] ∧
          (∀ k : Fin (D.fs.arity v t.label), Language.Structure.funMap (D.coord 0 k)
            ![occ ⟨v, Sm.M.incl.onVertex v x⟩] = cJ (t.pos k)) ∧
          (∀ k, D.fs.arity v t.label ≤ k → Language.Structure.funMap (D.coord 0 k)
            ![occ ⟨v, Sm.M.incl.onVertex v x⟩] = occ ⟨v, Sm.M.incl.onVertex v x⟩) ∧
          D.fs.realize v t = (Sm.eJ v).symm x) ∧
        (∀ v y, ∃ t : SupportTerm (D.fs.Lab v) (D.fs.arity v) Sm.Z.α,
          Language.Structure.RelMap (D.repTag 1 v t.label) ![occ ⟨v, y⟩] ∧
          (∀ k : Fin (D.fs.arity v t.label),
            Language.Structure.funMap (D.coord 1 k) ![occ ⟨v, y⟩] = cZ (t.pos k)) ∧
          (∀ k, D.fs.arity v t.label ≤ k →
            Language.Structure.funMap (D.coord 1 k) ![occ ⟨v, y⟩] = occ ⟨v, y⟩) ∧
          D.fs.realize v t = (Sm.eZ v).symm y) ∧
        (∀ v y, ∃ t : SupportTerm (D.fs.Lab v) (D.fs.arity v) (Sm.J.α ⊕ₗ Sm.Wo.α),
          Language.Structure.RelMap (D.repTag 2 v t.label) ![occ ⟨v, y⟩] ∧
          -- REPAIR OF STUB DECOMPOSITION (Dec 9): the tag is the chosen label (3347 "For each
          -- element of a chart choose a representing label")
          (∀ l, Language.Structure.RelMap (D.repTag 2 v l) ![occ ⟨v, y⟩] → l = t.label) ∧
          (∀ k : Fin (D.fs.arity v t.label),
            Language.Structure.funMap (D.coord 2 k) ![occ ⟨v, y⟩] = cL (t.pos k)) ∧
          (∀ k, D.fs.arity v t.label ≤ k →
            Language.Structure.funMap (D.coord 2 k) ![occ ⟨v, y⟩] = occ ⟨v, y⟩) ∧
          D.fs.realize v t = (Sm.eL v).symm (Sm.toL.onVertex v y))) ∧
      (∃ ws : ∀ v, (LS83.lsW K).Structure ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier,
        (∀ v, @LS83.LSClosed K _ (@Language.sumStructure K.τ (LS83.lsW K) _
          ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).str (ws v))) ∧
        ∀ v {n} (fn : (LS83.lsW K).Functions n)
          (xs : Fin n → ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier),
          occ ⟨v, @Language.Structure.funMap _ _ (ws v) _ fn xs⟩ =
            Language.Structure.funMap ((D.witW v).onFunction fn) (fun i => occ ⟨v, xs i⟩)) ∧
      (∃ (AR : ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl) (ix : AR.index → M),
        Function.Injective ix ∧ (∀ i v y,
          Language.Structure.funMap (D.retFn v) ![ix i, occ ⟨v, y⟩] =
            occ ⟨v, Sm.M.incl.onVertex v ((AR.retr i).onVertex v y)⟩) ∧
        -- REPAIR OF STUB DECOMPOSITION (Dec 9): the sort of retraction indices (3348)
        ∀ x, Language.Structure.RelMap D.isRet ![x] ↔ x ∈ Set.range ix) ∧
      -- REPAIR OF STUB DECOMPOSITION (Dec 9): the designated mark entries and the vertex sorts
      (∀ j : Fin P.n, Language.Structure.funMap (D.markC j) ![] =
        occ (Sm.M.b ((Sm.M.realEq.trans (P.arity Sm.M.hμ Sm.M.X)).symm j))) ∧
      (∀ v x, Language.Structure.RelMap (D.vtx v) ![x] ↔ ∃ y, x = occ ⟨v, y⟩)

/-- **An expanded sample** (3346-3358), packaged as some sample at a level of `R`.
Definitionally the old `Expands`: `∃ μ ∈ R, ∃ Sm, ExpandsBy`. -/
def SampleLangData83G.Expands {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) (M : Type u) [D.L.Structure M] : Prop :=
  ∃ μ ∈ R, ∃ Sm : Sample83G W P μ, D.ExpandsBy M μ Sm

/-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the fixed data of `X` and of `Y` agree
(Definition 5.2(2), aec.tex 2103 "Fixed distinguished data are included in this request"; aec.tex
4072 "adding them as constants"): the inclusion `X → Y` is an arrow of `C`, so it carries the data
of
`X = F(J)` to the data of `Y ≃ F(Z)`, both the fixed terms `ft.term j`. -/
def SampleLangData83G.DDEval {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) (M : Type u) [D.L.Structure M] : Prop :=
  ∀ j, Language.Structure.funMap (D.evalFn 0 (D.ft.vtx j) (D.ft.lab0 j))
      (fun a => (Fin.cast (D.ft.arity0 j) a).elim0 : _ → M) =
    Language.Structure.funMap (D.evalFn 1 (D.ft.vtx j) (D.ft.lab0 j))
      (fun a => (Fin.cast (D.ft.arity0 j) a).elim0 : _ → M)

/-- **The samples and their language** (3346-3358): the fixed language `SampleLangData83G` with
the admissible structures `Adm` (each an expanded sample, `expands`) and arbitrarily large ones
(`large`). -/
structure SampleLang83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) (R : Set Cardinal.{u})
    extends SampleLangData83G W P R where
  /-- The structures admitted as samples in the expanded language. -/
  Adm : ∀ (M : Type u) [L.Structure M], Prop
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the sequence is ordinal-indexed and
  its chart slots are increasing chart positions (3361 "a long ordinal-indexed sequence bundling an
  increasing sequence in each order sort and a sequence of distinct retraction indices") -/
  large : ∀ κ : Cardinal.{u}, ∃ (α : Type u) (_ : LinearOrder α) (_ : WellFoundedLT α) (M : Type u)
    (_ : L.Structure M), Adm M ∧ κ ≤ #α ∧ κ ≤ sat M ∧
    ∃ base : α → Fin r → M, (∀ i, Function.Injective fun a => base a i) ∧
      (∀ a i, (toSampleLangData83G.slotθ i).Realize fun _ => base a i) ∧
      ∀ a b, a < b → ∀ i, (toSampleLangData83G.slotρ i).Realize ![base a i, base b i]
  expands : ∀ (M : Type u) [L.Structure M], Adm M → toSampleLangData83G.Expands M
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the padded presentation of the samples
  (`X = F(J)`, `L = F(J + W)`, 3341-3343) and the agreement of the fixed data (`DDEval`; Definition
  5.2(2), aec.tex 2103; aec.tex 4072) -/
  pres : General.NaturalPresentation W fs (fun J _ => IsPadded J)
  dd_eval : ∀ (M : Type u) [L.Structure M], Adm M → toSampleLangData83G.DDEval M
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the samples are the constructed ones,
  so `X` and `L` carry the fixed terms (aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)";
  aec.tex 3343 "L = F(J + W)"; aec.tex 2103 "Fixed distinguished data are included in this
  request").
  The clause is for every `DD` whose data are fixed on `pres`. Filled by
  `infra_83_sample_dd_host_general`. -/
  expandsDD : ∀ (DD : DistinguishedData W) (hSL : DDFixedAt DD pres ft)
    (_harr : Section8Arrows W DD) (M : Type u) [L.Structure M], Adm M →
      ∃ μ ∈ R, ∃ Sm : Sample83G W P μ, toSampleLangData83G.ExpandsBy M μ Sm ∧
        DDHostClause DD ft hSL.choose Sm.M.X Sm.eJ ∧
        DDHostClause DD ft hSL.choose Sm.L Sm.eL

/-- **Homogeneous finite hulls** (3360): "The finite-arity extraction used in Theorem 2.6 chooses
compatible colors at all finite arities while retaining arbitrarily large homogeneous samples."
3360 "Retain at the same time arbitrarily high prescribed order-saturation bounds" (REPAIR OF
STUB DECOMPOSITION, Dec 8 night: homogeneous samples meet the joint size/saturation demand,
`Hull83.TpSampleD`). Coherent colours with arbitrarily large homogeneous admissible samples at
every arity (the
single-model fields `c`, `hc`, `hcoh` of `Template83Data`). -/
structure Hulls83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) : Type u where
  /-- The compatible sequence of block colors used to define the finite term hulls. -/
  c : (m : ℕ) → 0 < m → Hull83.TpColorB SL.L SL.r m
  hc : ∀ (n : ℕ) (κ : Cardinal.{u}), ∃ Sm : Hull83.ColorSample (Hull83.TpColorB SL.L SL.r),
    Hull83.TpSampleD SL.Adm SL.sat SL.r Sm ∧ κ ≤ #Sm.α ∧ Hull83.Homog Sm n c
  hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
    c m' hm' = Hull83.tpResB SL.r f (c m hm)
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the homogeneous samples may be taken
  ordinal-indexed (3361 "a long ordinal-indexed sequence"; 3374 "a horizontal index set containing
  an order copy of H"), the colours are realized by witness bundles (`Hull83.witB`), and they record
  the chart slots (3366 "The increasing distinguished sequences pad the chart orders") -/
  hcW : ∀ (n : ℕ) (κ : Cardinal.{u}), ∃ Sm : Hull83.ColorSample (Hull83.TpColorB SL.L SL.r),
    Hull83.TpSampleD SL.Adm SL.sat SL.r Sm ∧ κ ≤ #Sm.α ∧ WellFoundedLT Sm.α ∧ Hull83.Homog Sm n c
  hJ : ∀ (n : ℕ) (κ : Cardinal.{u}), Hull83.Joint (Hull83.TpSampleB SL.Adm SL.r) n c κ
  hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin SL.r),
    (SL.slotθ i).relabel (fun _ => (a, i)) ∈ c m hm
  hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin SL.r,
    (SL.slotρ i).relabel ![(a, i), (b, i)] ∈ c m hm

/-- **The homogeneous colours evaluated on `H`** (stage 3, first piece; aec.tex 3362-3364): "Let H
be a well-order of a sufficiently closed input size λ, and evaluate the extracted term data on H."
For each well-order `I` at a level of `T` an `SL.L`-structure `EH I` (the expanded structure of the
evaluation) with an `I`-indexed distinguished sequence (`seq`, injective in every slot) all of whose
increasing finite bundles have the homogeneous colour `Hc.c` (`evaluates`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): split out of `Template83G` (which now
`extends` it), and the expanded structure lives on its own carrier `EH` instead of on the
occurrences
of `Y_H`: the expansion has further sorts (3346 "Expand a sample by sorts for the orders and charts,
chart evaluation maps, the inclusions, and the mark"; 3348 "a sort of retraction indices"), exactly
as
an expanded sample is a structure `M` with an injective `occ` from the occurrences of `Y`
(`SampleLangData83G.Expands`). `Template83G.occH` now plays the role of `occ`.
interpretation: "a sufficiently closed input size λ" (3363) includes `ℵ₀ < λ` and `|L| < λ` (`hTL`),
so that the evaluation on `H` can sit at the level `#H`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `|L| < λ` (was `|L| ≤ λ`): the arity-removal
step needs bounded stages of bounded horizontal arity (3388-3389 "Choose nested bounded lists
exhausting Y_H in countably many steps ... increase a cardinal bound cofinally to λ"), and the
values of `F^b` on finite suborders have size below `λ`; likewise `|Lab v| < λ` for the labels of
the template of `C` (3339 "a fixed set-sized finitary term template"), which bound those values.
interpretation (Dec 9): `ℵ₀ < λ` (was `ℵ₀ ≤ λ`): the values of `F^b` on finite suborders are
term models of size up to `|L| + |Lab| + ℵ₀`, and the bounded stages of 3388 must have size below
`λ`. -/
structure EvalCol83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) : Type (u + 1) where
  /-- The eligible cardinalities of orders on which the evaluation is available. -/
  T : Set Cardinal.{u}
  hT : Tail W.eligible T
  hTEligible : EligibleSubclass W.eligible T
  hTR : T ⊆ R
  hTL : ∀ μ ∈ T, ℵ₀ < μ ∧ SL.L.card < μ ∧ ∀ v, #(SL.fs.Lab v) < μ
  /-- The carrier of the evaluation colimit for a presenting order. -/
  EH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (_hI : #I ∈ T), Type u
  /-- The expanded-language structure on the evaluation colimit. -/
  lstr : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    SL.L.Structure (EH I hI)
  /-- The evaluated homogeneous block at each index of the presenting order. -/
  seq : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T), I →
    Fin SL.r → EH I hI
  seq_inj : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) i,
    Function.Injective fun a => seq I hI a i
  evaluates : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) (m : ℕ)
    (hm : 0 < m) (s : Finset I) (h : s.card = m),
    @Hull83.tpCode SL.L _ (lstr I hI) _ (Hull83.bundleOf (seq I hI) s h) = Hc.c m hm

/-- Restricting the evaluation to a smaller tail of levels. -/
def EvalCol83G.restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc) (T' : Set Cardinal.{u})
    (hT' : EligibleSubclass W.eligible T') (h : T' ⊆ A.T) : EvalCol83G SL Hc where
  T := T'
  hT := ⟨hT'.1, hT'.2.1⟩
  hTEligible := hT'
  hTR := fun _ hμ => A.hTR (h hμ)
  hTL := fun μ hμ => A.hTL μ (h hμ)
  EH I _ _ _ hI := A.EH I (h hI)
  lstr I _ _ _ hI := A.lstr I (h hI)
  seq I _ _ _ hI := A.seq I (h hI)
  seq_inj I _ _ _ hI := A.seq_inj I (h hI)
  evaluates I _ _ _ hI := A.evaluates I (h hI)

/-- **The general template bundle** (any-scheme `Template83Data`): the extracted term data
evaluated on well-orders `H` (3362-3366): "Let H be a well-order of a sufficiently closed input
size λ, and evaluate the extracted term data on H. Write the resulting chart orders as J_H, W_H,
Z_H, and the underlying objects as X_H, Y_H, L_H. The evaluation and representation functions give
both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)."
`lstr`/`seq`/`evaluates` (from `EvalCol83G`): the expanded structure `EH` in which the
distinguished `H`-sequence has the homogeneous colours, with the occurrences of `Y_H` in it
(`occH`). `eX`, `eY` present the values by the new template
`F^b`; `hpres`, `hmark` are clauses (1)-(2) of `Lemma83Values`.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): added the per-vertex reduct
(`hredF`, `hredR`), the vertex LS witness covers (`witIncl`, `witL`, `witOrd`; 3352-3354, 3368
"The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H. They also prove
this for maps induced by order embeddings of H") and the distinguished-data clauses (`ddIncl`,
`ddL`, `ddOrdX`, `ddOrdY`; 3301 "arrows are precisely the componentwise strong embeddings
preserving its specified maps and distinguished data", Definition 5.2(2)), so that stage 4 follows
from the bundle as `Template83Data.hY`/`hL` do for one vertex. -/
structure Template83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) (R : Set Cardinal.{u})
    (DD : DistinguishedData W) (SL : SampleLang83G W P R) (Hc : Hulls83G SL) : Type (u + 1)
    extends EvalCol83G SL Hc where
  /-- The term template on the doubled system of base and upper vertices. -/
  F : TermTemplate K S.doubled
  /-- The base scheme object corresponding to an order in the eligible tail. -/
  X : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    W.Object #I (hT.1 hI)
  /-- The upper scheme object corresponding to the same order. -/
  Y : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    W.Object #I (hT.1 hI)
  /-- The marked inclusion of the base system into the upper system. -/
  incl : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    SystemArrow K S (W.asSystem (hT.1 hI) (X I hI)) (W.asSystem (hT.1 hI) (Y I hI))
  /-- The index type of the marked tuple in the upper system. -/
  bIdx : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (_hI : #I ∈ T), Type u
  /-- The occurrences realizing the mark in the upper system. -/
  b : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    bIdx I hI → Occurrence K S (W.asSystem (hT.1 hI) (Y I hI))
  /-- The template's vertexwise identification with the base system. -/
  eX : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v,
    ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ] ((W.asSystem (hT.1 hI) (X I hI)).obj v).carrier
  /-- The template's vertexwise identification with the upper system. -/
  eY : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v,
    ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ] ((W.asSystem (hT.1 hI) (Y I hI)).obj v).carrier
  hpres : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    (∀ v x, (incl I hI).onVertex v (eX I hI v x) =
      eY I hI v ((F.present I).edge
        (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
    (∀ i j (h : S.specified i j) x,
      (W.asSystem (hT.1 hI) (X I hI)).edge h (eX I hI i x) =
        eX I hI j ((F.present I).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)) ∧
    (∀ i j (h : S.specified i j) x,
      (W.asSystem (hT.1 hI) (Y I hI)).edge h (eY I hI i x) =
        eY I hI j ((F.present I).edge
          (show S.doubled.specified (Sum.inr i) (Sum.inr j) from h) x))
  hmark : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ T) (hJ : #J ∈ T),
    ∃ σ : bIdx I hI ≃ bIdx J hJ, ∀ k,
      b J hJ (σ k) = ⟨(b I hI k).1, eY J hJ _
        ((F.onOrder f).onVertex (Sum.inr _) ((eY I hI _).symm (b I hI k).2))⟩
  /-- The chart order presenting the base system of the evaluated hull. -/
  JH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (_hI : #I ∈ T), NOrd83.{u}
  /-- The chart order presenting the upper system of the evaluated hull. -/
  ZH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (_hI : #I ∈ T), NOrd83.{u}
  /-- The auxiliary chart order supplementing the base chart. -/
  WH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (_hI : #I ∈ T), NOrd83.{u}
  /-- The vertexwise comparison from the base chart presentation to the base system. -/
  genX : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v,
    ((W.template.present (JH I hI).α).obj v).carrier ≃[K.τ]
      ((W.asSystem (hT.1 hI) (X I hI)).obj v).carrier
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `X_H = F(J_H)` (aec.tex 3364
  "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)") is an isomorphism of systems, so it commutes
  with the specified maps, as `Sample83G.eJ_edge` does for the sample. -/
  genX_edge : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T)
    (i j : S.Vertex) (h : S.specified i j)
    (x : ((W.template.present (JH I hI).α).obj i).carrier),
    (W.asSystem (hT.1 hI) (X I hI)).edge h (genX I hI i x) =
      genX I hI j ((W.template.present (JH I hI).α).edge h x)
  /-- The chart order `J_H` has the input level's size and is padded. -/
  JHcard : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ T), #(JH I hI).α = #I
  JHpadded : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ T), IsPadded (JH I hI).α
  /-- The order map on the chart base induced by an input-order embedding. -/
  JHmap : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (_f : I ↪o J)
    (hI : #I ∈ T) (hJ : #J ∈ T), (JH I hI).α ↪o (JH J hJ).α
  /-- The base side of the pair template is the original template presentation on `J_H`. -/
  baseTerm : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ T) (v : S.Vertex),
    ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
      ((W.template.present (JH I hI).α).obj v).carrier
  baseTerm_edge : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ T) {i j : S.Vertex} (h : S.specified i j)
    (x : ((F.present I).obj (Sum.inl i)).carrier),
    (W.template.present (JH I hI).α).edge h (baseTerm I hI i x) =
      baseTerm I hI j ((F.present I).edge
        (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
  baseTerm_natural : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
    (hI : #I ∈ T) (hJ : #J ∈ T) (v : S.Vertex)
    (x : ((F.present I).obj (Sum.inl v)).carrier),
    baseTerm J hJ v ((F.onOrder f).onVertex (Sum.inl v) x) =
      (W.template.onOrder (JHmap I J f hI hJ)).onVertex v (baseTerm I hI v x)
  /-- The vertexwise comparison from the upper chart presentation to the upper system. -/
  genY : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v,
    ((W.template.present (ZH I hI).α).obj v).carrier ≃[K.τ]
      ((W.asSystem (hT.1 hI) (Y I hI)).obj v).carrier
  /-- The object of the enlarged diagram presented by the base and auxiliary charts. -/
  LH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    W.Object #I (hT.1 hI)
  /-- The arrow placing the upper diagram in the enlarged chart system. -/
  toLH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    SystemArrow K S (W.asSystem (hT.1 hI) (Y I hI)) (W.asSystem (hT.1 hI) (LH I hI))
  /-- The vertexwise comparison from the enlarged chart presentation to its scheme object. -/
  genL : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v,
    ((W.template.present ((JH I hI).α ⊕ₗ (WH I hI).α)).obj v).carrier ≃[K.τ]
      ((W.asSystem (hT.1 hI) (LH I hI)).obj v).carrier
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `L_H = F(J_H + W_H)` (aec.tex 3364
  "L_H = F(J_H + W_H)") is an isomorphism of systems, so it commutes with the specified maps, as
  `Sample83G.eL_edge` does for the sample. -/
  genL_edge : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T)
    (i j : S.Vertex) (h : S.specified i j)
    (x : ((W.template.present ((JH I hI).α ⊕ₗ (WH I hI).α)).obj i).carrier),
    (W.asSystem (hT.1 hI) (LH I hI)).edge h (genL I hI i x) =
      genL I hI j ((W.template.present ((JH I hI).α ⊕ₗ (WH I hI).α)).edge h x)
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the distinguished data of `X_H` and
  `L_H` are the fixed terms, read through `genX` and `genL` (aec.tex 2103 "Fixed distinguished data
  are included in this request"; aec.tex 3364 "X_H = F(J_H), ... L_H = F(J_H + W_H)"; aec.tex 3341
  "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)"). Filled by `infra_83_eval_ddgen_general`.
  -/
  ddGenX : ∀ (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    DDHostClause DD SL.ft hSL.choose (X I hI) (genX I hI)
  ddGenL : ∀ (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    DDHostClause DD SL.ft hSL.choose (LH I hI) (genL I hI)
  genXL : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v x,
    (toLH I hI).onVertex v ((incl I hI).onVertex v (genX I hI v x)) =
      genL I hI v ((W.template.onOrder (sumLexEmbedLeftIncl (JH I hI).α (WH I hI).α)).onVertex v x)
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the occurrences of `Y_H` sit
  injectively in the expanded structure `EH` (the `occ` of an expanded sample, 3346 "Expand a sample
  by sorts ...") -/
  occH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    Occurrence K S (W.asSystem (hT.1 hI) (Y I hI)) → EH I hI
  occH_inj : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    Function.Injective (occH I hI)
  /-- the vertex `K`-structures of `Y_H` are the reducts of the expansion along `SL.red v` -/
  hredF : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v {n}
      (fn : K.τ.Functions n) (xs : Fin n → ((W.asSystem (hT.1 hI) (Y I hI)).obj v).carrier),
    occH I hI ⟨v, Language.Structure.funMap fn xs⟩ =
      @Language.Structure.funMap SL.L _ (lstr I hI) _ ((SL.red v).onFunction fn)
        (fun i => occH I hI ⟨v, xs i⟩)
  hredR : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v {n}
      (rl : K.τ.Relations n) (xs : Fin n → ((W.asSystem (hT.1 hI) (Y I hI)).obj v).carrier),
    Language.Structure.RelMap rl xs ↔
      @Language.Structure.RelMap SL.L _ (lstr I hI) _ ((SL.red v).onRelation rl)
        (fun i => occH I hI ⟨v, xs i⟩)
  /-- vertex LS witnesses: `X_H → Y_H → L_H` and the maps induced by order embeddings of `H` are
  directed unions of strong witness maps -/
  witIncl : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v,
    StrongCover83 ((incl I hI).onVertex v)
  witL : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v,
    StrongCover83 ((toLH I hI).onVertex v)
  witOrd : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ T) (hJ : #J ∈ T) v,
    StrongCover83 (((eY J hJ v).toEmbedding.comp ((F.onOrder f).onVertex (Sum.inr v))).comp
      (eY I hI v).symm.toEmbedding)
  /-- the distinguished data are carried (Definition 5.2(2) "Fixed distinguished data are
  included in this request"): by the inclusion, by `Y_H → L_H`, and by the transported `F^b(f)` -/
  ddIncl : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    DD.Preserves (incl I hI)
  ddL : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    DD.Preserves (toLH I hI)
  ddOrdX : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ T) (hJ : #J ∈ T),
    ∃ σ : DD.idx (X I hI) ≃ DD.idx (X J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
      (⟨(DD.dat _ i).1, eX J hJ _ ((F.onOrder f).onVertex (Sum.inl _)
        ((eX I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)
  ddOrdY : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ T) (hJ : #J ∈ T),
    ∃ σ : DD.idx (Y I hI) ≃ DD.idx (Y J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
      (⟨(DD.dat _ i).1, eY J hJ _ ((F.onOrder f).onVertex (Sum.inr _)
        ((eY I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)
  /-- REPAIR OF STUB DECOMPOSITION (Dec 8 night, step 1; not of the paper): the retractions as
  expansion data (3348 "an evaluation function for a family r_i: Y → X from Corollary 6.16";
  3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices"):
  `ret I hI i` evaluates the expansion's `retFn` at the `i`-th distinguished retraction index -/
  ret : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T), I → ∀ v,
    ((W.asSystem (hT.1 hI) (Y I hI)).obj v).carrier →
      ((W.asSystem (hT.1 hI) (X I hI)).obj v).carrier
  hretEval : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) i v y,
    occH I hI ⟨v, (incl I hI).onVertex v (ret I hI i v y)⟩ =
      @Language.Structure.funMap SL.L _ (lstr I hI) 2 (SL.retFn v)
        ![seq I hI i SL.retSlot, occH I hI ⟨v, y⟩]
  /-- the mark as expansion data (3346 "... the inclusions, and the mark"; 3354 "Designated
  entries"): the mark entries are the values of the designated constants `markC`.
  REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): replaces "the mark relation of `EH`
  holds exactly at the mark", which fails at elements of `EH` outside every term hull. -/
  hmarkC : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    ∃ e : bIdx I hI ≃ Fin P.n, ∀ k, occH I hI (b I hI k) =
      @Language.Structure.funMap SL.L _ (lstr I hI) 0 (SL.markC (e k)) (fun i : Fin 0 => i.elim0)
  /-- the mark is named by closed terms: it lies in the value on every nonempty finite suborder -/
  markSupp : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) k
      (s : Finset I), s.Nonempty →
    InSupp83 F I s (Sum.inr (b I hI k).1) ((eY I hI _).symm (b I hI k).2)
  /-- finitary terms (3387 "Every term has finite arity"): every element of `Y_H` has finite
  horizontal support -/
  finitary : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T)
      (y : Occurrence K S (W.asSystem (hT.1 hI) (Y I hI))),
    ∃ s : Finset I, InSupp83 F I s (Sum.inr y.1) ((eY I hI y.1).symm y.2)
  /-- the values of `F^b` on finite suborders are bounded (3388 "Choose nested bounded lists
  exhausting Y_H"; 3339 "a fixed set-sized finitary term template"; 3363 "a sufficiently closed
  input size λ").
  REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): needed by `infra_83_ra_exhaust_general`,
  whose stages are unions of such values over bounded sets of finite supports. The bound is uniform
in `s` (REPAIR OF STUB DECOMPOSITION, Dec 9): `#I` has countable cofinality, so a union of `< #I`
values each of size `< #I` need not be small without a common bound. -/
  smallF : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (_hI : #I ∈ T),
    ∃ κ < #I, ∀ (s : Finset I) [Nonempty {x // x ∈ s}] (v : S.Vertex),
      #((F.present {x // x ∈ s}).obj (Sum.inr v)).carrier ≤ κ
  /-- 3376 "The positions representing r_i(u) in J_H ... require only the additional index i" -/
  retSupp : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) i v y
      (s : Finset I), InSupp83 F I s (Sum.inr v) ((eY I hI v).symm y) →
    InSupp83 F I (insert i s) (Sum.inl v) ((eX I hI v).symm (ret I hI i v y))
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the chart positions of `J_H` and
  `W_H` sit in the expanded structure `EH` as chart elements (`cJH`, `cWH`, in the chart order):
  3377-3383 "The specified positions match those representing an actual tuple u_* ∈ Y ... The
  initial partial maps are order embeddings by the recorded comparisons." -/
  cJH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    (JH I hI).α → EH I hI
  /-- Interpret the auxiliary chart positions in the expanded evaluation. -/
  cWH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    (WH I hI).α → EH I hI
  chartLink : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    (∀ a, @Language.Structure.RelMap SL.L _ (lstr I hI) 1 (SL.isChart 0) ![cJH I hI a]) ∧
    (∀ a, @Language.Structure.RelMap SL.L _ (lstr I hI) 1 (SL.isChart 2) ![cWH I hI a] ∧
      ¬ @Language.Structure.RelMap SL.L _ (lstr I hI) 1 (SL.isChart 0) ![cWH I hI a]) ∧
    (∀ a b, @Language.Structure.RelMap SL.L _ (lstr I hI) 2 (SL.chartLt 0) ![cJH I hI a,
      cJH I hI b] ↔
      a < b) ∧
    (∀ a b, @Language.Structure.RelMap SL.L _ (lstr I hI) 2 (SL.chartLt 2) ![cWH I hI a,
      cWH I hI b] ↔
      a < b)
  /-- representation equalities for horizontal supports (3364 "The evaluation and representation
  functions give both directions of generation"; 3366 "Representation equalities concern fixed
  finite tuples of terms"; 3374 "Coordinate functions and representations preserve finite support.
  Thus the positions representing u in J_H + W_H use a fixed finite number of indices per
  position"; 3376 "The positions representing r_i(u) in J_H ... require only the additional
  index i"): an element supported in `s` is generated by chart positions that are values of terms
  in the distinguished sequence on `s`.
  REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): replaces the per-position support
  functions `suppJ`, `suppW`, `suppZ` (with "positions of an element supported in `s` have
  supports inside `s`", which needs canonical minimal supports, never claimed by the paper) and
  the term clauses of `chartLink` by "the positions of an element supported in `s` are terms over
  the bundle of `s`". The `Z_H`-clause `repY` is dropped: 3374 only concerns the positions in
  `J_H + W_H` (and in `J_H` for `r_i(u)`). -/
  repX : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v x
      (s : Finset I), InSupp83 F I s (Sum.inl v) ((eX I hI v).symm x) →
    ∃ Q : Finset (JH I hI).α, (∀ z ∈ Q, ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
        cJH I hI z = @Language.Term.realize SL.L _ (lstr I hI) _
          (fun p => seq I hI p.1.val p.2) t) ∧
      InSupp83 W.template (JH I hI).α Q v ((genX I hI v).symm x)
  repL : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v y
      (s : Finset I), InSupp83 F I s (Sum.inr v) ((eY I hI v).symm y) →
    ∃ Q : Finset ((JH I hI).α ⊕ₗ (WH I hI).α),
      (∀ z ∈ Q, ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
        Sum.elim (cJH I hI) (cWH I hI) (ofLex z) =
          @Language.Term.realize SL.L _ (lstr I hI) _ (fun p => seq I hI p.1.val p.2) t) ∧
      InSupp83 W.template ((JH I hI).α ⊕ₗ (WH I hI).α) Q v
        ((genL I hI v).symm ((toLH I hI).onVertex v y))
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the occurrences of `Y_H` in the
  evaluation are generated by the distinguished sequence and carry their vertex sort and their
  `J_H + W_H` representation, as in an expanded sample (3364 "The evaluation and representation
  functions give both directions of generation"; 3366 "Representation equalities concern fixed
  finite tuples of terms and therefore hold in actual homogeneous samples"; 3347 "For each element
  of a chart choose a representing label and its finite list of positions"; 3352 "Perform this in
  all the finitely many vertex occurrences"). Needed by `infra_83_bm_elem_general` (3378 "The
  specified positions match those representing an actual tuple u_* ∈ Y"): an element supported in
  `s` is a term over the bundle of `s` (`occTerm`), of sort `vtx v` (`vtxH`), whose `J + W`
  representation tag and coordinates are the label and chart positions of its image in `L_H`
  (`repLH`). -/
  occTerm : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T)
      (y : Occurrence K S (W.asSystem (hT.1 hI) (Y I hI))) (s : Finset I),
    InSupp83 F I s (Sum.inr y.1) ((eY I hI y.1).symm y.2) →
    ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      occH I hI y = @Language.Term.realize SL.L _ (lstr I hI) _ (fun p => seq I hI p.1.val p.2) t
  vtxH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v y,
    @Language.Structure.RelMap SL.L _ (lstr I hI) 1 (SL.vtx v) ![occH I hI ⟨v, y⟩]
  repLH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T) v y,
    ∃ t : SupportTerm (SL.fs.Lab v) (SL.fs.arity v) ((JH I hI).α ⊕ₗ (WH I hI).α),
      @Language.Structure.RelMap SL.L _ (lstr I hI) 1 (SL.repTag 2 v t.label) ![occH I hI ⟨v, y⟩] ∧
      (∀ k : Fin (SL.fs.arity v t.label),
        @Language.Structure.funMap SL.L _ (lstr I hI) 1 (SL.coord 2 k) ![occH I hI ⟨v, y⟩] =
          Sum.elim (cJH I hI) (cWH I hI) (ofLex (t.pos k))) ∧
      SL.fs.realize v t = (genL I hI v).symm ((toLH I hI).onVertex v y)

namespace Template83G

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}

/-- **Vertex LS witnesses** (3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H,
including mixed sizes. ... Since arrows of C are componentwise, these are underlying arrows."
The inclusions, the maps to `L_H`, and the transported `F^b(f)` on both components are arrows of
`C` (`W.permitted`). -/
def VertexLS (D : Template83G W P R DD SL Hc) : Prop :=
  (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T),
    W.permitted (X := D.X I hI) (Y := D.Y I hI) (D.incl I hI) ∧
    W.permitted (X := D.Y I hI) (Y := D.LH I hI) (D.toLH I hI)) ∧
  (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ D.T) (hJ : #J ∈ D.T),
    (∃ gX : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem (D.hT.1 hJ) (D.X J hJ)),
      W.permitted (X := D.X I hI) (Y := D.X J hJ) gX ∧
      ∀ v x, gX.onVertex v (D.eX I hI v x) = D.eX J hJ v ((D.F.onOrder f).onVertex (Sum.inl v) x)) ∧
    (∃ gY : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.Y I hI)) (W.asSystem (D.hT.1 hJ) (D.Y J hJ)),
      W.permitted (X := D.Y I hI) (Y := D.Y J hJ) gY ∧
      ∀ v x, gY.onVertex v (D.eY I hI v x) = D.eY J hJ v ((D.F.onOrder f).onVertex (Sum.inr v) x)))

/-- An occurrence of `Y_H` has a term representation using at most `q` horizontal indices
(3372 "each individual entry has a term representation using at most q horizontal indices"): it is
the image of the value of `F^b` on a finite suborder of `I` with at most `q` points. -/
def HorizSupport (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] (hI : #I ∈ D.T) (q : ℕ) (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) :
    Prop :=
  ∃ (s : Finset I) (_ : Nonempty {x // x ∈ s}), s.card ≤ q ∧
    ∃ x, D.eY I hI y.1 ((D.F.onOrder (OrderEmbedding.subtype (· ∈ s))).onVertex (Sum.inr y.1) x)
      = y.2

/-- **Bounded horizontal arity** (3372-3385): the mark realizes the prescribed type ("The mixed
stationary prescription first shows that the mark in Y_H realizes p_{X_H}"), and every bounded
list `(b, c)` whose entries have a common finite horizontal arity bound has a type over `X_H`
isolated relative to `b` (3385 "It follows that tp(b, c/X_H) is isolated relative to b").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the realizing identification `realEq` of
the mark's positions with the prescribed type's variables is produced here, not by the evaluation
(it was a field of `Template83G`): 3372 "The mixed stationary prescription first shows that the mark
in Y_H realizes p_{X_H}" is the first place the paper relates the mark of `Y_H` to `p_{X_H}`. -/
def BoundedArity (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T),
    (∃ realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx,
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (P.assign (D.hT.1 hI) (D.X I hI)) realEq (Equiv.refl _)) ∧
    ∀ (q : ℕ) (cIdx : Type u) (c : cIdx → Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))),
      #cIdx < #I → (∀ k, D.HorizSupport I hI q (c k)) →
      IsRelativelyIsolated (uIdx := D.bIdx I hI) (cIdx := cIdx)
        (asTuple (D.incl I hI) (hLS.1 I hI).1 (seqJoint (D.b I hI) c)) (Equiv.refl _)

/-- **Removing the arity restriction** (3387-3393): "Thus Y_H is all-dominated." -/
def AllDom (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T),
    AllDominated (D.incl I hI) (hLS.1 I hI).1 (D.bIdx I hI) (D.b I hI)

/-- The values of the general template: marked pairs once the stages hold. -/
noncomputable def val (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS) (hBA : D.BoundedArity hLS)
    (hAD : D.AllDom hLS) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) : MarkedPair K S W P :=
  ⟨#I, D.hT.1 hI, D.X I hI, D.Y I hI, D.incl I hI, (hLS.1 I hI).1, D.bIdx I hI, D.b I hI,
    (hBA I hI).1.choose, (hBA I hI).1.choose_spec, hAD I hI⟩

/-- **Assembly** (first sentence of Lemma 8.3 from the stages): the values are marked pairs,
presented by `F^b`, with the order arrows and the mark carried (`Lemma83Values`). -/
theorem values (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS) (hBA : D.BoundedArity hLS)
    (hAD : D.AllDom hLS) :
    Lemma83Values W P D.F D.T (fun I _ _ _ hI => D.val hLS hBA hAD I hI)
      (fun I _ _ _ hI => D.eX I hI) (fun I _ _ _ hI => D.eY I hI) :=
  ⟨fun I _ _ _ hI => ⟨rfl, D.hpres I hI⟩, fun I J _ _ _ _ _ _ f hI hJ => D.hmark I J f hI hJ,
    fun I J _ _ _ _ _ _ f hI hJ => hLS.2 I J f hI hJ⟩

end Template83G

/-- The concrete Lemma 8.3 construction before its natural-presentation data is erased by
projecting to `Lemma83Values`. Section 8.4 uses `data.JH` and `data.genX` to keep the base copy of
the pair template aligned with the working scheme's natural presentation. -/
structure Template83Construction {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) (R : Set Cardinal.{u})
    (DD : DistinguishedData W) : Type (u + 1) where
  /-- The expanded sample language and the admissible sample structures. -/
  samples : SampleLang83G W P R
  fixed : DDFixedAt DD samples.pres samples.ft
  /-- The compatible finite hulls obtained from the admitted samples. -/
  hulls : Hulls83G samples
  /-- The resulting term template and the comparison data on its eligible tail. -/
  data : Template83G W P R DD samples hulls
  vertexLS : data.VertexLS
  boundedArity : data.BoundedArity vertexLS
  allDominated : data.AllDom vertexLS
  amalgamation : ∀ μ, μ ∈ R → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ

end
end AEC
