/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import Mathlib.Tactic.FinCases
public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83SampleDdHostGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.LSNested83
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The samples and their language (the expansion).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-! ### The fixed language and the expanded samples (aec.tex 3346-3358)

interpretation (Dec 8 night): the language is built concretely as sums of the symbol families the
proof names; an expanded sample is a sample at a level of `R` with the carrier
"occurrences of `Y`, the charts `Z` and `J + W` (with `J` inside it), the retraction indices and a
sort of order-saturation points". -/

namespace SampleExp83

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

open Classical in
/-- Function symbols (3346-3352): the vertex `K`-symbols, the retraction evaluation, the chart
evaluation maps, the coordinate functions and the vertex LS witness functions. -/
inductive Fn (fs : W.template.FiniteSupport) : ℕ → Type u
  | tau (v : S.Vertex) {n : ℕ} (f : K.τ.Functions n) : Fn fs n
  | ret (v : S.Vertex) : Fn fs 2
  | eval (s : Fin 2) (v : S.Vertex) (l : fs.Lab v) : Fn fs (fs.arity v l)
  | coord (s : Fin 3) (k : ℕ) : Fn fs 1
  | wit (v : S.Vertex) {n : ℕ} (f : (LS83.lsW K).Functions n) : Fn fs n
  | markC (j : ℕ) : Fn fs 0

open Classical in
/-- Relation symbols (3346-3347): the vertex `K`-relations, the mark, the chart sorts,
representation tags, the inclusion, the saturation sort and the chart orders. -/
inductive Rel (fs : W.template.FiniteSupport) : ℕ → Type u
  | tau (v : S.Vertex) {n : ℕ} (r : K.τ.Relations n) : Rel fs n
  | mark : Rel fs 1
  | isChart (s : Fin 3) : Rel fs 1
  | repTag (s : Fin 3) (v : S.Vertex) (l : fs.Lab v) : Rel fs 1
  | isX : Rel fs 1
  | sat : Rel fs 1
  | chartLt (s : Fin 3) : Rel fs 2
  | vtx (v : S.Vertex) : Rel fs 1
  | isRet : Rel fs 1

open Classical in
/-- The fixed language (3358 "This is one fixed set-sized finitary expansion"). -/
def lang (fs : W.template.FiniteSupport) : FirstOrder.Language.{u, u} := ⟨Fn fs, Rel fs⟩

variable (P : StationaryPrescription K S W) (R : Set Cardinal.{u})

open Classical in
/-- The fixed language data. -/
abbrev data (fs : W.template.FiniteSupport) (ft : FixedTerms fs) : SampleLangData83G W P R where
  L := lang fs
  r := 4
  sat := fun M _ => #{x : M // Language.Structure.RelMap (L := lang fs) (Rel.sat : Rel fs 1) ![x]}
  red v := { onFunction := fun _ f => Fn.tau v f, onRelation := fun _ r => Rel.tau v r }
  retFn v := Fn.ret v
  retSlot := 1
  jSlot := 2
  zSlot := 0
  wSlot := 3
  markRel := Rel.mark
  fs := fs
  ft := ft
  isChart s := Rel.isChart s
  chartLt s := Rel.chartLt s
  evalFn s v l := Fn.eval s v l
  repTag s v l := Rel.repTag s v l
  coord s k := Fn.coord s k
  isX := Rel.isX
  witW v := { onFunction := fun _ f => Fn.wit v f, onRelation := fun _ r => PEmpty.elim r }
  satSort := Rel.sat
  sat_def := fun _ _ => rfl
  markC j := Fn.markC j.val
  vtx v := Rel.vtx v
  isRet := Rel.isRet

variable {P}

open Classical in
/-- A sample with its Corollary 6.16 family and the saturation bound. -/
structure Ctx (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  /-- The eligible level of the marked pair used to expand the sample. -/
  μ : Cardinal.{u}
  /-- The marked-pair sample whose occurrences and chart indices are expanded. -/
  Sm : Sample83G W P μ
  /-- The approximate retractions available in the sample. -/
  AR : ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl
  /-- The cardinal whose named sort witnesses the saturation demand. -/
  κ : Cardinal.{u}

open Classical in
/-- A padded order of size `μ` contains an increasing copy of the initial ordinal of `μ`
(Definition: "Padding means that the order has a well-ordered subset of its own cardinality",
aec.tex 3343). -/
theorem padEmb {X : Type u} [LinearOrder X] (hX : IsPadded X) {μ : Cardinal.{u}} (hμ : #X = μ) :
    Nonempty (μ.ord.ToType ↪o X) := by
  subst hμ
  obtain ⟨s, hs, hwf⟩ := hX.padded
  have : WellFoundedLT s := ⟨hwf.apply⟩
  have h1 : Cardinal.ord #X ≤ Ordinal.type (α := s) (· < ·) := by
    rw [← hs]; exact Cardinal.ord_le_type _
  rw [← Ordinal.type_toType (Cardinal.ord #X)] at h1
  obtain ⟨f⟩ := Ordinal.type_le_iff'.1 h1
  exact ⟨(OrderEmbedding.ofStrictMono (fun a => (f a : X)) fun a b h => f.map_rel_iff.2 h)⟩

namespace Ctx


variable (C : Ctx W P)

open Classical in
/-- The occurrences of the sample's upper system. -/
abbrev Occ := Occurrence K S (W.asSystem C.Sm.M.hμ C.Sm.M.Y)
open Classical in
/-- The carrier of a vertex model in the sample's upper system. -/
abbrev V (v : S.Vertex) := ((W.asSystem C.Sm.M.hμ C.Sm.M.Y).obj v).carrier
open Classical in
/-- Occurrences, chart positions, retraction indices, and saturation points. -/
abbrev Car := C.Occ ⊕ (C.Sm.Z.α ⊕ ((C.Sm.J.α ⊕ₗ C.Sm.Wo.α) ⊕ (C.AR.index ⊕ C.κ.out)))

open Classical in
/-- Include an upper-system occurrence in its own sort of the expansion. -/
def occ (o : C.Occ) : C.Car := Sum.inl o
open Classical in
/-- Include an upper chart position in the expanded carrier. -/
def cZ (z : C.Sm.Z.α) : C.Car := Sum.inr (Sum.inl z)
open Classical in
/-- Include a position of the enlarged chart in the expanded carrier. -/
def cL (x : C.Sm.J.α ⊕ₗ C.Sm.Wo.α) : C.Car := Sum.inr (Sum.inr (Sum.inl x))
open Classical in
/-- Include a base chart position through the left summand of the enlarged chart. -/
def cJ (j : C.Sm.J.α) : C.Car := C.cL (toLex (Sum.inl j))
open Classical in
/-- Name a retraction index by its representative in the expanded carrier. -/
def ix (i : C.AR.index) : C.Car := Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
open Classical in
/-- Include a point of the dedicated saturation sort. -/
def se (a : C.κ.out) : C.Car := Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))
open Classical in
/-- A fixed carrier point used to interpret functions outside their intended sorts. -/
noncomputable def dflt : C.Car := C.cZ (Classical.arbitrary _)

open Classical in
theorem occ_inj : Function.Injective C.occ := Sum.inl_injective
open Classical in
theorem cZ_inj : Function.Injective C.cZ := Sum.inr_injective.comp Sum.inl_injective
open Classical in
theorem cL_inj : Function.Injective C.cL :=
  Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
open Classical in
theorem cJ_inj : Function.Injective C.cJ :=
  C.cL_inj.comp (toLex.injective.comp Sum.inl_injective)
open Classical in
theorem ix_inj : Function.Injective C.ix :=
  Sum.inr_injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective))
open Classical in
theorem se_inj : Function.Injective C.se :=
  Sum.inr_injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective))

open Classical in
theorem occ_v_inj {v : S.Vertex} {n : ℕ} {ys zs : Fin n → C.V v}
    (h : (fun i => C.occ ⟨v, ys i⟩) = fun i => C.occ ⟨v, zs i⟩) : ys = zs := by
  funext i
  have := C.occ_inj (congrFun h i)
  simpa using this

open Classical in
/-- The tuple consists of occurrences at vertex `v`. -/
def AtV (v : S.Vertex) {n : ℕ} (xs : Fin n → C.Car) : Prop :=
  ∃ ys : Fin n → C.V v, xs = fun i => C.occ ⟨v, ys i⟩

variable (fs : W.template.FiniteSupport) {ft : FixedTerms fs}

open Classical in
/-- The vertex LS witness structures (3352). -/
@[instance_reducible]
noncomputable def ws (v : S.Vertex) : (LS83.lsW K).Structure (C.V v) :=
  LS83.witStr (fun A => chosenHull ((W.asSystem C.Sm.M.hμ C.Sm.M.Y).inK v) A)

open Classical in
/-- Chosen representing labels (3347 "For each element of a chart choose a representing label
and its finite list of positions"). -/
noncomputable def repJ (v : S.Vertex) (x : ((W.asSystem C.Sm.M.hμ C.Sm.M.X).obj v).carrier) :
    SupportTerm (fs.Lab v) (fs.arity v) C.Sm.J.α :=
  (fs.realize_surjective v ((C.Sm.eJ v).symm x)).choose
open Classical in
/-- Choose a finite support representation of an upper occurrence in the upper chart. -/
noncomputable def repZ (v : S.Vertex) (y : C.V v) : SupportTerm (fs.Lab v) (fs.arity v) C.Sm.Z.α :=
  (fs.realize_surjective v ((C.Sm.eZ v).symm y)).choose
open Classical in
/-- Choose a finite support representation of an occurrence in the enlarged chart. -/
noncomputable def repL (v : S.Vertex) (y : C.V v) :
    SupportTerm (fs.Lab v) (fs.arity v) (C.Sm.J.α ⊕ₗ C.Sm.Wo.α) :=
  (fs.realize_surjective v ((C.Sm.eL v).symm (C.Sm.toL.onVertex v y))).choose

open Classical in
/-- The representation of an occurrence in chart `s`, as a label and positions in the carrier. -/
noncomputable def repData (s : Fin 3) (o : C.Occ) :
    Option (Σ l : fs.Lab o.1, Fin (fs.arity o.1 l) → C.Car) :=
  if s = 0 then
    (if h : ∃ x, o.2 = C.Sm.M.incl.onVertex o.1 x then
      some ⟨(C.repJ fs o.1 h.choose).label, C.cJ ∘ (C.repJ fs o.1 h.choose).pos⟩ else none)
  else if s = 1 then some ⟨(C.repZ fs o.1 o.2).label, C.cZ ∘ (C.repZ fs o.1 o.2).pos⟩
  else some ⟨(C.repL fs o.1 o.2).label, C.cL ∘ (C.repL fs o.1 o.2).pos⟩

open Classical in
theorem repData_zero (v : S.Vertex) (x : ((W.asSystem C.Sm.M.hμ C.Sm.M.X).obj v).carrier) :
    C.repData fs 0 ⟨v, C.Sm.M.incl.onVertex v x⟩ =
      some ⟨(C.repJ fs v x).label, C.cJ ∘ (C.repJ fs v x).pos⟩ := by
  have h : ∃ x', C.Sm.M.incl.onVertex v x = C.Sm.M.incl.onVertex v x' := ⟨x, rfl⟩
  rw [repData, ite_eq_left rfl, dite_eq_left h]
  rw [show h.choose = x from ((C.Sm.M.incl.onVertex v).injective h.choose_spec).symm]

open Classical in
/-- Coordinate functions (3347 "coordinate functions have default values outside their arity"). -/
noncomputable def coordO (s : Fin 3) (k : ℕ) (o : C.Occ) : C.Car :=
  match C.repData fs s o with
  | some ⟨l, c⟩ => if hk : k < fs.arity o.1 l then c ⟨k, hk⟩ else C.occ o
  | none => C.occ o

open Classical in
/-- Read an argument of a represented term, returning the default point outside its domain. -/
noncomputable def coordF (s : Fin 3) (k : ℕ) (m : C.Car) : C.Car :=
  if h : ∃ o, m = C.occ o then C.coordO fs s k h.choose else m

open Classical in
theorem coordF_occ (s : Fin 3) (k : ℕ) (o : C.Occ) :
    C.coordF fs s k (C.occ o) = C.coordO fs s k o := by
  have h : ∃ o', C.occ o = C.occ o' := ⟨o, rfl⟩
  rw [coordF, dite_eq_left h]
  rw [show h.choose = o from (C.occ_inj h.choose_spec).symm]

open Classical in
/-- The chart evaluation maps (3346). -/
noncomputable def evJ (v : S.Vertex) (l : fs.Lab v)
    (p : {pos : Fin (fs.arity v l) → C.Sm.J.α // StrictMono pos}) : C.Car :=
  C.occ ⟨v, C.Sm.M.incl.onVertex v (C.Sm.eJ v (fs.realize v ⟨l, p.val, p.property⟩))⟩
open Classical in
/-- Evaluate a labeled term using the upper chart representation. -/
noncomputable def evZ (v : S.Vertex) (l : fs.Lab v)
    (p : {pos : Fin (fs.arity v l) → C.Sm.Z.α // StrictMono pos}) : C.Car :=
  C.occ ⟨v, C.Sm.eZ v (fs.realize v ⟨l, p.val, p.property⟩)⟩
open Classical in
/-- Interpret a term evaluation symbol of the appropriate chart sort. -/
noncomputable def evalF (s : Fin 2) (v : S.Vertex) (l : fs.Lab v)
    (xs : Fin (fs.arity v l) → C.Car) : C.Car :=
  if s = 0 then
    (if h : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.J.α // StrictMono pos}, xs = C.cJ ∘ p.val then
      C.evJ fs v l h.choose else C.dflt)
  else
    (if h : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.Z.α // StrictMono pos}, xs = C.cZ ∘ p.val then
      C.evZ fs v l h.choose else C.dflt)

open Classical in
/-- The retraction evaluation (3348). -/
noncomputable def retF (v : S.Vertex) (xs : Fin 2 → C.Car) : C.Car :=
  if h : ∃ p : C.AR.index × C.V v, xs = ![C.ix p.1, C.occ ⟨v, p.2⟩] then
    C.occ ⟨v, C.Sm.M.incl.onVertex v ((C.AR.retr h.choose.1).onVertex v h.choose.2)⟩
  else C.dflt

open Classical in
/-- Interpretation of the function symbols. -/
noncomputable def funMapF : ∀ {n : ℕ}, Fn (W := W) fs n → (Fin n → C.Car) → C.Car
  | _, .tau v f, xs => if h : C.AtV v xs then
      C.occ ⟨v, Language.Structure.funMap f h.choose⟩ else C.dflt
  | _, .ret v, xs => C.retF v xs
  | _, .eval s v l, xs => C.evalF fs s v l xs
  | _, .coord s k, xs => C.coordF fs s k (xs 0)
  | _, .wit v f, xs => if h : C.AtV v xs then
      C.occ ⟨v, @Language.Structure.funMap _ _ (C.ws v) _ f h.choose⟩ else C.dflt
  | _, .markC j, _ => if hj : j < P.n then
      C.occ (C.Sm.M.b ((C.Sm.M.realEq.trans (P.arity C.Sm.M.hμ C.Sm.M.X)).symm ⟨j, hj⟩)) else C.dflt

open Classical in
/-- The chart sorts. -/
def inChart (s : Fin 3) (m : C.Car) : Prop :=
  if s = 0 then m ∈ Set.range C.cJ else if s = 1 then m ∈ Set.range C.cZ else m ∈ Set.range C.cL

open Classical in
/-- The chart orders. -/
def ltC (s : Fin 3) (a b : C.Car) : Prop :=
  if s = 0 then ∃ a' b', a = C.cJ a' ∧ b = C.cJ b' ∧ a' < b'
  else if s = 1 then ∃ a' b', a = C.cZ a' ∧ b = C.cZ b' ∧ a' < b'
  else ∃ a' b', a = C.cL a' ∧ b = C.cL b' ∧ a' < b'

open Classical in
/-- Interpretation of the relation symbols. -/
def relMapF : ∀ {n : ℕ}, Rel (W := W) fs n → (Fin n → C.Car) → Prop
  | _, .tau v r, xs => ∃ ys : _ → C.V v, xs = (fun i => C.occ ⟨v, ys i⟩) ∧
      Language.Structure.RelMap r ys
  | _, .mark, xs => ∃ k, xs 0 = C.occ (C.Sm.M.b k)
  | _, .isChart s, xs => C.inChart s (xs 0)
  | _, .repTag s v l, xs => ∃ y : C.V v, xs 0 = C.occ ⟨v, y⟩ ∧
      ∃ c, C.repData fs s ⟨v, y⟩ = some ⟨l, c⟩
  | _, .isX, xs => ∃ v x, xs 0 = C.occ ⟨v, C.Sm.M.incl.onVertex v x⟩
  | _, .sat, xs => xs 0 ∈ Set.range C.se
  | _, .chartLt s, xs => C.ltC s (xs 0) (xs 1)
  | _, .vtx v, xs => ∃ y : C.V v, xs 0 = C.occ ⟨v, y⟩
  | _, .isRet, xs => xs 0 ∈ Set.range C.ix

open Classical in
/-- The expanded sample. -/
@[instance_reducible]
noncomputable def str : (lang (W := W) fs).Structure C.Car where
  funMap f xs := C.funMapF fs f xs
  RelMap r xs := C.relMapF fs r xs

open Classical in
theorem repData_one (o : C.Occ) :
    C.repData fs 1 o = some ⟨(C.repZ fs o.1 o.2).label, C.cZ ∘ (C.repZ fs o.1 o.2).pos⟩ := by
  rw [repData, ite_eq_right (by decide), ite_eq_left rfl]

open Classical in
theorem repData_two (o : C.Occ) :
    C.repData fs 2 o = some ⟨(C.repL fs o.1 o.2).label, C.cL ∘ (C.repL fs o.1 o.2).pos⟩ := by
  rw [repData, ite_eq_right (by decide), ite_eq_right (by decide)]

open Classical in
theorem coordO_some {s : Fin 3} {o : C.Occ} {l : fs.Lab o.1} {c : Fin (fs.arity o.1 l) → C.Car}
    (h : C.repData fs s o = some ⟨l, c⟩) (k : ℕ) :
    C.coordO fs s k o = if hk : k < fs.arity o.1 l then c ⟨k, hk⟩ else C.occ o := by
  rw [coordO, h]

open Classical in
theorem sat_eq : @SampleLangData83G.sat _ _ W P R (data P R fs ft) C.Car (C.str fs) = C.κ := by
  change #{x : C.Car // C.relMapF fs Rel.sat ![x]} = C.κ
  simp only [relMapF, Matrix.cons_val_zero]
  exact (Cardinal.mk_range_eq C.se C.se_inj).trans (Cardinal.mk_out C.κ)

open Classical in
/-- **The expanded sample satisfies the clauses of `Expands`** (3346-3358). -/
theorem expands_str (sJ : OrderSat83.OrderSaturated C.κ C.Sm.J.α)
    (sZ : OrderSat83.OrderSaturated C.κ C.Sm.Z.α) (sW : OrderSat83.OrderSaturated C.κ C.Sm.Wo.α) :
    @SampleLangData83G.ExpandsBy _ _ W P R (data P R fs ft) C.Car (C.str fs) C.μ C.Sm := by
  let _ := C.str fs
  have hsat := C.sat_eq (R := R) (ft := ft) fs
  refine ⟨C.occ, C.occ_inj, ?_, ?_, by rw [hsat]; exact sJ, by rw [hsat]; exact sZ,
    by rw [hsat]; exact sW, ?_, ⟨C.cJ, C.cZ, C.cL, C.cJ_inj, C.cZ_inj, C.cL_inj, fun j => rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨C.ws, ?_, ?_⟩, ⟨C.AR, C.ix, C.ix_inj,
        ?_, fun x => ?_⟩,
    fun j => ?_, fun v x => ?_⟩
  · intro v n fn xs
    change C.occ _ = C.funMapF fs (Fn.tau v fn) (fun i => C.occ ⟨v, xs i⟩)
    have h : C.AtV v (fun i => C.occ ⟨v, xs i⟩) := ⟨xs, rfl⟩
    rw [funMapF, dite_eq_left h, ← C.occ_v_inj h.choose_spec]
  · intro v n rl xs
    change _ ↔ C.relMapF fs (Rel.tau v rl) (fun i => C.occ ⟨v, xs i⟩)
    rw [relMapF]
    exact ⟨fun h => ⟨xs, rfl, h⟩, fun ⟨ys, hys, h⟩ => by rwa [C.occ_v_inj hys]⟩
  · intro y
    change C.relMapF fs Rel.mark ![y] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]
  · intro x
    change C.inChart 0 (![x] 0) ↔ _
    simp [inChart]
  · intro x
    change C.inChart 1 (![x] 0) ↔ _
    simp [inChart]
  · intro x
    change C.inChart 2 (![x] 0) ↔ _
    simp [inChart]
  · intro a b
    change C.ltC 0 (![C.cJ a, C.cJ b] 0) (![C.cJ a, C.cJ b] 1) ↔ _
    simp [ltC, C.cJ_inj.eq_iff]
  · intro a b
    change C.ltC 1 (![C.cZ a, C.cZ b] 0) (![C.cZ a, C.cZ b] 1) ↔ _
    simp [ltC, C.cZ_inj.eq_iff]
  · intro a b
    change C.ltC 2 (![C.cL a, C.cL b] 0) (![C.cL a, C.cL b] 1) ↔ _
    simp [ltC, C.cL_inj.eq_iff]
  · intro v l pos h
    change C.evalF fs 0 v l (C.cJ ∘ pos) = _
    have hh : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.J.α // StrictMono pos},
        C.cJ ∘ pos = C.cJ ∘ p.val := ⟨⟨pos, h⟩, rfl⟩
    unfold evalF
    rw [ite_eq_left rfl, dite_eq_left hh]
    rw [show hh.choose = ⟨pos, h⟩ from
      Subtype.ext (funext fun i => C.cJ_inj (congrFun hh.choose_spec i)).symm]
    rfl
  · intro v l pos h
    change C.evalF fs 1 v l (C.cZ ∘ pos) = _
    have hh : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.Z.α // StrictMono pos},
        C.cZ ∘ pos = C.cZ ∘ p.val := ⟨⟨pos, h⟩, rfl⟩
    unfold evalF
    rw [ite_eq_right (by decide), dite_eq_left hh]
    rw [show hh.choose = ⟨pos, h⟩ from
      Subtype.ext (funext fun i => C.cZ_inj (congrFun hh.choose_spec i)).symm]
    rfl
  · intro y
    change C.relMapF fs Rel.isX ![y] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]
  · intro v x
    have hd := C.repData_zero fs v x
    refine ⟨C.repJ fs v x, ⟨_, by simp, _, hd⟩, fun k => ?_, fun k hk => ?_,
      (fs.realize_surjective v _).choose_spec⟩
    · change C.coordF fs 0 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_left k.isLt
    · change C.coordF fs 0 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_right (not_lt.2 hk)
  · intro v y
    have hd := C.repData_one fs ⟨v, y⟩
    refine ⟨C.repZ fs v y, ⟨_, by simp, _, hd⟩, fun k => ?_, fun k hk => ?_,
      (fs.realize_surjective v _).choose_spec⟩
    · change C.coordF fs 1 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_left k.isLt
    · change C.coordF fs 1 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_right (not_lt.2 hk)
  · intro v y
    have hd := C.repData_two fs ⟨v, y⟩
    refine ⟨C.repL fs v y, ⟨_, by simp, _, hd⟩, fun l hl => ?_, fun k => ?_, fun k hk => ?_,
      (fs.realize_surjective v _).choose_spec⟩
    · -- REPAIR OF STUB DECOMPOSITION (Dec 9): the tag is the chosen label (3347)
      obtain ⟨y', hy', c, hc⟩ := hl
      have e := C.occ_inj (show C.occ ⟨v, y⟩ = C.occ ⟨v, y'⟩ by simpa using hy')
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      subst e
      rw [hd] at hc
      exact (congrArg Sigma.fst (Option.some.inj hc)).symm
    · change C.coordF fs 2 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_left k.isLt
    · change C.coordF fs 2 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_right (not_lt.2 hk)
  · intro v
    exact LS83.lsClosed_lsStrCh _
  · intro v n fn xs
    change C.occ _ = C.funMapF fs (Fn.wit v fn) (fun i => C.occ ⟨v, xs i⟩)
    have h : C.AtV v (fun i => C.occ ⟨v, xs i⟩) := ⟨xs, rfl⟩
    rw [funMapF, dite_eq_left h, ← C.occ_v_inj h.choose_spec]
  · intro i v y
    change C.retF v ![C.ix i, C.occ ⟨v, y⟩] = _
    have hh : ∃ p : C.AR.index × C.V v, ![C.ix i, C.occ ⟨v, y⟩] = ![C.ix p.1, C.occ ⟨v, p.2⟩] :=
      ⟨(i, y), rfl⟩
    rw [retF, dite_eq_left hh]
    have e1 : hh.choose.1 = i := (C.ix_inj (by simpa using congrFun hh.choose_spec 0)).symm
    have e2 : hh.choose.2 = y := by
      have := C.occ_inj (show C.occ ⟨v, y⟩ = C.occ ⟨v, hh.choose.2⟩ by
        simpa using congrFun hh.choose_spec 1)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
      exact this.symm
    rw [e1, e2]
  · change C.relMapF fs Rel.isRet ![x] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]
  · change C.funMapF fs (Fn.markC j.val) _ = _
    rw [funMapF, dite_eq_left j.isLt]
  · change C.relMapF fs (Rel.vtx v) ![x] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]

open Classical in
/-- REPAIR OF STUB DECOMPOSITION (Dec 9): the fixed data of `X` and `Y` agree in the expanded sample
(`DDEval`; Definition 5.2(2), aec.tex 2103; aec.tex 4072), from the agreement in the sample. -/
theorem ddEval_str (hdd : ∀ j : ft.ι, C.Sm.M.incl.onVertex (ft.vtx j)
      (C.Sm.eJ (ft.vtx j) (fs.realize _ (ft.term j))) = C.Sm.eZ (ft.vtx j)
        (fs.realize _ (ft.term j))) :
    @SampleLangData83G.DDEval _ _ W P R (data P R fs ft) C.Car (C.str fs) := by
  intro j
  change C.evalF fs 0 _ _ _ = C.evalF fs 1 _ _ _
  have h0 : ∃ p : {pos : Fin (fs.arity (ft.vtx j) (ft.lab0 j)) → C.Sm.J.α // StrictMono pos},
      (fun a => (Fin.cast (ft.arity0 j) a).elim0 : _ → C.Car) = C.cJ ∘ p.val :=
    ⟨⟨fun a => (Fin.cast (ft.arity0 j) a).elim0, fun a => (Fin.cast (ft.arity0 j) a).elim0⟩,
      funext fun a => (Fin.cast (ft.arity0 j) a).elim0⟩
  have h1 : ∃ p : {pos : Fin (fs.arity (ft.vtx j) (ft.lab0 j)) → C.Sm.Z.α // StrictMono pos},
      (fun a => (Fin.cast (ft.arity0 j) a).elim0 : _ → C.Car) = C.cZ ∘ p.val :=
    ⟨⟨fun a => (Fin.cast (ft.arity0 j) a).elim0, fun a => (Fin.cast (ft.arity0 j) a).elim0⟩,
      funext fun a => (Fin.cast (ft.arity0 j) a).elim0⟩
  unfold evalF
  rw [ite_eq_left rfl, dite_eq_left h0, ite_eq_right (by decide), dite_eq_left h1]
  change C.occ
    ⟨_, C.Sm.M.incl.onVertex _ (C.Sm.eJ _ (fs.realize _ ⟨_, h0.choose.val, h0.choose.property⟩))⟩ =
    C.occ ⟨_, C.Sm.eZ _ (fs.realize _ ⟨_, h1.choose.val, h1.choose.property⟩)⟩
  rw [ft.eq_term j ⟨_, h0.choose.val, h0.choose.property⟩ rfl, ft.eq_term j ⟨_, h1.choose.val,
    h1.choose.property⟩ rfl,
    hdd j]

end Ctx
end SampleExp83

open Classical in
/-- **The fixed expansion of the samples, any scheme** (proof of Lemma 8.3, aec.tex 3346-3358):
"Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the
mark. ... Include a sort of retraction indices and an evaluation function for a family r_i: Y → X
from Corollary 6.16. ... Finally include finitary LS witness functions for the underlying
K-vertices. ... This is one fixed set-sized finitary expansion." From high samples (the output of
`infra_83_samples_high_general`) to the language bundle `SampleLang83G`.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the expansion half of
`infra_83_samples_language_general`.
interpretation (proof): the admissible structures are exactly the expanded samples
(`SampleLangData83G.Expands`); at a demand κ the sample is taken at saturation κ' = max κ ℵ₀ and
expanded on "occurrences of Y + Z + (J + W) + retraction indices + κ' saturation points"; the
distinguished sequence is indexed by `Z` with slot 0 the chart `Z` and slot 1 (`retSlot`) distinct
retraction indices through `#Z = μ = #index` (3361 "a long ordinal-indexed sequence bundling an
increasing sequence in each order sort and a sequence of distinct retraction indices"). -/
theorem infra_83_sample_expansion_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (ft : FixedTerms fs) (hN : DDFixedAt DD N ft)
    (hS : ∀ κ θ : Cardinal.{u}, ℵ₀ ≤ κ → ∃ μ ∈ R, θ ≤ μ ∧ κ < μ ∧ ∃ Sm : Sample83G W P μ,
      OrderSat83.OrderSaturated κ Sm.J.α ∧ OrderSat83.OrderSaturated κ Sm.Z.α ∧
      OrderSat83.OrderSaturated κ Sm.Wo.α ∧
      Nonempty (ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl) ∧
      (∀ j : ft.ι, Sm.M.incl.onVertex (ft.vtx j) (Sm.eJ (ft.vtx j) (fs.realize _ (ft.term j))) =
        Sm.eZ (ft.vtx j) (fs.realize _ (ft.term j))) ∧
      Sm.PresBy N) :
    ∃ SL : SampleLang83G W P R, DDFixedAt DD SL.pres SL.ft := by
  classical
  refine ⟨SampleLang83G.mk (SampleExp83.data P R fs ft)
    (fun M _ =>
      (∃ μ ∈ R, ∃ Sm : Sample83G W P μ,
        (SampleExp83.data P R fs ft).ExpandsBy M μ Sm ∧ Sm.PresBy N) ∧
      (SampleExp83.data P R fs ft).DDEval M)
    (fun κ => ?_)
    (fun _ _ h => by
      obtain ⟨μ, hμ, Sm, hBy, -⟩ := h.1
      exact ⟨μ, hμ, Sm, hBy⟩)
    N (fun _ _ h => h.2)
    (fun DD' hSL harr' M _ hAdm =>
      infra_83_sample_dd_host_general (SampleExp83.data P R fs ft) N harr' hSL (M := M) hAdm.1), hN⟩
  obtain ⟨μ, hμR, -, hκμ, Sm, sJ, sZ, sW, ⟨AR⟩, hdd, hPres⟩ :=
    hS (max κ ℵ₀) 0 (le_max_right _ _)
  let C : SampleExp83.Ctx W P := ⟨μ, Sm, AR, max κ ℵ₀⟩
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): the distinguished sequence is indexed by the initial
  -- ordinal of `μ`, increasing in each chart (slots `zSlot = 0`, `jSlot = 2`, `wSlot = 3`) through
  -- the padding of `Z`, `J`, `W` (3343 "Padding means that the order has a well-ordered subset of
  -- its
  -- own cardinality"), with distinct retraction indices in slot `retSlot = 1` (3361)
  obtain ⟨fz⟩ := SampleExp83.padEmb Sm.padZ Sm.cardZ
  obtain ⟨fj⟩ := SampleExp83.padEmb Sm.padJ Sm.cardJ
  obtain ⟨fw⟩ := SampleExp83.padEmb Sm.padW Sm.cardW
  have hα : #(μ.ord.ToType) = μ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.1 (hα.trans (Sm.level.symm.trans AR.index_card.symm))
  let _ := C.str fs
  refine ⟨μ.ord.ToType, inferInstance, inferInstance, C.Car, C.str fs,
    ⟨⟨μ, hμR, Sm, C.expands_str R fs sJ sZ sW, hPres⟩, C.ddEval_str R fs hdd⟩, ?_, ?_,
    fun a => ![C.cZ (fz a), C.ix (e a), C.cJ (fj a), C.cL (toLex (Sum.inr (fw a)))],
    fun i => ?_, fun a i => ?_, fun a b hab i => ?_⟩
  · rw [hα]; exact (le_max_left _ _).trans hκμ.le
  · rw [C.sat_eq (ft := ft) R fs]; exact le_max_left _ _
  · fin_cases i
    · exact C.cZ_inj.comp fz.injective
    · exact C.ix_inj.comp e.injective
    · exact C.cJ_inj.comp fj.injective
    · exact (C.cL_inj.comp (toLex.injective.comp Sum.inr_injective)).comp fw.injective
  · have hJW : ∀ w j, C.cL (toLex (Sum.inr w)) ≠ C.cJ j := fun w j h =>
      Sum.inr_ne_inl (toLex.injective (C.cL_inj h))
    refine ((SampleExp83.data P R fs ft).realize_slotθ (M := C.Car) i _).2 ?_
    fin_cases i
    · exact ⟨by simp, fun _ => show C.inChart 1 _ from by simp [SampleExp83.Ctx.inChart], by simp,
        by simp⟩
    · exact ⟨by simp, by simp, by simp, fun _ => show _ ∈ Set.range C.ix from ⟨_, rfl⟩⟩
    · exact ⟨fun _ => show C.inChart 0 _ from by simp [SampleExp83.Ctx.inChart], by simp, by simp,
        by simp⟩
    · refine ⟨by simp, by simp, fun _ => ⟨show C.inChart 2 _ from by simp [SampleExp83.Ctx.inChart],
        show ¬ C.inChart 0 _ from by
          simp only [SampleExp83.Ctx.inChart, ite_true]; exact fun ⟨j, hj⟩ => hJW _ j hj.symm⟩,
        by simp⟩
  · refine ((SampleExp83.data P R fs ft).realize_slotρ (M := C.Car) i _ _).2 ?_
    fin_cases i
    · exact ⟨by simp, fun _ => show C.ltC 1 _ _ from by
        simp only [SampleExp83.Ctx.ltC]; exact ⟨_, _, rfl, rfl, fz.strictMono hab⟩, by simp⟩
    · exact ⟨by simp, by simp, by simp⟩
    · exact ⟨fun _ => show C.ltC 0 _ _ from by
        simp only [SampleExp83.Ctx.ltC]; exact ⟨_, _, rfl, rfl, fj.strictMono hab⟩, by simp,
          by simp⟩
    · exact ⟨by simp, by simp, fun _ => show C.ltC 2 _ _ from by
        simp only [SampleExp83.Ctx.ltC]
        exact ⟨_, _, rfl, rfl, Sum.Lex.inr_lt_inr_iff.2 (fw.strictMono hab)⟩⟩

end
end AEC
