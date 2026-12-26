/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Semantics

/-!
# Many-sorted signatures encoded in one sort

Lean Pool's geometric logic, like Mathlib's `FirstOrder.Language`, is one-sorted. A many-sorted
signature `S` is encoded in one sort by the language `S.language`: the same function and
relation symbols, plus a unary predicate `is s` for each sort `s`. The theory `S.typing` says
that every element has exactly one sort, that function and relation symbols respect the sorts,
and that a function symbol applied to ill-sorted arguments returns its first argument.

## Main results

* `ManySorted.Structure.Enc`, `ManySorted.isSetModel_enc`: a many-sorted structure `M` gives a
  set-model `Σ s, M.carrier s` of `S.typing`;
* `ManySorted.decode`: a set-model `A` of `S.typing` gives a many-sorted structure, whose sort
  `s` is the subtype of the elements of `A` of sort `s`;
* `ManySorted.decodeEncIso`: decoding the encoding of `M` gives back `M`, up to isomorphism;
* `ManySorted.encDecodeEquiv`: encoding the decoding of `A` gives back `A`, up to isomorphism of
  `S.language`-structures;
* `ManySorted.homEncEquiv`: the homomorphisms of many-sorted structures are those of their
  encodings; `ManySorted.decodeHom`: a homomorphism of set-models of `S.typing` restricts to
  each sort.

So the set-models of `S.typing` are the many-sorted structures of `S`. Many-sorted formulas are
not defined here: a many-sorted geometric theory is to be written directly in `S.language`, with
its variables and quantifiers restricted by the predicates `is s`, and added to `S.typing`.
-/

@[expose] public section

universe u v v'

namespace LeanPool.ClassifyingTopoi

namespace ManySorted

open FirstOrder FirstOrder.Language

/-- A many-sorted signature: sorts, function symbols with a list of argument sorts and a value
sort, and relation symbols with a list of argument sorts. -/
structure Signature where
  /-- The sorts. -/
  sort : Type u
  /-- The function symbols with `n` arguments of sorts `dom` and values of sort `cod`. -/
  func : (n : ℕ) → (Fin n → sort) → sort → Type u
  /-- The relation symbols with `n` arguments of sorts `dom`. -/
  rel : (n : ℕ) → (Fin n → sort) → Type u

variable {S : Signature.{u}}

/-- A structure of a many-sorted signature: a type for each sort, and the interpretations of
the symbols. -/
structure Structure (S : Signature.{u}) where
  /-- The elements of each sort. -/
  carrier : S.sort → Type v
  /-- The interpretation of the function symbols. -/
  funMap : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort},
    S.func n dom cod → ((i : Fin n) → carrier (dom i)) → carrier cod
  /-- The interpretation of the relation symbols. -/
  relMap : ∀ {n : ℕ} {dom : Fin n → S.sort}, S.rel n dom → ((i : Fin n) → carrier (dom i)) → Prop

/-- A homomorphism of many-sorted structures: a map for each sort, commuting with the function
symbols and preserving the relation symbols. -/
structure Structure.Hom (M : Structure.{u, v} S) (N : Structure.{u, v'} S) where
  /-- The map on each sort. -/
  toFun : (s : S.sort) → M.carrier s → N.carrier s
  /-- It commutes with the function symbols. -/
  map_fun : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (y : (i : Fin n) → M.carrier (dom i)),
    toFun cod (M.funMap f y) = N.funMap f fun i => toFun (dom i) (y i)
  /-- It respects the relation symbols. -/
  map_rel : ∀ {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom)
    (y : (i : Fin n) → M.carrier (dom i)),
    M.relMap R y → N.relMap R fun i => toFun (dom i) (y i)

/-- An isomorphism of many-sorted structures: a bijection for each sort, commuting with the
function symbols and reflecting and preserving the relation symbols. -/
structure Structure.Iso (M : Structure.{u, v} S) (N : Structure.{u, v'} S) where
  /-- The bijection on each sort. -/
  toEquiv : (s : S.sort) → M.carrier s ≃ N.carrier s
  /-- It commutes with the function symbols. -/
  map_fun : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (y : (i : Fin n) → M.carrier (dom i)),
    toEquiv cod (M.funMap f y) = N.funMap f fun i => toEquiv (dom i) (y i)
  /-- It respects the relation symbols. -/
  map_rel : ∀ {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom)
    (y : (i : Fin n) → M.carrier (dom i)),
    N.relMap R (fun i => toEquiv (dom i) (y i)) ↔ M.relMap R y

/-! ## The one-sorted language -/

/-- The function symbols of the encoding: those of `S`, with their sorts. -/
inductive EncFunc (S : Signature.{u}) : ℕ → Type u
  /-- A function symbol of `S`. -/
  | mk {n : ℕ} (dom : Fin n → S.sort) (cod : S.sort) (f : S.func n dom cod) : EncFunc S n

/-- The relation symbols of the encoding: a sort predicate for each sort, and those of `S`. -/
inductive EncRel (S : Signature.{u}) : ℕ → Type u
  /-- Being of sort `s`. -/
  | is (s : S.sort) : EncRel S 1
  /-- A relation symbol of `S`. -/
  | rel {n : ℕ} (dom : Fin n → S.sort) (R : S.rel n dom) : EncRel S n

/-- The one-sorted language of a many-sorted signature. -/
def Signature.language (S : Signature.{u}) : FirstOrder.Language.{u, u} := ⟨EncFunc S, EncRel S⟩

/-- Rewrites an element along an equality of sorts. -/
def castSort (C : S.sort → Type v) {s t : S.sort} (h : s = t) (a : C s) : C t := h ▸ a

@[simp]
theorem castSort_rfl (C : S.sort → Type v) {s : S.sort} (a : C s) : castSort C rfl a = a := rfl

/-- An element of a disjoint union, along an equality of its sort. -/
theorem mk_castSort (C : S.sort → Type v) {s : S.sort} (p : Σ s, C s) (h : p.1 = s) :
    (⟨s, castSort C h p.2⟩ : Σ s, C s) = p := by
  subst h; rfl

theorem castSort_map {C : S.sort → Type v} {D : S.sort → Type v'} (g : (s : S.sort) → C s → D s)
    {s t : S.sort} (h : s = t) (a : C s) : castSort D h (g s a) = g t (castSort C h a) := by
  subst h; rfl

/-! ## The encoding of a structure -/

namespace Structure

variable (M : Structure.{u, v} S)

/-- The one-sorted carrier of a many-sorted structure: the disjoint union of its sorts. -/
abbrev Enc : Type (max u v) := Σ s, M.carrier s

/-- The arguments of a function or relation symbol, read off well-sorted elements. -/
def args {n : ℕ} {dom : Fin n → S.sort} (x : Fin n → M.Enc) (h : ∀ i, (x i).1 = dom i) :
    (i : Fin n) → M.carrier (dom i) :=
  fun i => castSort M.carrier (h i) (x i).2

@[simp]
theorem args_mk {n : ℕ} {dom : Fin n → S.sort} (y : (i : Fin n) → M.carrier (dom i))
    (h : ∀ i, ((⟨dom i, y i⟩ : M.Enc)).1 = dom i) :
    M.args (fun i => ⟨dom i, y i⟩) h = y := rfl

open Classical in
/-- The interpretation of the function symbols in the encoding: that of `M` on well-sorted
arguments, the first argument otherwise. -/
noncomputable def encFunMap : {n : ℕ} → EncFunc S n → (Fin n → M.Enc) → M.Enc
  | _, .mk dom cod f, x =>
    if h : ∀ i, (x i).1 = dom i then ⟨cod, M.funMap f (M.args x h)⟩
    else x ⟨0, (not_forall.1 h).choose.pos⟩

/-- The interpretation of the relation symbols in the encoding. -/
def encRelMap : {n : ℕ} → EncRel S n → (Fin n → M.Enc) → Prop
  | _, .is s, x => (x 0).1 = s
  | _, .rel dom R, x => ∃ h : ∀ i, (x i).1 = dom i, M.relMap R (M.args x h)

noncomputable instance : S.language.Structure M.Enc where
  funMap := M.encFunMap
  RelMap := M.encRelMap

variable {M}

/-- Well-sorted elements are given by their arguments. -/
theorem mk_args {n : ℕ} {dom : Fin n → S.sort} (x : Fin n → M.Enc) (h : ∀ i, (x i).1 = dom i) :
    (fun i => (⟨dom i, M.args x h i⟩ : M.Enc)) = x :=
  funext fun i => mk_castSort M.carrier (x i) (h i)

theorem encFunMap_args {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (x : Fin n → M.Enc) (h : ∀ i, (x i).1 = dom i) :
    M.encFunMap (.mk dom cod f) x = ⟨cod, M.funMap f (M.args x h)⟩ := by
  rw [encFunMap, dite_eq_left h]

theorem encFunMap_mk {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (y : (i : Fin n) → M.carrier (dom i)) :
    M.encFunMap (.mk dom cod f) (fun i => ⟨dom i, y i⟩) = ⟨cod, M.funMap f y⟩ :=
  encFunMap_args f _ fun _ => rfl

theorem encFunMap_junk {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (x : Fin n → M.Enc) (i : Fin n) (h : (x i).1 ≠ dom i) :
    M.encFunMap (.mk dom cod f) x = x ⟨0, i.pos⟩ := by
  rw [encFunMap, dite_eq_right fun h' => h (h' i)]

theorem encRelMap_mk {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom)
    (y : (i : Fin n) → M.carrier (dom i)) :
    M.encRelMap (.rel dom R) (fun i => ⟨dom i, y i⟩) ↔ M.relMap R y :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => rfl, h⟩⟩

end Structure

/-! ## The typing theory -/

/-- The atomic formula "`t` has sort `s`". -/
def isF {k : ℕ} (s : S.sort) (t : S.language.Term (Fin k)) : GeometricFormula.{u} S.language k :=
  .rel (EncRel.is s : S.language.Relations 1) fun _ => t

/-- The conjunction of a finite family of formulas. -/
def bigAnd {L : FirstOrder.Language.{u, u}} {k : ℕ} :
    {n : ℕ} → (Fin n → GeometricFormula.{u} L k) → GeometricFormula.{u} L k
  | 0, _ => .top
  | _ + 1, φ => .and (φ 0) (bigAnd fun i => φ i.succ)

theorem realize_bigAnd {L : FirstOrder.Language.{u, u}} {A : Type v} [L.Structure A] {k : ℕ} :
    {n : ℕ} → (φ : Fin n → GeometricFormula.{u} L k) → (x : Fin k → A) →
      ((bigAnd φ).Realize x ↔ ∀ i, (φ i).Realize x)
  | 0, _, _ => by simp [bigAnd, GeometricFormula.Realize]
  | _ + 1, φ, x => by
    rw [Fin.forall_fin_succ, ← realize_bigAnd (fun i => φ i.succ) x]
    rfl

/-- "The variables have the sorts `dom`". -/
def typed {n : ℕ} (dom : Fin n → S.sort) : GeometricFormula.{u} S.language n :=
  bigAnd fun i => isF (dom i) (.var i)

/-- The function symbol `f` applied to the variables. -/
def app {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod) :
    S.language.Term (Fin n) :=
  .func (EncFunc.mk dom cod f : S.language.Functions n) fun i => .var i

/-- The axioms of the typing theory. -/
inductive Ax (S : Signature.{u}) : Type u
  /-- Every element has a sort. -/
  | exh
  /-- No element has two different sorts. -/
  | disj (s t : S.sort) (h : s ≠ t)
  /-- A function symbol maps well-sorted arguments to its value sort. -/
  | func {n : ℕ} (dom : Fin n → S.sort) (cod : S.sort) (f : S.func n dom cod)
  /-- A function symbol with an ill-sorted argument returns its first argument. -/
  | junk {n : ℕ} (dom : Fin n → S.sort) (cod : S.sort) (f : S.func n dom cod) (i : Fin n)
      (s : S.sort) (h : s ≠ dom i)
  /-- A relation symbol holds only of well-sorted arguments. -/
  | rel {n : ℕ} (dom : Fin n → S.sort) (R : S.rel n dom)

/-- The sequent of an axiom of the typing theory. -/
def Ax.sequent : Ax S → Sequent.{u} S.language
  | .exh => ⟨1, .top, .iSup fun s : S.sort => isF s (.var 0)⟩
  | .disj s t _ => ⟨1, .and (isF s (.var 0)) (isF t (.var 0)), .bot⟩
  | .func (n := n) dom cod f => ⟨n, typed dom, isF cod (app f)⟩
  | .junk (n := n) _ _ f i s _ => ⟨n, isF s (.var i), .equal (app f) (.var ⟨0, i.pos⟩)⟩
  | .rel (n := n) dom R => ⟨n, .rel (EncRel.rel dom R : S.language.Relations n) fun i => .var i,
      typed dom⟩

/-- The typing theory of a many-sorted signature. -/
def Signature.typing (S : Signature.{u}) : GeometricTheory.{u} S.language :=
  Set.range (Ax.sequent (S := S))

section Realize

variable {A : Type v} [S.language.Structure A]

/-- An element has sort `s`. -/
def HasSort (s : S.sort) (a : A) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := S.language) (EncRel.is s) fun _ : Fin 1 => a

@[simp]
theorem realize_isF {k : ℕ} (s : S.sort) (t : S.language.Term (Fin k)) (x : Fin k → A) :
    (isF s t).Realize x ↔ HasSort s (t.realize x) := Iff.rfl

theorem realize_typed {n : ℕ} (dom : Fin n → S.sort) (x : Fin n → A) :
    (typed dom).Realize x ↔ ∀ i, HasSort (dom i) (x i) :=
  realize_bigAnd _ x

end Realize

/-- The encoding of a many-sorted structure is a set-model of the typing theory. -/
theorem isSetModel_enc (M : Structure.{u, v} S) : S.typing.IsSetModel M.Enc := by
  rintro _ ⟨a, rfl⟩
  cases a with
  | exh => exact fun x _ => ⟨(x (0 : Fin 1)).1, rfl⟩
  | disj s t hst => exact fun x hx => (hst (hx.1.symm.trans hx.2)).elim
  | func dom cod f =>
    intro x hx
    have h : ∀ i, (x i).1 = dom i := (realize_typed dom x).1 hx
    exact congrArg Sigma.fst (Structure.encFunMap_args f x h)
  | junk dom cod f i s hs =>
    intro x hx
    exact Structure.encFunMap_junk f x i fun h => hs ((show (x i).1 = s from hx).symm.trans h)
  | rel dom R =>
    rintro x ⟨h, -⟩
    exact (realize_typed dom x).2 fun i => h i

/-! ## The many-sorted structure of a set-model of the typing theory -/

section Decode

variable {A : Type v} [S.language.Structure A]

/-- The value of a function symbol of `S` in a one-sorted structure. -/
def mapF {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod) (x : Fin n → A) : A :=
  FirstOrder.Language.Structure.funMap (L := S.language) (EncFunc.mk dom cod f) x

/-- The truth value of a relation symbol of `S` in a one-sorted structure. -/
def mapR {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom) (x : Fin n → A) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := S.language) (EncRel.rel dom R) x

variable (hA : S.typing.IsSetModel A)

include hA

theorem exists_hasSort (a : A) : ∃ s : S.sort, HasSort s a :=
  hA _ ⟨.exh, rfl⟩ (fun _ => a) trivial

theorem HasSort.unique {a : A} {s t : S.sort} (hs : HasSort s a) (ht : HasSort t a) : s = t := by
  by_contra h
  exact GeometricFormula.realize_bot _ (hA _ ⟨.disj s t h, rfl⟩ (fun _ => a) ⟨hs, ht⟩)

theorem hasSort_mapF {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (x : Fin n → A) (hx : ∀ i, HasSort (dom i) (x i)) : HasSort cod (mapF f x) :=
  hA _ ⟨.func dom cod f, rfl⟩ x ((realize_typed dom x).2 hx)

theorem mapF_junk {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (x : Fin n → A) (i : Fin n) {s : S.sort} (hs : s ≠ dom i) (hx : HasSort s (x i)) :
    mapF f x = x ⟨0, i.pos⟩ :=
  hA _ ⟨.junk dom cod f i s hs, rfl⟩ x hx

theorem hasSort_of_mapR {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom) (x : Fin n → A)
    (h : mapR R x) (i : Fin n) : HasSort (dom i) (x i) :=
  (realize_typed dom x).1 (hA _ ⟨.rel dom R, rfl⟩ x h) i

/-- The many-sorted structure of a set-model of the typing theory: each sort is the subtype of
the elements of that sort. -/
def decode : Structure.{u, v} S where
  carrier s := {a : A // HasSort s a}
  funMap f y := ⟨mapF f fun i => (y i).val, hasSort_mapF hA f _ fun i => (y i).property⟩
  relMap R y := mapR R fun i => (y i).val

/-- The sort of an element. -/
noncomputable def sortOf (a : A) : S.sort := (exists_hasSort hA a).choose

theorem hasSort_sortOf (a : A) : HasSort (sortOf hA a) a := (exists_hasSort hA a).choose_spec

/-- An element of a set-model, seen in the encoding of its many-sorted structure. -/
noncomputable def toEnc (a : A) : (decode hA).Enc := ⟨sortOf hA a, a, hasSort_sortOf hA a⟩

theorem toEnc_eq {a : A} {s : S.sort} (h : HasSort s a) : toEnc hA a = ⟨s, a, h⟩ := by
  obtain rfl := (hasSort_sortOf hA a).unique hA h
  rfl

theorem toEnc_comp {n : ℕ} {dom : Fin n → S.sort} (x : Fin n → A)
    (h : ∀ i, HasSort (dom i) (x i)) :
    toEnc hA ∘ x = fun i => (⟨dom i, x i, h i⟩ : (decode hA).Enc) :=
  funext fun i => toEnc_eq hA (h i)

theorem sortOf_eq_iff {a : A} {s : S.sort} : sortOf hA a = s ↔ HasSort s a :=
  ⟨fun h => h ▸ hasSort_sortOf hA a, (hasSort_sortOf hA a).unique hA⟩

/-- Encoding the many-sorted structure of a set-model of the typing theory gives back the
set-model. -/
noncomputable def encDecodeEquiv : A ≃[S.language] (decode hA).Enc where
  toFun := toEnc hA
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := toEnc_eq hA p.2.property
  map_fun' := by
    rintro n ⟨dom, cod, f⟩ x
    change toEnc hA (mapF f x) = (decode hA).encFunMap (.mk dom cod f) (toEnc hA ∘ x)
    by_cases h : ∀ i, HasSort (dom i) (x i)
    · rw [toEnc_comp hA x h]
      exact (toEnc_eq hA (hasSort_mapF hA f x h)).trans
        (Structure.encFunMap_mk (M := decode hA) f fun i => ⟨x i, h i⟩).symm
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have hne : sortOf hA (x i) ≠ dom i := fun e => hi ((sortOf_eq_iff hA).1 e)
      rw [mapF_junk hA f x i hne (hasSort_sortOf hA (x i)),
        Structure.encFunMap_junk f (toEnc hA ∘ x) i hne]
      rfl
  map_rel' := by
    rintro n (s | ⟨dom, R⟩) x
    · have hx : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
      rw [hx]
      exact sortOf_eq_iff hA
    · change (decode hA).encRelMap (.rel dom R) (toEnc hA ∘ x) ↔ mapR R x
      by_cases h : ∀ i, HasSort (dom i) (x i)
      · rw [toEnc_comp hA x h]
        exact Structure.encRelMap_mk (M := decode hA) R fun i => ⟨x i, h i⟩
      · exact ⟨fun ⟨h', _⟩ => (h fun i => (sortOf_eq_iff hA).1 (h' i)).elim,
          fun h' => (h (hasSort_of_mapR hA R x h')).elim⟩

/-- A homomorphism of set-models of the typing theory restricts to each sort. -/
def decodeHom {B : Type v'} [S.language.Structure B] (hB : S.typing.IsSetModel B)
    (g : A →[S.language] B) : (decode hA).Hom (decode hB) where
  toFun s a := ⟨g a.val, g.map_rel (EncRel.is s : S.language.Relations 1) _ a.property⟩
  map_fun {_ dom cod} f _ :=
    Subtype.ext (g.map_fun (EncFunc.mk dom cod f : S.language.Functions _) _)
  map_rel {_ dom} R _ h := g.map_rel (EncRel.rel dom R : S.language.Relations _) _ h

end Decode

/-- Decoding the encoding of a many-sorted structure gives back the structure. -/
noncomputable def decodeEncIso (M : Structure.{u, v} S) : M.Iso (decode (isSetModel_enc M)) where
  toEquiv s :=
    { toFun a := ⟨⟨s, a⟩, rfl⟩
      invFun p := castSort M.carrier p.property p.val.2
      left_inv _ := rfl
      right_inv p := Subtype.ext (mk_castSort M.carrier p.val p.property) }
  map_fun f y := Subtype.ext (Structure.encFunMap_mk f y).symm
  map_rel R y := Structure.encRelMap_mk R y

/-! ## Homomorphisms -/

section Hom

variable {M : Structure.{u, v} S} {N : Structure.{u, v'} S}

@[ext]
theorem Structure.Hom.ext {φ ψ : M.Hom N} (h : ∀ s a, φ.toFun s a = ψ.toFun s a) : φ = ψ := by
  cases φ
  cases ψ
  congr
  exact funext fun s => funext (h s)

/-- The homomorphism of the encodings of a homomorphism of many-sorted structures. -/
def Structure.Hom.enc (φ : M.Hom N) : M.Enc →[S.language] N.Enc where
  toFun p := ⟨p.1, φ.toFun p.1 p.2⟩
  map_fun' := by
    rintro n ⟨dom, cod, f⟩ x
    by_cases h : ∀ i, (x i).1 = dom i
    · obtain ⟨y, rfl⟩ : ∃ y : (i : Fin n) → M.carrier (dom i), (fun i => ⟨dom i, y i⟩) = x :=
        ⟨_, Structure.mk_args x h⟩
      exact (congrArg (fun p : M.Enc => (⟨p.1, φ.toFun p.1 p.2⟩ : N.Enc))
        (Structure.encFunMap_mk f y)).trans ((congrArg (Sigma.mk cod) (φ.map_fun f y)).trans
          (Structure.encFunMap_mk f fun i => φ.toFun (dom i) (y i)).symm)
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have hM := Structure.encFunMap_junk f x i hi
      have hN := Structure.encFunMap_junk (M := N) f
        (fun j => ⟨(x j).1, φ.toFun (x j).1 (x j).2⟩) i hi
      exact (congrArg (fun p : M.Enc => (⟨p.1, φ.toFun p.1 p.2⟩ : N.Enc)) hM).trans hN.symm
  map_rel' := by
    rintro n (s | ⟨dom, R⟩) x hx
    · exact hx
    · obtain ⟨h, hR⟩ := hx
      obtain ⟨y, rfl⟩ : ∃ y : (i : Fin n) → M.carrier (dom i), (fun i => ⟨dom i, y i⟩) = x :=
        ⟨_, Structure.mk_args x h⟩
      exact (Structure.encRelMap_mk (M := N) R fun i => φ.toFun (dom i) (y i)).2
        (φ.map_rel R y hR)

/-- A homomorphism of encodings preserves the sorts. -/
theorem fst_hom (g : M.Enc →[S.language] N.Enc) (p : M.Enc) : (g p).1 = p.1 :=
  g.map_rel (EncRel.is p.1 : S.language.Relations 1) (fun _ => p) rfl

/-- The homomorphisms of many-sorted structures are those of their encodings. -/
def homEncEquiv : M.Hom N ≃ (M.Enc →[S.language] N.Enc) :=
  let sortedImage (g : M.Enc →[S.language] N.Enc) (p : M.Enc) : N.carrier p.1 :=
    castSort N.carrier (fst_hom g p) (g p).2
  have reencode (g : M.Enc →[S.language] N.Enc) (p : M.Enc) :
      (⟨p.1, sortedImage g p⟩ : N.Enc) = g p :=
    mk_castSort N.carrier (g p) (fst_hom g p)
  { toFun := Structure.Hom.enc
    invFun g :=
      { toFun s a := sortedImage g ⟨s, a⟩
        map_fun {n dom cod} f y := by
          have h := g.map_fun (EncFunc.mk dom cod f : S.language.Functions n)
            fun i => (⟨dom i, y i⟩ : M.Enc)
          change g (M.encFunMap (.mk dom cod f) _) =
            N.encFunMap (.mk dom cod f) (fun i => g ⟨dom i, y i⟩) at h
          rw [Structure.encFunMap_mk, funext fun i => (reencode g ⟨dom i, y i⟩).symm,
            Structure.encFunMap_mk] at h
          exact eq_of_heq (Sigma.mk.inj ((reencode g ⟨cod, M.funMap f y⟩).trans h)).2
        map_rel {n dom} R y hR := by
          have h : N.encRelMap (.rel dom R) (fun i => g ⟨dom i, y i⟩) :=
            g.map_rel (EncRel.rel dom R : S.language.Relations n)
              (fun i => (⟨dom i, y i⟩ : M.Enc)) ((Structure.encRelMap_mk R y).2 hR)
          rw [funext fun i => (reencode g ⟨dom i, y i⟩).symm] at h
          exact (Structure.encRelMap_mk R _).1 h }
    left_inv _ := rfl
    right_inv g := FirstOrder.Language.Hom.ext (reencode g) }

end Hom

end ManySorted

end LeanPool.ClassifyingTopoi
