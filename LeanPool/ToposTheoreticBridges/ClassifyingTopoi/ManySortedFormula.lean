/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.ManySorted

/-!
# Many-sorted geometric theories

Terms, geometric formulas and theories over a many-sorted signature `S`, in contexts of sorted
variables, and their translation to the one-sorted language `S.language` of the encoding. The
translation restricts the variables and the quantifiers by the sort predicates `is s`.

## Main results

* `ManySorted.Formula.realize_enc`: a formula holds in a many-sorted structure `M` exactly when
  its translation holds in the encoding `M.Enc`;
* `ManySorted.Theory.isSetModel_enc_iff`: `M` is a model of a many-sorted theory `T` exactly when
  `M.Enc` is a set-model of `T.enc`, the typing theory with the translated axioms of `T`;
* `ManySorted.Theory.isSetModel_iff_decode`: the set-models of `T.enc` are the set-models of the
  typing theory whose many-sorted structure is a model of `T`.

## Implementation notes

A context of `n` variables is a function `σ : Fin n → S.sort`. Existential quantification binds
the last variable of a context `σ : Fin (n + 1) → S.sort` and gives a formula in the context
`fun i => σ i.castSucc`, so no context is built by appending a sort and no type has to be rewritten
along an equality of sorts.
-/

@[expose] public section

universe u v

namespace LeanPool.ClassifyingTopoi

namespace ManySorted

open FirstOrder FirstOrder.Language

variable {S : Signature.{u}}

/-! ## Syntax -/

/-- The terms of each sort in the context `σ`. -/
inductive Term {n : ℕ} (σ : Fin n → S.sort) : S.sort → Type u
  /-- A variable. -/
  | var (i : Fin n) : Term σ (σ i)
  /-- A function symbol applied to terms. -/
  | func {k : ℕ} {dom : Fin k → S.sort} {cod : S.sort} (f : S.func k dom cod)
      (ts : (j : Fin k) → Term σ (dom j)) : Term σ cod

/-- The geometric formulas over `S` in a context of sorted variables. -/
inductive Formula (S : Signature.{u}) : {n : ℕ} → (Fin n → S.sort) → Type (u + 1)
  /-- The true formula. -/
  | top {n : ℕ} {σ : Fin n → S.sort} : Formula S σ
  /-- Binary conjunction. -/
  | and {n : ℕ} {σ : Fin n → S.sort} (φ ψ : Formula S σ) : Formula S σ
  /-- Disjunction of a family. -/
  | iSup {n : ℕ} {σ : Fin n → S.sort} {ι : Type u} (φ : ι → Formula S σ) : Formula S σ
  /-- Equality of two terms of the same sort. -/
  | equal {n : ℕ} {σ : Fin n → S.sort} {s : S.sort} (t₁ t₂ : Term σ s) : Formula S σ
  /-- A relation symbol applied to terms. -/
  | rel {n k : ℕ} {σ : Fin n → S.sort} {dom : Fin k → S.sort} (R : S.rel k dom)
      (ts : (j : Fin k) → Term σ (dom j)) : Formula S σ
  /-- Existential quantification of the last variable. -/
  | ex {n : ℕ} {σ : Fin (n + 1) → S.sort} (φ : Formula S σ) : Formula S fun i => σ i.castSucc

/-- A many-sorted geometric sequent `φ ⊢ ψ` in the context `σ`. -/
structure MSequent (S : Signature.{u}) where
  /-- The number of variables. -/
  n : ℕ
  /-- The sorts of the variables. -/
  ctx : Fin n → S.sort
  /-- The hypothesis. -/
  lhs : Formula S ctx
  /-- The conclusion. -/
  rhs : Formula S ctx

/-- A many-sorted geometric theory: a set of sequents. -/
abbrev Theory (S : Signature.{u}) := Set (MSequent S)

/-! ## Satisfaction -/

section Realize

variable (M : Structure.{u, v} S)

/-- The value of a term. -/
def Term.realize {n : ℕ} {σ : Fin n → S.sort} (x : (i : Fin n) → M.carrier (σ i)) :
    {s : S.sort} → Term σ s → M.carrier s
  | _, .var i => x i
  | _, .func f ts => M.funMap f fun j => (ts j).realize x

/-- Satisfaction of a formula. -/
def Formula.Realize : {n : ℕ} → {σ : Fin n → S.sort} → Formula S σ →
    ((i : Fin n) → M.carrier (σ i)) → Prop
  | _, _, .top, _ => True
  | _, _, .and φ ψ, x => φ.Realize x ∧ ψ.Realize x
  | _, _, .iSup φ, x => ∃ i, (φ i).Realize x
  | _, _, .equal t₁ t₂, x => t₁.realize M x = t₂.realize M x
  | _, _, .rel R ts, x => M.relMap R fun j => (ts j).realize M x
  | _, _, .ex (n := n) (σ := σ) φ, x =>
    ∃ a : M.carrier (σ (Fin.last n)), φ.Realize (Fin.snoc (α := fun i => M.carrier (σ i)) x a)

/-- A many-sorted structure satisfies a sequent. -/
def MSequent.Realize (τ : MSequent S) : Prop :=
  ∀ x : (i : Fin τ.n) → M.carrier (τ.ctx i), τ.lhs.Realize M x → τ.rhs.Realize M x

/-- A many-sorted structure is a model of a theory. -/
def Theory.IsModel (T : Theory S) : Prop := ∀ τ ∈ T, τ.Realize M

end Realize

/-! ## Translation to one sort -/

/-- A many-sorted term as a term of the one-sorted language. -/
def Term.enc {n : ℕ} {σ : Fin n → S.sort} : {s : S.sort} → Term σ s → S.language.Term (Fin n)
  | _, .var i => .var i
  | _, .func (dom := dom) (cod := cod) f ts =>
    .func (EncFunc.mk dom cod f : S.language.Functions _) fun j => (ts j).enc

/-- A many-sorted formula as a formula of the one-sorted language, with its quantifiers restricted
by the sort predicates. -/
def Formula.enc : {n : ℕ} → {σ : Fin n → S.sort} → Formula S σ → GeometricFormula.{u} S.language n
  | _, _, .top => .top
  | _, _, .and φ ψ => .and φ.enc ψ.enc
  | _, _, .iSup φ => .iSup fun i => (φ i).enc
  | _, _, .equal t₁ t₂ => .equal t₁.enc t₂.enc
  | _, _, .rel (dom := dom) R ts =>
    .rel (EncRel.rel dom R : S.language.Relations _) fun j => (ts j).enc
  | _, _, .ex (n := n) (σ := σ) φ => .ex (.and (isF (σ (Fin.last n)) (.var (Fin.last n))) φ.enc)

/-- A many-sorted sequent as a one-sorted sequent, with its variables restricted to their
sorts. -/
def MSequent.enc (τ : MSequent S) : Sequent.{u} S.language :=
  ⟨τ.n, .and (typed τ.ctx) τ.lhs.enc, τ.rhs.enc⟩

/-- The one-sorted theory of a many-sorted theory: the typing theory and the translated axioms. -/
def Theory.enc (T : Theory S) : GeometricTheory.{u} S.language := S.typing ∪ MSequent.enc '' T

/-! ## Comparison of the models -/

section Enc

variable {M : Structure.{u, v} S}

theorem Term.realize_enc {n : ℕ} {σ : Fin n → S.sort} (x : (i : Fin n) → M.carrier (σ i))
    {s : S.sort} (t : Term σ s) :
    t.enc.realize (fun i => (⟨σ i, x i⟩ : M.Enc)) = ⟨s, t.realize M x⟩ := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    exact (congrArg (M.encFunMap (.mk _ _ f)) (funext ih)).trans (Structure.encFunMap_mk f _)

/-- A formula holds in a many-sorted structure exactly when its translation holds in the
encoding. -/
theorem Formula.realize_enc {n : ℕ} {σ : Fin n → S.sort} (φ : Formula S σ)
    (x : (i : Fin n) → M.carrier (σ i)) :
    φ.enc.Realize (fun i => (⟨σ i, x i⟩ : M.Enc)) ↔ φ.Realize M x := by
  induction φ with
  | top => rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ x) (ihψ x)
  | iSup φ ih => exact exists_congr fun i => ih i x
  | equal t₁ t₂ =>
    refine (Eq.congr (t₁.realize_enc x) (t₂.realize_enc x)).trans ?_
    exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, congrArg _⟩
  | rel R ts =>
    exact (iff_of_eq (congrArg (M.encRelMap (.rel _ R))
      (funext fun j => (ts j).realize_enc x))).trans
      (Structure.encRelMap_mk R _)
  | @ex n σ φ ih =>
    have key (a : M.carrier (σ (Fin.last n))) :
        (Fin.snoc (fun i : Fin n => (⟨σ i.castSucc, x i⟩ : M.Enc)) ⟨σ (Fin.last n), a⟩ :
          Fin (n + 1) → M.Enc) =
        fun i => ⟨σ i, Fin.snoc (α := fun i => M.carrier (σ i)) x a i⟩ := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · rintro ⟨⟨s, a⟩, hs, h⟩
      obtain rfl : s = σ (Fin.last n) := by
        have : HasSort (σ (Fin.last n)) ((Fin.snoc (fun i : Fin n =>
          (⟨σ i.castSucc, x i⟩ : M.Enc)) ⟨s, a⟩ : Fin (n + 1) → M.Enc) (Fin.last n)) := hs
        rw [Fin.snoc_last] at this
        exact this
      rw [key a] at h
      exact ⟨a, (ih _).1 h⟩
    · rintro ⟨a, h⟩
      refine ⟨⟨_, a⟩, ?_, ?_⟩
      · change HasSort (σ (Fin.last n)) ((Fin.snoc (fun i : Fin n =>
          (⟨σ i.castSucc, x i⟩ : M.Enc)) ⟨_, a⟩ : Fin (n + 1) → M.Enc) (Fin.last n))
        rw [Fin.snoc_last]
        exact rfl
      · rw [key a]
        exact (ih _).2 h

theorem MSequent.realize_enc (τ : MSequent S) : τ.enc.Realize M.Enc ↔ τ.Realize M := by
  constructor
  · intro h x hx
    exact (τ.rhs.realize_enc x).1 (h _ ⟨(realize_typed τ.ctx _).2 fun _ => rfl,
      (τ.lhs.realize_enc x).2 hx⟩)
  · rintro h x ⟨hs, hx⟩
    have hs' : ∀ i, (x i).1 = τ.ctx i := (realize_typed τ.ctx x).1 hs
    obtain ⟨y, rfl⟩ : ∃ y : (i : Fin τ.n) → M.carrier (τ.ctx i), (fun i => ⟨τ.ctx i, y i⟩) = x :=
      ⟨_, Structure.mk_args x hs'⟩
    exact (τ.rhs.realize_enc y).2 (h y ((τ.lhs.realize_enc y).1 hx))

/-- A many-sorted structure is a model of `T` exactly when its encoding is a set-model of the
one-sorted theory of `T`. -/
theorem Theory.isSetModel_enc_iff (T : Theory S) : T.enc.IsSetModel M.Enc ↔ T.IsModel M := by
  constructor
  · exact fun h τ hτ => τ.realize_enc.1 (h _ (.inr ⟨τ, hτ, rfl⟩))
  · rintro h _ (hτ | ⟨τ, hτ, rfl⟩)
    · exact isSetModel_enc M _ hτ
    · exact τ.realize_enc.2 (h τ hτ)

end Enc

/-- The models of a theory are invariant under isomorphisms of structures. -/
theorem isSetModel_of_equiv {L : FirstOrder.Language.{u, u}} {A : Type*} {B : Type*}
    [L.Structure A] [L.Structure B] (e : A ≃[L] B) {T : GeometricTheory.{u} L}
    (hA : T.IsSetModel A) : T.IsSetModel B := by
  intro τ hτ x hx
  have := GeometricFormula.realize_hom e.toHom τ.rhs _
    (hA τ hτ _ (GeometricFormula.realize_hom e.symm.toHom τ.lhs x hx))
  convert this
  funext i
  exact (e.apply_symm_apply (x i)).symm

/-- The set-models of the one-sorted theory of `T` are the set-models of the typing theory whose
many-sorted structure is a model of `T`. -/
theorem Theory.isSetModel_iff_decode (T : Theory S) {A : Type v} [S.language.Structure A] :
    T.enc.IsSetModel A ↔ ∃ hA : S.typing.IsSetModel A, T.IsModel (decode hA) := by
  constructor
  · intro h
    have hA : S.typing.IsSetModel A := fun τ hτ => h τ (.inl hτ)
    exact ⟨hA, T.isSetModel_enc_iff.1 (isSetModel_of_equiv (encDecodeEquiv hA) h)⟩
  · rintro ⟨hA, h⟩
    exact isSetModel_of_equiv (encDecodeEquiv hA).symm (T.isSetModel_enc_iff.2 h)

end ManySorted

end LeanPool.ClassifyingTopoi
