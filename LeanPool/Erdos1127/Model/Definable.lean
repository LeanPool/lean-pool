/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Syntax

/-!
# First-Order Definability Layer for Arbitrary Models of `ZFC`

This module provides a clean, de Bruijn-free definability calculus `Definable M P`
(with convenient 1-, 2-, and 3-ary specializations `Def1`, `Def2`, `Def3`, `DefFn1`,
`DefFn2`) for any `ZFCLanguage`-structure `M`, together with direct wrappers `sep_exists`,
`rep_exists`, and `image_exists` connecting `Def1`/`Def2` directly to the Separation
and Replacement schemas of `ZFC`.

Both `Erdos1127.Model.Basic` / `Bridge` and downstream `Constructible/`, `Forcing/`,
`Cohen/`, and `Internal/` modules use this layer to apply Separation and Replacement cleanly.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Model

open ZFCLanguage

/-! ### 0. Clean `Fin.append` and `Fin.snoc` Evaluation Lemmas -/

private lemma fin_append_mk_lt {α : Type*} {n k m : ℕ} (ps : Fin n → α) (xs : Fin k → α)
    (hm : m < n + k) (h : m < n) :
    Fin.append ps xs ⟨m, hm⟩ = ps ⟨m, h⟩ := by
  simp [Fin.append, Fin.addCases, h]

private lemma fin_append_mk_ge {α : Type*} {n k m : ℕ} (ps : Fin n → α) (xs : Fin k → α)
    (hm : m < n + k) (h : ¬ m < n) :
    Fin.append ps xs ⟨m, hm⟩ = xs ⟨m - n, by omega⟩ := by
  simp [Fin.append, Fin.addCases, h]

private lemma fin_snoc_mk_lt {α : Type*} {n m : ℕ} (xs : Fin n → α) (a : α)
    (hm : m < n + 1) (h : m < n) :
    (Fin.snoc xs a : Fin (n + 1) → α) ⟨m, hm⟩ = xs ⟨m, h⟩ := by
  simp [Fin.snoc, h]

private lemma fin_snoc_mk_ge {α : Type*} {n m : ℕ} (xs : Fin n → α) (a : α)
    (hm : m < n + 1) (h : ¬ m < n) :
    (Fin.snoc xs a : Fin (n + 1) → α) ⟨m, hm⟩ = a := by
  simp [Fin.snoc, h]

private lemma fin_snoc1_0 {α : Type*} (xs : Fin 1 → α) (a : α) :
    (Fin.snoc xs a : Fin 2 → α) 0 = xs 0 := by simp [Fin.snoc]

private lemma fin_snoc1_1 {α : Type*} (xs : Fin 1 → α) (a : α) :
    (Fin.snoc xs a : Fin 2 → α) 1 = a := by simp [Fin.snoc]

private lemma fin_snoc2_0 {α : Type*} (xs : Fin 2 → α) (a : α) :
    (Fin.snoc xs a : Fin 3 → α) 0 = xs 0 := by simp [Fin.snoc]

private lemma fin_snoc2_1 {α : Type*} (xs : Fin 2 → α) (a : α) :
    (Fin.snoc xs a : Fin 3 → α) 1 = xs 1 := by simp [Fin.snoc]

private lemma fin_snoc2_2 {α : Type*} (xs : Fin 2 → α) (a : α) :
    (Fin.snoc xs a : Fin 3 → α) 2 = a := by simp [Fin.snoc]

/-! ### 1. Core `Definable` Predicate and Arity Specializations -/

/-- A `k`-ary relation `P : (Fin k → M) → Prop` is first-order definable with parameters in `M`. -/
def Definable (M : Type*) [ZFCLanguage.Structure M] {k : ℕ} (P : (Fin k → M) → Prop) : Prop :=
  ∃ (n : ℕ) (ps : Fin n → M) (φ : ZFCLanguage.Formula (Fin (n + k))),
    ∀ xs : Fin k → M, P xs ↔ φ.Realize (Fin.append ps xs)

/-- 1-ary definable predicate `M → Prop`. -/
def Def1 (M : Type*) [ZFCLanguage.Structure M] (P : M → Prop) : Prop :=
  Definable M (fun xs : Fin 1 → M => P (xs 0))

/-- 2-ary definable relation `M → M → Prop`. -/
def Def2 (M : Type*) [ZFCLanguage.Structure M] (R : M → M → Prop) : Prop :=
  Definable M (fun xs : Fin 2 → M => R (xs 0) (xs 1))

/-- 3-ary definable relation `M → M → M → Prop`. -/
def Def3 (M : Type*) [ZFCLanguage.Structure M] (R : M → M → M → Prop) : Prop :=
  Definable M (fun xs : Fin 3 → M => R (xs 0) (xs 1) (xs 2))

/-- A unary operation `f : M → M` is definable if its graph `f x = y` is `Def2`. -/
def DefFn1 (M : Type*) [ZFCLanguage.Structure M] (f : M → M) : Prop :=
  Def2 M (fun x y => f x = y)

/-- A binary operation `f : M → M → M` is definable if its graph `f x y = z` is `Def3`. -/
def DefFn2 (M : Type*) [ZFCLanguage.Structure M] (f : M → M → M) : Prop :=
  Def3 M (fun x y z => f x y = z)

/-! ### 2. Structural & Logical Combinators for `Definable` -/

section Combinators

variable {M : Type*} [ZFCLanguage.Structure M]

lemma Definable.iff_of_equiv {k : ℕ} {P Q : (Fin k → M) → Prop}
    (h : ∀ xs, P xs ↔ Q xs) (hP : Definable M P) : Definable M Q := by
  rcases hP with ⟨n, ps, φ, hφ⟩
  exact ⟨n, ps, φ, fun xs => (h xs).symm.trans (hφ xs)⟩

lemma Definable.true {k : ℕ} : Definable M (fun _ : Fin k → M => True) :=
  ⟨0, Fin.elim0, ⊤, fun _ => by simp⟩

lemma Definable.false {k : ℕ} : Definable M (fun _ : Fin k → M => False) :=
  ⟨0, Fin.elim0, ⊥, fun _ => by simp⟩

lemma Definable.mem {k : ℕ} (i j : Fin k) :
    Definable M (fun xs : Fin k → M => xs i ∈ₘ xs j) := by
  refine ⟨0, Fin.elim0,
    memRel.formula₂ (Term.var ⟨i.val, by omega⟩) (Term.var ⟨j.val, by omega⟩), ?_⟩
  intro xs
  have hi : Fin.append (Fin.elim0 : Fin 0 → M) xs ⟨i.val, by omega⟩ = xs i := by
    rw [fin_append_mk_ge _ _ _ (by omega)]; rfl
  have hj : Fin.append (Fin.elim0 : Fin 0 → M) xs ⟨j.val, by omega⟩ = xs j := by
    rw [fin_append_mk_ge _ _ _ (by omega)]; rfl
  simp only [Formula.realize_rel₂, Term.realize_var, hi, hj, Mem]

lemma Definable.eq {k : ℕ} (i j : Fin k) :
    Definable M (fun xs : Fin k → M => xs i = xs j) := by
  refine ⟨0, Fin.elim0, Term.equal (Term.var ⟨i.val, by omega⟩) (Term.var ⟨j.val, by omega⟩), ?_⟩
  intro xs
  have hi : Fin.append (Fin.elim0 : Fin 0 → M) xs ⟨i.val, by omega⟩ = xs i := by
    rw [fin_append_mk_ge _ _ _ (by omega)]; rfl
  have hj : Fin.append (Fin.elim0 : Fin 0 → M) xs ⟨j.val, by omega⟩ = xs j := by
    rw [fin_append_mk_ge _ _ _ (by omega)]; rfl
  simp only [Formula.realize_equal, Term.realize_var, hi, hj]

lemma Definable.not {k : ℕ} {P : (Fin k → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs => ¬ P xs) := by
  rcases hP with ⟨n, ps, φ, hφ⟩
  exact ⟨n, ps, ∼φ, fun xs => by simp [hφ xs]⟩

lemma Definable.and {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable M P) (hQ : Definable M Q) :
    Definable M (fun xs => P xs ∧ Q xs) := by
  rcases hP with ⟨n₁, ps₁, φ₁, hφ₁⟩
  rcases hQ with ⟨n₂, ps₂, φ₂, hφ₂⟩
  let g₁ : Fin (n₁ + k) → Fin (n₁ + n₂ + k) := fun i =>
    if h : i.val < n₁ then ⟨i.val, by omega⟩ else ⟨n₂ + i.val, by omega⟩
  let g₂ : Fin (n₂ + k) → Fin (n₁ + n₂ + k) := fun i =>
    ⟨n₁ + i.val, by omega⟩
  refine ⟨n₁ + n₂, Fin.append ps₁ ps₂, φ₁.relabel g₁ ⊓ φ₂.relabel g₂, fun xs => ?_⟩
  simp only [Formula.realize_inf, Formula.realize_relabel, hφ₁ xs, hφ₂ xs]
  have h1 : (Fin.append (Fin.append ps₁ ps₂) xs ∘ g₁) = Fin.append ps₁ xs := by
    funext ⟨m, hm⟩
    dsimp only [Function.comp, g₁]
    by_cases hi : m < n₁
    · simp only [hi, ↓reduceDIte]
      rw [fin_append_mk_lt _ _ _ (by omega), fin_append_mk_lt _ _ _ hi, fin_append_mk_lt _ _ _ hi]
    · simp only [hi, ↓reduceDIte]
      rw [fin_append_mk_ge _ _ _ (by omega), fin_append_mk_ge _ _ _ hi]
      congr 1; ext; dsimp; omega
  have h2 : (Fin.append (Fin.append ps₁ ps₂) xs ∘ g₂) = Fin.append ps₂ xs := by
    funext ⟨m, hm⟩
    dsimp only [Function.comp, g₂]
    by_cases hi : m < n₂
    · rw [fin_append_mk_lt _ _ _ (by omega), fin_append_mk_ge _ _ _ (by omega),
          fin_append_mk_lt _ _ _ hi]
      congr 1; ext; dsimp; omega
    · rw [fin_append_mk_ge _ _ _ (by omega), fin_append_mk_ge _ _ _ hi]
      congr 1; ext; dsimp; omega
  rw [h1, h2]

lemma Definable.or {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable M P) (hQ : Definable M Q) :
    Definable M (fun xs => P xs ∨ Q xs) := by
  apply Definable.iff_of_equiv (P := fun xs => ¬ (¬ P xs ∧ ¬ Q xs)) (fun _ => by tauto)
  exact (hP.not.and hQ.not).not

lemma Definable.imp {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable M P) (hQ : Definable M Q) :
    Definable M (fun xs => P xs → Q xs) := by
  apply Definable.iff_of_equiv (P := fun xs => ¬ P xs ∨ Q xs) (fun _ => by tauto)
  exact hP.not.or hQ

lemma Definable.iff {k : ℕ} {P Q : (Fin k → M) → Prop}
    (hP : Definable M P) (hQ : Definable M Q) :
    Definable M (fun xs => P xs ↔ Q xs) := by
  apply Definable.iff_of_equiv (P := fun xs => (P xs → Q xs) ∧ (Q xs → P xs)) (fun _ => by tauto)
  exact (hP.imp hQ).and (hQ.imp hP)

/-- Reindex the `k₁` free variables of a definable predicate along `g : Fin k₁ → Fin k₂`. -/
lemma Definable.reindex {k₁ k₂ : ℕ} (g : Fin k₁ → Fin k₂) {P : (Fin k₁ → M) → Prop}
    (hP : Definable M P) :
    Definable M (fun xs : Fin k₂ → M => P (xs ∘ g)) := by
  rcases hP with ⟨n, ps, φ, hφ⟩
  let g' : Fin (n + k₁) → Fin (n + k₂) := fun i =>
    if h : i.val < n then ⟨i.val, by omega⟩ else ⟨n + (g ⟨i.val - n, by omega⟩).val, by omega⟩
  refine ⟨n, ps, φ.relabel g', fun xs => ?_⟩
  dsimp only
  rw [Formula.realize_relabel, hφ (xs ∘ g)]
  apply Iff.of_eq
  congr 1
  funext ⟨m, hm⟩
  dsimp only [Function.comp, g']
  by_cases hi : m < n
  · simp only [hi, ↓reduceDIte]
    rw [fin_append_mk_lt _ _ _ hi, fin_append_mk_lt _ _ _ hi]
  · simp only [hi, ↓reduceDIte]
    rw [fin_append_mk_ge ps (xs ∘ g) _ hi, fin_append_mk_ge ps xs _ (by omega)]
    dsimp only [Function.comp]
    congr 1; ext; dsimp; omega

/-- Fix the last coordinate of a `(k + 1)`-ary definable predicate to a constant parameter `c :
  M`. -/
lemma Definable.fix_last {k : ℕ} (c : M) {P : (Fin (k + 1) → M) → Prop}
    (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => P (Fin.snoc xs c)) := by
  rcases hP with ⟨n, ps, φ, hφ⟩
  let g : Fin (n + (k + 1)) → Fin ((n + 1) + k) := fun i =>
    if h : i.val < n then ⟨i.val, by omega⟩
    else if h2 : i.val < n + k then ⟨i.val + 1, by omega⟩
    else ⟨n, by omega⟩
  refine ⟨n + 1, Fin.snoc ps c, φ.relabel g, fun xs => ?_⟩
  dsimp only
  rw [Formula.realize_relabel, hφ (Fin.snoc xs c)]
  apply Iff.of_eq
  congr 1
  funext ⟨m, hm⟩
  dsimp only [Function.comp, g]
  by_cases hi : m < n
  · simp only [hi, ↓reduceDIte]
    rw [fin_append_mk_lt ps (Fin.snoc xs c) _ hi,
        fin_append_mk_lt (Fin.snoc ps c) xs _ (by omega), fin_snoc_mk_lt ps c _ hi]
  · by_cases hi2 : m < n + k
    · simp only [hi, hi2, ↓reduceDIte]
      rw [fin_append_mk_ge ps (Fin.snoc xs c) _ hi, fin_snoc_mk_lt xs c _ (by omega),
          fin_append_mk_ge (Fin.snoc ps c) xs _ (by omega)]
      congr 1; ext; dsimp; omega
    · simp only [hi, hi2, ↓reduceDIte]
      rw [fin_append_mk_ge ps (Fin.snoc xs c) _ hi, fin_snoc_mk_ge xs c _ (by omega),
          fin_append_mk_lt (Fin.snoc ps c) xs _ (by omega), fin_snoc_mk_ge ps c _ (by omega)]

/-- Universal quantification over the last coordinate of a `(k + 1)`-ary definable predicate. -/
lemma Definable.all {k : ℕ} {P : (Fin (k + 1) → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => ∀ a : M, P (Fin.snoc xs a)) := by
  rcases hP with ⟨n, ps, φ, hφ⟩
  let g : Fin (n + (k + 1)) → Fin (n + k) ⊕ Fin 1 := fun i =>
    if h : i.val < n + k then Sum.inl ⟨i.val, h⟩ else Sum.inr 0
  let ψ : ZFCLanguage.BoundedFormula (Fin (n + k)) 1 :=
    (BoundedFormula.relabel g φ).castLE (by omega)
  have hreal : ∀ (xs : Fin k → M) (a : M),
      ψ.Realize (Fin.append ps xs) (Fin.snoc (default : Fin 0 → M) a) ↔
      φ.Realize (Fin.append ps (Fin.snoc xs a)) := by
    intro xs a
    dsimp only [ψ]
    rw [BoundedFormula.realize_castLE_of_eq (by omega), BoundedFormula.realize_relabel]
    simp only [Formula.Realize]
    apply Iff.of_eq
    congr 1
    · funext ⟨m, hm⟩
      dsimp only [Function.comp, g]
      by_cases hi : m < n + k
      · simp only [hi, ↓reduceDIte, Sum.elim_inl]
        by_cases h1 : m < n
        · rw [fin_append_mk_lt ps xs _ h1, fin_append_mk_lt ps (Fin.snoc xs a) _ h1]
        · rw [fin_append_mk_ge ps xs _ h1, fin_append_mk_ge ps (Fin.snoc xs a) _ h1,
              fin_snoc_mk_lt xs a _ (by omega)]
      · simp only [hi, ↓reduceDIte, Sum.elim_inr]
        rw [fin_append_mk_ge ps (Fin.snoc xs a) _ (by omega), fin_snoc_mk_ge xs a _ (by omega)]
        simp [Fin.snoc]
    · funext j; exact Fin.elim0 j
  refine ⟨n, ps, ∀' ψ, fun xs => ?_⟩
  simp only [Formula.Realize, BoundedFormula.realize_all]
  exact forall_congr' fun a => (hφ (Fin.snoc xs a)).trans (hreal xs a).symm

/-- Existential quantification over the last coordinate of a `(k + 1)`-ary definable predicate. -/
lemma Definable.ex {k : ℕ} {P : (Fin (k + 1) → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => ∃ a : M, P (Fin.snoc xs a)) := by
  apply Definable.iff_of_equiv (P := fun xs => ¬ ∀ a : M, ¬ P (Fin.snoc xs a)) (fun _ => by simp)
  exact hP.not.all.not

/-- Lift any closed-parameter `ZFCLanguage.BoundedFormula Empty k` directly into `Definable M`. -/
lemma Definable.of_boundedFormula {k : ℕ} (φ : ZFCLanguage.BoundedFormula Empty k) :
    Definable M (fun xs : Fin k → M => φ.Realize Empty.elim xs) := by
  let ψ : ZFCLanguage.Formula (Fin (0 + k)) :=
    φ.toFormula.relabel (fun x : Empty ⊕ Fin k =>
      match x with
      | Sum.inl e => Empty.elim e
      | Sum.inr i => ⟨i.val, by omega⟩)
  refine ⟨0, Fin.elim0, ψ, fun xs => ?_⟩
  simp only [ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1
  · funext e; exact Empty.elim e
  · funext ⟨m, hm⟩
    change xs ⟨m, hm⟩ = Fin.append (Fin.elim0 : Fin 0 → M) xs ⟨m, by omega⟩
    rw [fin_append_mk_ge _ _ _ (by omega)]
    rfl

lemma Definable.ball {k : ℕ} (i : Fin k) {P : (Fin (k + 1) → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => ∀ a : M, a ∈ₘ xs i → P (Fin.snoc xs a)) := by
  have hmem : Definable M (fun ys : Fin (k + 1) → M => ys (Fin.last k) ∈ₘ ys i.castSucc) :=
    Definable.mem (Fin.last k) i.castSucc
  have h1 := Definable.all (hmem.imp hP)
  exact h1.iff_of_equiv (fun xs => by simp)

lemma Definable.bex {k : ℕ} (i : Fin k) {P : (Fin (k + 1) → M) → Prop} (hP : Definable M P) :
    Definable M (fun xs : Fin k → M => ∃ a : M, a ∈ₘ xs i ∧ P (Fin.snoc xs a)) := by
  have hmem : Definable M (fun ys : Fin (k + 1) → M => ys (Fin.last k) ∈ₘ ys i.castSucc) :=
    Definable.mem (Fin.last k) i.castSucc
  have h1 := Definable.ex (hmem.and hP)
  exact h1.iff_of_equiv (fun xs => by simp)

/-! ### 3. Curried `Def1`, `Def2`, `Def3` Combinators -/

lemma Def1.iff_of_equiv {P Q : M → Prop} (h : ∀ x, P x ↔ Q x) (hP : Def1 M P) : Def1 M Q :=
  Definable.iff_of_equiv (fun xs => h (xs 0)) hP

lemma Def2.iff_of_equiv {R S : M → M → Prop} (h : ∀ x y, R x y ↔ S x y) (hR : Def2 M R) :
    Def2 M S :=
  Definable.iff_of_equiv (fun xs => h (xs 0) (xs 1)) hR

lemma Def3.iff_of_equiv {R S : M → M → M → Prop} (h : ∀ x y z, R x y z ↔ S x y z)
    (hR : Def3 M R) : Def3 M S :=
  Definable.iff_of_equiv (fun xs => h (xs 0) (xs 1) (xs 2)) hR

lemma Def1.true : Def1 M (fun _ => True) := Definable.true
lemma Def1.false : Def1 M (fun _ => False) := Definable.false
lemma Def1.not {P : M → Prop} (hP : Def1 M P) : Def1 M (fun x => ¬ P x) := Definable.not hP
lemma Def1.and {P Q : M → Prop} (hP : Def1 M P) (hQ : Def1 M Q) : Def1 M (fun x => P x ∧ Q x) :=
  Definable.and hP hQ
lemma Def1.or {P Q : M → Prop} (hP : Def1 M P) (hQ : Def1 M Q) : Def1 M (fun x => P x ∨ Q x) :=
  Definable.or hP hQ
lemma Def1.imp {P Q : M → Prop} (hP : Def1 M P) (hQ : Def1 M Q) : Def1 M (fun x => P x → Q x) :=
  Definable.imp hP hQ
lemma Def1.iff {P Q : M → Prop} (hP : Def1 M P) (hQ : Def1 M Q) : Def1 M (fun x => P x ↔ Q x) :=
  Definable.iff hP hQ

lemma Def2.mem : Def2 M (fun x y => x ∈ₘ y) := Definable.mem 0 1
lemma Def2.eq : Def2 M (fun x y => x = y) := Definable.eq 0 1
lemma Def2.not {R : M → M → Prop} (hR : Def2 M R) : Def2 M (fun x y => ¬ R x y) := Definable.not hR
lemma Def2.and {R S : M → M → Prop} (hR : Def2 M R) (hS : Def2 M S) :
    Def2 M (fun x y => R x y ∧ S x y) := Definable.and hR hS
lemma Def2.or {R S : M → M → Prop} (hR : Def2 M R) (hS : Def2 M S) :
    Def2 M (fun x y => R x y ∨ S x y) := Definable.or hR hS
lemma Def2.imp {R S : M → M → Prop} (hR : Def2 M R) (hS : Def2 M S) :
    Def2 M (fun x y => R x y → S x y) := Definable.imp hR hS
lemma Def2.iff {R S : M → M → Prop} (hR : Def2 M R) (hS : Def2 M S) :
    Def2 M (fun x y => R x y ↔ S x y) := Definable.iff hR hS

lemma Def2.swap {R : M → M → Prop} (hR : Def2 M R) : Def2 M (fun x y => R y x) := by
  have h := Definable.reindex (g := (![1, 0] : Fin 2 → Fin 2)) hR
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def2.of_def1_left {P : M → Prop} (hP : Def1 M P) : Def2 M (fun x _ => P x) := by
  have h := Definable.reindex (g := (![0] : Fin 1 → Fin 2)) hP
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def2.of_def1_right {P : M → Prop} (hP : Def1 M P) : Def2 M (fun _ y => P y) := by
  have h := Definable.reindex (g := (![1] : Fin 1 → Fin 2)) hP
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def1.of_def2_right (c : M) {R : M → M → Prop} (hR : Def2 M R) : Def1 M (fun x => R x c) := by
  have h := Definable.fix_last c hR
  exact Definable.iff_of_equiv (fun xs => by rw [fin_snoc1_0, fin_snoc1_1]) h

lemma Def1.of_def2_left (c : M) {R : M → M → Prop} (hR : Def2 M R) : Def1 M (fun y => R c y) :=
  Def1.of_def2_right c hR.swap

lemma Def1.mem_const (c : M) : Def1 M (fun x => x ∈ₘ c) := Def1.of_def2_right c Def2.mem
lemma Def1.const_mem (c : M) : Def1 M (fun x => c ∈ₘ x) := Def1.of_def2_left c Def2.mem
lemma Def1.eq_const (c : M) : Def1 M (fun x => x = c) := Def1.of_def2_right c Def2.eq

lemma Def1.all_of_def2 {R : M → M → Prop} (hR : Def2 M R) : Def1 M (fun x => ∀ y, R x y) := by
  have h := Definable.all hR
  exact Definable.iff_of_equiv (fun xs => forall_congr' fun a => by rw [fin_snoc1_0, fin_snoc1_1]) h

lemma Def1.ex_of_def2 {R : M → M → Prop} (hR : Def2 M R) : Def1 M (fun x => ∃ y, R x y) := by
  have h := Definable.ex hR
  exact Definable.iff_of_equiv (fun xs => exists_congr fun a => by rw [fin_snoc1_0, fin_snoc1_1]) h

lemma Def2.all_of_def3 {R : M → M → M → Prop} (hR : Def3 M R) :
    Def2 M (fun x y => ∀ z, R x y z) := by
  have h := Definable.all hR
  exact Definable.iff_of_equiv (fun xs => forall_congr' fun a => by
    rw [fin_snoc2_0, fin_snoc2_1, fin_snoc2_2]) h

lemma Def2.ex_of_def3 {R : M → M → M → Prop} (hR : Def3 M R) :
    Def2 M (fun x y => ∃ z, R x y z) := by
  have h := Definable.ex hR
  exact Definable.iff_of_equiv (fun xs => exists_congr fun a => by
    rw [fin_snoc2_0, fin_snoc2_1, fin_snoc2_2]) h

lemma Def2.of_def3_third (c : M) {R : M → M → M → Prop} (hR : Def3 M R) :
    Def2 M (fun x y => R x y c) := by
  have h := Definable.fix_last c hR
  exact Definable.iff_of_equiv (fun xs => by rw [fin_snoc2_0, fin_snoc2_1, fin_snoc2_2]) h

lemma Def3.and {R S : M → M → M → Prop} (hR : Def3 M R) (hS : Def3 M S) :
    Def3 M (fun x y z => R x y z ∧ S x y z) := Definable.and hR hS

lemma Def3.not {R : M → M → M → Prop} (hR : Def3 M R) : Def3 M (fun x y z => ¬ R x y z) :=
  Definable.not hR

lemma Def3.or {R S : M → M → M → Prop} (hR : Def3 M R) (hS : Def3 M S) :
    Def3 M (fun x y z => R x y z ∨ S x y z) := Definable.or hR hS

lemma Def3.imp {R S : M → M → M → Prop} (hR : Def3 M R) (hS : Def3 M S) :
    Def3 M (fun x y z => R x y z → S x y z) := Definable.imp hR hS

lemma Def3.iff {R S : M → M → M → Prop} (hR : Def3 M R) (hS : Def3 M S) :
    Def3 M (fun x y z => R x y z ↔ S x y z) := Definable.iff hR hS

lemma Def3.of_def2_01 {R : M → M → Prop} (hR : Def2 M R) : Def3 M (fun x y _ => R x y) := by
  have h := Definable.reindex (g := (![0, 1] : Fin 2 → Fin 3)) hR
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def3.of_def2_02 {R : M → M → Prop} (hR : Def2 M R) : Def3 M (fun x _ z => R x z) := by
  have h := Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) hR
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def3.of_def2_12 {R : M → M → Prop} (hR : Def2 M R) : Def3 M (fun _ y z => R y z) := by
  have h := Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) hR
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def3.of_def1_0 {P : M → Prop} (hP : Def1 M P) : Def3 M (fun x _ _ => P x) := by
  have h := Definable.reindex (g := (![0] : Fin 1 → Fin 3)) hP
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def3.of_def1_1 {P : M → Prop} (hP : Def1 M P) : Def3 M (fun _ y _ => P y) := by
  have h := Definable.reindex (g := (![1] : Fin 1 → Fin 3)) hP
  exact Definable.iff_of_equiv (fun xs => by simp) h

lemma Def3.of_def1_2 {P : M → Prop} (hP : Def1 M P) : Def3 M (fun _ _ z => P z) := by
  have h := Definable.reindex (g := (![2] : Fin 1 → Fin 3)) hP
  exact Definable.iff_of_equiv (fun xs => by simp) h

/-- Composition of a `Def1` predicate with a definable unary function `f`. -/
lemma Def1.comp_fn {f : M → M} (hf : DefFn1 M f) {P : M → Prop} (hP : Def1 M P) :
    Def1 M (fun x => P (f x)) := by
  apply Def1.iff_of_equiv (P := fun x => ∃ y, f x = y ∧ P y)
  · intro x; exact ⟨fun ⟨y, hy, hPy⟩ => hy ▸ hPy, fun h => ⟨f x, rfl, h⟩⟩
  · exact Def1.ex_of_def2 (hf.and (Def2.of_def1_right hP))

/-- Composition of two definable unary functions. -/
lemma DefFn1.comp {f g : M → M} (hf : DefFn1 M f) (hg : DefFn1 M g) :
    DefFn1 M (fun x => g (f x)) := by
  apply Def2.iff_of_equiv (R := fun x z => ∃ y, f x = y ∧ g y = z)
  · intro x z; exact ⟨fun ⟨y, hy, hz⟩ => by dsimp only; rw [hy, hz], fun h => ⟨f x, rfl, h⟩⟩
  · have h21 : Def3 M (fun _ z y => g y = z) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 1] : Fin 2 → Fin 3)) hg)
    exact Def2.ex_of_def3 ((Def3.of_def2_02 hf).and h21)

/-- Fixing the left argument of a definable binary operation yields a definable unary operation. -/
lemma DefFn2.fix_left {f : M → M → M} (hf : DefFn2 M f) (a : M) : DefFn1 M (fun y => f a y) := by
  have h : Definable M (fun xs : Fin 3 → M => f (xs 2) (xs 0) = xs 1) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) hf)
  have h' := Definable.fix_last a h
  exact Definable.iff_of_equiv (fun xs => by rw [fin_snoc2_0, fin_snoc2_1, fin_snoc2_2]) h'

/-- Fixing the right argument of a definable binary operation yields a definable unary operation. -/
lemma DefFn2.fix_right {f : M → M → M} (hf : DefFn2 M f) (b : M) : DefFn1 M (fun x => f x b) := by
  have h : Definable M (fun xs : Fin 3 → M => f (xs 0) (xs 2) = xs 1) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) hf)
  have h' := Definable.fix_last b h
  exact Definable.iff_of_equiv (fun xs => by rw [fin_snoc2_0, fin_snoc2_1, fin_snoc2_2]) h'

/-- Lift a `BoundedFormula Empty 1` into `Def1`. -/
lemma Def1.of_formula (φ : ZFCLanguage.BoundedFormula Empty 1) :
    Def1 M (fun x => φ.Realize Empty.elim ![x]) :=
  Definable.iff_of_equiv (fun xs => by
    have h : xs = ![xs 0] := funext fun ⟨i, hi⟩ => by
      match i with | 0 => rfl
    conv_lhs => rw [h]) (Definable.of_boundedFormula φ)

/-- Lift a `BoundedFormula Empty 2` into `Def2`. -/
lemma Def2.of_formula (φ : ZFCLanguage.BoundedFormula Empty 2) :
    Def2 M (fun x y => φ.Realize Empty.elim ![x, y]) :=
  Definable.iff_of_equiv (fun xs => by
    have h : xs = ![xs 0, xs 1] := funext fun ⟨i, hi⟩ => by
      match i with | 0 => rfl | 1 => rfl
    conv_lhs => rw [h]) (Definable.of_boundedFormula φ)

/-- Lift a `BoundedFormula Empty 3` into `Def3`. -/
lemma Def3.of_formula (φ : ZFCLanguage.BoundedFormula Empty 3) :
    Def3 M (fun x y z => φ.Realize Empty.elim ![x, y, z]) :=
  Definable.iff_of_equiv (fun xs => by
    have h : xs = ![xs 0, xs 1, xs 2] := funext fun ⟨i, hi⟩ => by
      match i with | 0 => rfl | 1 => rfl | 2 => rfl
    conv_lhs => rw [h]) (Definable.of_boundedFormula φ)

end Combinators

/-! ### 4. Direct Separation and Replacement Wrappers for Any `M ⊨ ZFC` -/

section ZFCWrappers

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-- Separation inside any `M ⊨ ZFC` for any `Def1 M P` predicate. -/
theorem sep_exists {P : M → Prop} (hP : Def1 M P) (A : M) :
    ∃ B : M, ∀ x : M, x ∈ₘ B ↔ x ∈ₘ A ∧ P x := by
  rcases hP with ⟨n, ps, φ, hφ⟩
  have hSep : M ⊨ axSep n φ :=
    Theory.realize_sentence_of_mem ZFC (Or.inl (Or.inr ⟨n, φ, rfl⟩))
  rw [axSep, Sentence.Realize, BoundedFormula.realize_alls] at hSep
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_substVars, z0, z1, z2] at hSep
  obtain ⟨B, hB⟩ := hSep ps A
  refine ⟨B, fun x => ?_⟩
  have hBx := hB x
  have hA_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) x : Fin (n + 3) → M) z2 = A := by simp [z2]
  have hB_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) x : Fin (n + 3) → M) z1 = B := by simp [z1]
  have hx_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) x : Fin (n + 3) → M) z0 = x := by simp [z0]
  have hfun : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) x ∘
      fun i : Fin (n + 1) =>
        if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 3)) else ⟨n + 2, by omega⟩) =
      Fin.append ps ![x] := by
    funext ⟨m, hm⟩
    dsimp only [Function.comp]
    by_cases hi : m < n
    · simp only [hi, ↓reduceDIte]
      rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ hi, fin_append_mk_lt _ _ _ hi]
    · simp only [hi, ↓reduceDIte]
      rw [fin_snoc_mk_ge _ _ _ (by omega), fin_append_mk_ge _ _ _ hi]
      have h0 : (⟨m - n, by omega⟩ : Fin 1) = 0 := by ext; dsimp; omega
      rw [h0]; rfl
  rw [hA_eq, hB_eq, hx_eq, hfun] at hBx
  exact hBx.trans (and_congr_right fun _ => (hφ ![x]).symm)

/-- Replacement inside any `M ⊨ ZFC` for any functional `Def2 M R` relation. -/
theorem rep_exists {R : M → M → Prop} (hR : Def2 M R) (A : M)
    (hfunc : ∀ x : M, x ∈ₘ A → ∀ y₁ y₂ : M, R x y₁ → R x y₂ → y₁ = y₂) :
    ∃ B : M, ∀ y : M, y ∈ₘ B ↔ ∃ x : M, x ∈ₘ A ∧ R x y := by
  rcases hR with ⟨n, ps, φ, hφ⟩
  have hRep : M ⊨ axRep n φ :=
    Theory.realize_sentence_of_mem ZFC (Or.inr ⟨n, φ, rfl⟩)
  rw [axRep, Sentence.Realize, BoundedFormula.realize_alls] at hRep
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    realize_memF, realize_eqF, realize_substVars, z0, z1, z2] at hRep
  have hpre : ∀ a, a ∈ₘ (Fin.snoc ps A : Fin (n + 1) → M) z0 → ∀ y₁ y₂,
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) a) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) ∧
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) a) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 3, by omega⟩) →
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) a) y₁) y₂ : Fin (n + 4) → M) z1 =
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) a) y₁) y₂ : Fin (n + 4) → M) z0 := by
    intro a ha y₁ y₂ ⟨h₁, h₂⟩
    have haA : a ∈ₘ A := by simpa [z0] using ha
    have heq₁ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) a) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) =
        Fin.append ps ![a, y₁] := by
      funext ⟨m, hm⟩
      dsimp only [Function.comp]
      by_cases hi : m < n
      · simp only [hi, ↓reduceDIte]
        rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
            fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ hi, fin_append_mk_lt _ _ _ hi]
      · by_cases hi2 : m = n
        · subst hi2
          simp only [lt_irrefl, ↓reduceDIte]
          rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
              fin_snoc_mk_ge _ _ _ (by omega), fin_append_mk_ge ps ![a, y₁] _ (by omega)]
          have h0 : (⟨m - m, by omega⟩ : Fin 2) = 0 := by ext; dsimp; omega
          rw [h0]; rfl
        · simp only [hi, hi2, ↓reduceDIte]
          rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_ge _ _ _ (by omega),
              fin_append_mk_ge ps ![a, y₁] _ hi]
          have h1 : (⟨m - n, by omega⟩ : Fin 2) = 1 := by ext; dsimp; omega
          rw [h1]; rfl
    have heq₂ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) a) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 3, by omega⟩) =
        Fin.append ps ![a, y₂] := by
      funext ⟨m, hm⟩
      dsimp only [Function.comp]
      by_cases hi : m < n
      · simp only [hi, ↓reduceDIte]
        rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
            fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ hi, fin_append_mk_lt _ _ _ hi]
      · by_cases hi2 : m = n
        · subst hi2
          simp only [lt_irrefl, ↓reduceDIte]
          rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
              fin_snoc_mk_ge _ _ _ (by omega), fin_append_mk_ge ps ![a, y₂] _ (by omega)]
          have h0 : (⟨m - m, by omega⟩ : Fin 2) = 0 := by ext; dsimp; omega
          rw [h0]; rfl
        · simp only [hi, hi2, ↓reduceDIte]
          rw [fin_snoc_mk_ge _ _ _ (by omega), fin_append_mk_ge ps ![a, y₂] _ hi]
          have h1 : (⟨m - n, by omega⟩ : Fin 2) = 1 := by ext; dsimp; omega
          rw [h1]; rfl
    rw [heq₁] at h₁
    rw [heq₂] at h₂
    have hRa1 : R a y₁ := (hφ ![a, y₁]).mpr h₁
    have hRa2 : R a y₂ := (hφ ![a, y₂]).mpr h₂
    simpa [z0, z1] using hfunc a haA y₁ y₂ hRa1 hRa2
  obtain ⟨B, hB⟩ := hRep ps A hpre
  refine ⟨B, fun y => ?_⟩
  have hBy := hB y
  have hA_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → M) z2 = A := by simp [z2]
  have hB_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → M) z1 = B := by simp [z1]
  have hy_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → M) z0 = y := by simp [z0]
  rw [hA_eq, hB_eq, hy_eq] at hBy
  refine hBy.trans (exists_congr fun x => and_congr_right fun _ => ?_)
  have heq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y) x ∘
      fun i : Fin (n + 2) =>
        if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
        else if h2 : i.val = n then ⟨n + 3, by omega⟩ else ⟨n + 2, by omega⟩) =
      Fin.append ps ![x, y] := by
    funext ⟨m, hm⟩
    dsimp only [Function.comp]
    by_cases hi : m < n
    · simp only [hi, ↓reduceDIte]
      rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ hi, fin_append_mk_lt _ _ _ hi]
    · by_cases hi2 : m = n
      · subst hi2
        simp only [lt_irrefl, ↓reduceDIte]
        rw [fin_snoc_mk_ge _ _ _ (by omega), fin_append_mk_ge ps ![x, y] _ (by omega)]
        have h0 : (⟨m - m, by omega⟩ : Fin 2) = 0 := by ext; dsimp; omega
        rw [h0]; rfl
      · simp only [hi, hi2, ↓reduceDIte]
        rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_ge _ _ _ (by omega),
            fin_append_mk_ge ps ![x, y] _ hi]
        have h1 : (⟨m - n, by omega⟩ : Fin 2) = 1 := by ext; dsimp; omega
        rw [h1]; rfl
  rw [heq]
  exact (hφ ![x, y]).symm

/-- Direct image of a set `A` under a definable unary function `f : M → M`. -/
theorem image_exists {f : M → M} (hf : DefFn1 M f) (A : M) :
    ∃ B : M, ∀ y : M, y ∈ₘ B ↔ ∃ x : M, x ∈ₘ A ∧ f x = y :=
  rep_exists hf A fun _ _ _ _ h₁ h₂ => h₁.symm.trans h₂

end ZFCWrappers

end Model
end Erdos1127
