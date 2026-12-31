/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Constructible.Hierarchy
import Mathlib.Tactic.FinCases

/-!
# Parameter-Free Δ₀ (Bounded) Formulas, Absoluteness, and Closure of `InL`

This module provides an inductive predicate `IsDelta0 φ : Prop` on `ZFCLanguage.BoundedFormula
Empty n`:
1. `IsDelta0.abs`: every Δ₀ formula is automatically absolute for EVERY transitive class/set `T`
   in ANY model `M` (at any universe level).
2. `InL_sep_delta0` and `InL_rep_delta0`: `InL` is closed under all Δ₀ Separation and
   Replacement (via `LModel_models_axSep` and `LModel_models_axRep`).
3. Explicit Δ₀ formulas + realization lemmas for all set-theoretic primitives (`emptyD`, `subD`,
   `singD`, `pairD`, `opairD`, `memOpairD`, `unionD`, `sdiffD`, `interD`, `insertD`, `sUnionD`,
   `succOrdD`, `prodD`, `isFuncD`, `isOrdinalD`, `isLimitOrdD`, `isOmegaD`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

/-! ### 1. Inductive Δ₀ Predicate & Relabeling -/

/-- Relabel bound variables of a `BoundedFormula Empty m` along `g : Fin m → Fin k`. -/
def relabelVars {m k : ℕ} (g : Fin m → Fin k) :
    ZFCLanguage.BoundedFormula Empty m → ZFCLanguage.BoundedFormula Empty k
  | .falsum => .falsum
  | .equal t₁ t₂ => eqF (g (termVarIdx t₁)) (g (termVarIdx t₂))
  | .rel (l := 2) _ ts => memF (g (termVarIdx (ts 0))) (g (termVarIdx (ts 1)))
  | .rel (l := 0) r _ => PEmpty.elim r
  | .rel (l := 1) r _ => PEmpty.elim r
  | .rel (l := _ + 3) r _ => PEmpty.elim r
  | .imp φ ψ => (relabelVars g φ).imp (relabelVars g ψ)
  | .all φ => .all (relabelVars (Fin.snoc (fun i => (g i).castSucc) (Fin.last k)) φ)

lemma realize_relabelVars {M : Type*} [ZFCLanguage.Structure M] :
    ∀ {m k : ℕ} (g : Fin m → Fin k) (φ : ZFCLanguage.BoundedFormula Empty m) (xs : Fin k → M),
      (relabelVars g φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim (xs ∘ g)
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, g, .equal t₁ t₂, xs => by
      cases t₁ with
      | var v₁ => cases v₁ with
        | inl e => exact Empty.elim e
        | inr i => cases t₂ with
          | var v₂ => cases v₂ with
            | inl e => exact Empty.elim e
            | inr j => simp [relabelVars, termVarIdx, eqF, bvar, BoundedFormula.Realize]
          | func f _ => exact PEmpty.elim f
      | func f _ => exact PEmpty.elim f
  | _, _, g, .rel (l := 2) r ts, xs => by
      cases r
      cases h0eq : ts 0 with
      | var v₀ => cases v₀ with
        | inl e => exact Empty.elim e
        | inr i => cases h1eq : ts 1 with
          | var v₁ => cases v₁ with
            | inl e => exact Empty.elim e
            | inr j =>
              simp only [relabelVars, termVarIdx, h0eq, h1eq, realize_memF]
              change xs (g i) ∈ₘ xs (g j) ↔
                Structure.RelMap memRel (fun a => Term.realize (Sum.elim Empty.elim (xs ∘ g))
                  (ts a))
              have hfun : (fun a : Fin 2 => Term.realize (Sum.elim Empty.elim (xs ∘ g)) (ts a)) =
                  ![xs (g i), xs (g j)] := by
                funext a; match a with | ⟨0, _⟩ => simp [h0eq] | ⟨1, _⟩ => simp [h1eq]
              rw [hfun]; rfl
          | func f _ => exact PEmpty.elim f
      | func f _ => exact PEmpty.elim f
  | _, _, _, .rel (l := 0) r _, _ => PEmpty.elim r
  | _, _, _, .rel (l := 1) r _, _ => PEmpty.elim r
  | _, _, _, .rel (l := _ + 3) r _, _ => PEmpty.elim r
  | _, _, g, .imp φ ψ, xs =>
      imp_congr (realize_relabelVars g φ xs) (realize_relabelVars g ψ xs)
  | m, k, g, .all φ, xs => by
      simp only [relabelVars, BoundedFormula.realize_all]
      refine forall_congr' fun y => ?_
      rw [realize_relabelVars]
      have heq : (Fin.snoc (α := fun _ => M) xs y ∘
          Fin.snoc (α := fun _ => Fin (k + 1)) (fun i => (g i).castSucc) (Fin.last k)) =
          Fin.snoc (α := fun _ => M) (xs ∘ g) y := by
        funext i; cases i using Fin.lastCases <;> simp
      rw [heq]

/-- Inductive predicate asserting that `φ : ZFCLanguage.BoundedFormula Empty n` is bounded (Δ₀). -/
inductive IsDelta0 : ∀ {n : ℕ}, ZFCLanguage.BoundedFormula Empty n → Prop
  | falsum {n : ℕ} : IsDelta0 (.falsum : ZFCLanguage.BoundedFormula Empty n)
  | equal {n : ℕ} (t₁ t₂ : ZFCLanguage.Term (Empty ⊕ Fin n)) : IsDelta0 (.equal t₁ t₂)
  | rel {n : ℕ} (ts : Fin 2 → ZFCLanguage.Term (Empty ⊕ Fin n)) : IsDelta0 (.rel (l := 2) memRel ts)
  | imp {n : ℕ} {φ ψ : ZFCLanguage.BoundedFormula Empty n} : IsDelta0 φ → IsDelta0 ψ →
    IsDelta0 (φ ⟹ ψ)
  | ball {n : ℕ} (i : Fin n) {φ : ZFCLanguage.BoundedFormula Empty (n + 1)} : IsDelta0 φ → IsDelta0
    (ballF i φ)
  | bex {n : ℕ} (i : Fin n) {φ : ZFCLanguage.BoundedFormula Empty (n + 1)} : IsDelta0 φ → IsDelta0
    (bexF i φ)

namespace IsDelta0

lemma eqF {n : ℕ} (i j : Fin n) : IsDelta0 (ZFCLanguage.eqF i j) :=
  IsDelta0.equal _ _

lemma memF {n : ℕ} (i j : Fin n) : IsDelta0 (ZFCLanguage.memF i j) :=
  IsDelta0.rel _

lemma not {n : ℕ} {φ : ZFCLanguage.BoundedFormula Empty n} (h : IsDelta0 φ) : IsDelta0 (∼ φ) :=
  IsDelta0.imp h IsDelta0.falsum

lemma and {n : ℕ} {φ ψ : ZFCLanguage.BoundedFormula Empty n} (h₁ : IsDelta0 φ) (h₂ : IsDelta0 ψ) :
    IsDelta0 (φ ⊓ ψ) :=
  IsDelta0.not (IsDelta0.imp h₁ (IsDelta0.not h₂))

lemma or {n : ℕ} {φ ψ : ZFCLanguage.BoundedFormula Empty n} (h₁ : IsDelta0 φ) (h₂ : IsDelta0 ψ) :
    IsDelta0 (φ ⊔ ψ) :=
  IsDelta0.imp (IsDelta0.not h₁) h₂

lemma iff {n : ℕ} {φ ψ : ZFCLanguage.BoundedFormula Empty n} (h₁ : IsDelta0 φ) (h₂ : IsDelta0 ψ) :
    IsDelta0 (φ ⇔ ψ) :=
  IsDelta0.and (IsDelta0.imp h₁ h₂) (IsDelta0.imp h₂ h₁)

lemma relabel {m k : ℕ} (g : Fin m → Fin k) {φ : ZFCLanguage.BoundedFormula Empty m} (h :
  IsDelta0 φ) :
    IsDelta0 (relabelVars g φ) := by
  have hmem_rel : ∀ {a b : ℕ} (f : Fin a → Fin b) (p q : Fin a),
      relabelVars f (ZFCLanguage.memF p q) = ZFCLanguage.memF (f p) (f q) := fun _ _ _ => rfl
  induction h generalizing k with
  | falsum => exact IsDelta0.falsum
  | equal _ _ => exact IsDelta0.eqF _ _
  | rel _ => exact IsDelta0.memF _ _
  | imp _ _ ih₁ ih₂ => exact IsDelta0.imp (ih₁ g) (ih₂ g)
  | @ball n i ψ _ ih =>
    have heq : relabelVars g (ballF i ψ) =
        ballF (g i) (relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) ψ) := by
      change (relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) (ZFCLanguage.memF z0
        i.castSucc) ⟹
          relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) ψ).all =
        (ZFCLanguage.memF z0 (g i).castSucc ⟹
          relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) ψ).all
      rw [hmem_rel]; simp [z0]
    rw [heq]
    exact IsDelta0.ball (g i) (ih _)
  | @bex n i ψ _ ih =>
    have heq : relabelVars g (bexF i ψ) =
        bexF (g i) (relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) ψ) := by
      change (((((relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) (ZFCLanguage.memF z0
        i.castSucc) ⟹
          (relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) ψ ⟹ .falsum)) ⟹ .falsum)
            ⟹ .falsum).all) ⟹ .falsum) =
        (((((ZFCLanguage.memF z0 (g i).castSucc ⟹
          (relabelVars (Fin.snoc (fun j => (g j).castSucc) (Fin.last k)) ψ ⟹ .falsum)) ⟹ .falsum)
            ⟹ .falsum).all) ⟹ .falsum)
      rw [hmem_rel]; simp [z0]
    rw [heq]
    exact IsDelta0.bex (g i) (ih _)

/-- **Transitive Absoluteness of Δ₀ Formulas**: for ANY transitive class/set `T` in ANY
  `ZFCLanguage`-structure
`M` and any tuple `xs` in `T`, every `IsDelta0 φ` is absolute between `T` and `M`. -/
theorem abs {M : Type*} [ZFCLanguage.Structure M] (T : M → Prop)
    (hT : ∀ x y : M, T x → y ∈ₘ x → T y)
    {n : ℕ} {φ : ZFCLanguage.BoundedFormula Empty n} (h : IsDelta0 φ) :
    ∀ xs : Fin n → M, (∀ i, T (xs i)) →
      (realizeInP T φ xs ↔ φ.Realize Empty.elim xs) := by
  induction h with
  | falsum => intro _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs _
    cases t₁ with
    | var v₁ => cases v₁ with
      | inl e => exact Empty.elim e
      | inr i => cases t₂ with
        | var v₂ => cases v₂ with
          | inl e => exact Empty.elim e
          | inr j => simp [realizeInP, termVarIdx, BoundedFormula.Realize]
        | func f _ => exact PEmpty.elim f
    | func f _ => exact PEmpty.elim f
  | rel ts =>
    intro xs _
    cases h0 : ts 0 with
    | var v₀ => cases v₀ with
      | inl e => exact Empty.elim e
      | inr i => cases h1 : ts 1 with
        | var v₁ => cases v₁ with
          | inl e => exact Empty.elim e
          | inr j =>
            simp only [realizeInP, termVarIdx, h0, h1]
            change xs i ∈ₘ xs j ↔
              Structure.RelMap memRel (fun a => Term.realize (Sum.elim Empty.elim xs) (ts a))
            have hfun : (fun a : Fin 2 => Term.realize (Sum.elim Empty.elim xs) (ts a)) = ![xs i,
              xs j] := by
              funext a; match a with | ⟨0, _⟩ => simp [h0] | ⟨1, _⟩ => simp [h1]
            rw [hfun]; rfl
        | func f _ => exact PEmpty.elim f
    | func f _ => exact PEmpty.elim f
  | imp _ _ ih₁ ih₂ =>
    intro xs hxs
    exact imp_congr (ih₁ xs hxs) (ih₂ xs hxs)
  | @ball n i ψ _ ih =>
    intro xs hxs
    rw [realize_ballF]
    have hball : realizeInP T (ballF i ψ) xs ↔
        ∀ y : M, T y → y ∈ₘ xs i → realizeInP T ψ (Fin.snoc (α := fun _ => M) xs y) := by
      change (∀ y : M, T y →
        Fin.snoc (α := fun _ => M) xs y (Fin.last n) ∈ₘ Fin.snoc (α := fun _ => M) xs y i.castSucc →
        realizeInP T ψ (Fin.snoc (α := fun _ => M) xs y)) ↔ _
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rw [hball]
    constructor
    · intro h y hy
      have hyT : T y := hT (xs i) y (hxs i) hy
      have hsnoc : ∀ k : Fin (n + 1), T (Fin.snoc (α := fun _ => M) xs y k) := fun k => by
        cases k using Fin.lastCases <;> simp [hyT, hxs]
      exact (ih (Fin.snoc (α := fun _ => M) xs y) hsnoc).mp (h y hyT hy)
    · intro h y hyT hy
      have hsnoc : ∀ k : Fin (n + 1), T (Fin.snoc (α := fun _ => M) xs y k) := fun k => by
        cases k using Fin.lastCases <;> simp [hyT, hxs]
      exact (ih (Fin.snoc (α := fun _ => M) xs y) hsnoc).mpr (h y hy)
  | @bex n i ψ _ ih =>
    intro xs hxs
    rw [realize_bexF]
    have hbex : realizeInP T (bexF i ψ) xs ↔
        ∃ y : M, T y ∧ y ∈ₘ xs i ∧ realizeInP T ψ (Fin.snoc (α := fun _ => M) xs y) := by
      change ((∀ y : M, T y →
        (((Fin.snoc (α := fun _ => M) xs y (Fin.last n) ∈ₘ Fin.snoc (α := fun _ => M) xs y
          i.castSucc →
          (realizeInP T ψ (Fin.snoc (α := fun _ => M) xs y) → False)) → False) → False)) →
            False) ↔ _
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · intro h; by_contra hnot; push Not at hnot
        exact h fun y hyT h1 => h1 fun hyi hψ => hnot y hyT hyi hψ
      · rintro ⟨y, hyT, hyi, hψ⟩ h; exact h y hyT fun h1 => h1 hyi hψ
    rw [hbex]
    constructor
    · rintro ⟨y, hyT, hyi, hψ⟩
      have hsnoc : ∀ k : Fin (n + 1), T (Fin.snoc (α := fun _ => M) xs y k) := fun k => by
        cases k using Fin.lastCases <;> simp [hyT, hxs]
      exact ⟨y, hyi, (ih (Fin.snoc (α := fun _ => M) xs y) hsnoc).mp hψ⟩
    · rintro ⟨y, hyi, hψ⟩
      have hyT : T y := hT (xs i) y (hxs i) hyi
      have hsnoc : ∀ k : Fin (n + 1), T (Fin.snoc (α := fun _ => M) xs y k) := fun k => by
        cases k using Fin.lastCases <;> simp [hyT, hxs]
      exact ⟨y, hyT, hyi, (ih (Fin.snoc (α := fun _ => M) xs y) hsnoc).mpr hψ⟩

end IsDelta0

/-! ### 2. Closure of `InL` under Δ₀ Separation & Replacement -/

/-- Structural converter from `ZFCLanguage.BoundedFormula Empty (n + k)` to
`ZFCLanguage.BoundedFormula
  (Fin n) k`. -/
def freeFirst {n : ℕ} : ∀ {k : ℕ}, ZFCLanguage.BoundedFormula Empty (n + k) →
  ZFCLanguage.BoundedFormula
  (Fin n) k
  | _, .falsum => .falsum
  | k, .equal t₁ t₂ =>
      let cvt : Fin (n + k) → ZFCLanguage.Term (Fin n ⊕ Fin k) := fun i =>
        if h : i.val < n then .var (Sum.inl ⟨i.val, h⟩) else .var (Sum.inr ⟨i.val - n, by omega⟩)
      .equal (cvt (termVarIdx t₁)) (cvt (termVarIdx t₂))
  | k, .rel (l := 2) _ ts =>
      let cvt : Fin (n + k) → ZFCLanguage.Term (Fin n ⊕ Fin k) := fun i =>
        if h : i.val < n then .var (Sum.inl ⟨i.val, h⟩) else .var (Sum.inr ⟨i.val - n, by omega⟩)
      memRel.boundedFormula₂ (cvt (termVarIdx (ts 0))) (cvt (termVarIdx (ts 1)))
  | _, .rel (l := 0) r _ => PEmpty.elim r
  | _, .rel (l := 1) r _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | _, .imp φ ψ => (freeFirst φ).imp (freeFirst ψ)
  | _, .all φ => .all (freeFirst φ)

lemma append_val {α : Type*} {n k : ℕ} (v : Fin n → α) (xs : Fin k → α) (i : Fin (n + k)) :
    Fin.append v xs i = if h : i.val < n then v ⟨i.val, h⟩ else xs ⟨i.val - n, by omega⟩ := by
  cases i using Fin.addCases with
  | left j => simp [Fin.append, j.isLt]
  | right j => simp [Fin.append]

lemma realize_freeFirst {N : Type*} [ZFCLanguage.Structure N] {n : ℕ} :
    ∀ {k : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + k)) (v : Fin n → N) (xs : Fin k → N),
      (freeFirst φ).Realize v xs ↔ φ.Realize Empty.elim (Fin.append v xs)
  | _, .falsum, _, _ => by simp [freeFirst, BoundedFormula.Realize]
  | k, .equal t₁ t₂, v, xs => by
      have hcvt : ∀ i : Fin (n + k),
          Term.realize (L := ZFCLanguage) (Sum.elim v xs)
            (if h : i.val < n then .var (Sum.inl ⟨i.val, h⟩)
            else .var (Sum.inr ⟨i.val - n, by omega⟩)) =
          Fin.append v xs i := by
        intro i; rw [append_val]; split_ifs with h <;> rfl
      cases t₁ with
      | var v₁ => cases v₁ with
        | inl e => exact Empty.elim e
        | inr i => cases t₂ with
          | var v₂ => cases v₂ with
            | inl e => exact Empty.elim e
            | inr j =>
              simp only [freeFirst, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
              erw [hcvt i, hcvt j]
          | func f _ => exact PEmpty.elim f
      | func f _ => exact PEmpty.elim f
  | k, .rel (l := 2) r ts, v, xs => by
      cases r
      have hcvt : ∀ i : Fin (n + k),
          Term.realize (L := ZFCLanguage) (Sum.elim v xs)
            (if h : i.val < n then .var (Sum.inl ⟨i.val, h⟩)
            else .var (Sum.inr ⟨i.val - n, by omega⟩)) =
          Fin.append v xs i := by
        intro i; rw [append_val]; split_ifs with h <;> rfl
      cases h0 : ts 0 with
      | var v₀ => cases v₀ with
        | inl e => exact Empty.elim e
        | inr i => cases h1 : ts 1 with
          | var v₁ => cases v₁ with
            | inl e => exact Empty.elim e
            | inr j =>
              unfold freeFirst
              simp only [BoundedFormula.Realize, Relations.boundedFormula₂,
                Relations.boundedFormula, termVarIdx, h0, h1]
              have hfunL : (fun a : Fin 2 => Term.realize (L := ZFCLanguage) (Sum.elim v xs)
                  (![if h : i.val < n then .var (Sum.inl ⟨i.val, h⟩) else .var (Sum.inr ⟨i.val - n,
                    by omega⟩),
                     if h : j.val < n then .var (Sum.inl ⟨j.val, h⟩) else .var (Sum.inr ⟨j.val - n,
                       by omega⟩)] a)) =
                  ![Fin.append v xs i, Fin.append v xs j] := by
                funext a; match a with | ⟨0, _⟩ => exact hcvt i | ⟨1, _⟩ => exact hcvt j
              have hfunR : (fun a : Fin 2 => Term.realize (L := ZFCLanguage) (Sum.elim Empty.elim
                (Fin.append v xs)) (ts a)) =
                  ![Fin.append v xs i, Fin.append v xs j] := by
                funext a; match a with | ⟨0, _⟩ => simp [h0] | ⟨1, _⟩ => simp [h1]
              rw [hfunL, hfunR]; rfl
          | func f _ => exact PEmpty.elim f
      | func f _ => exact PEmpty.elim f
  | _, .rel (l := 0) r _, _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _, _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _, _, _ => PEmpty.elim r
  | _, .imp φ ψ, v, xs => by
      simp only [freeFirst, BoundedFormula.realize_imp]
      exact imp_congr (realize_freeFirst φ v xs) (realize_freeFirst ψ v xs)
  | k, .all φ, v, xs => by
      simp only [freeFirst, BoundedFormula.realize_all]
      refine forall_congr' fun y => ?_
      rw [realize_freeFirst]
      have heq : Fin.append v (Fin.snoc (α := fun _ => N) xs y) = Fin.snoc (α := fun _ => N)
        (Fin.append v xs) y := by
        funext i
        rw [append_val, snoc_val]
        by_cases h1 : i.val < n
        · simp [h1, show i.val < n + k by omega, append_val]
        · by_cases h2 : i.val < n + k
          · simp [h1, h2, snoc_val, append_val, show i.val - n < k by omega]
          · simp [h1, h2, snoc_val, show ¬ (i.val - n < k) by omega]
      rw [heq]

section InLClosure

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-- `InL` is closed under Separation for EVERY `IsDelta0 φ` with parameters in `InL`! -/
lemma InL_sep_delta0 {n : ℕ} {φ : ZFCLanguage.BoundedFormula Empty (n + 1)} (hd : IsDelta0 φ)
    {A : M} (hA : InL A) (ps : Fin n → M) (hps : ∀ i, InL (ps i)) :
    ∃ B : M, InL B ∧ ∀ x : M, x ∈ₘ B ↔ x ∈ₘ A ∧ φ.Realize Empty.elim (Fin.snoc ps x) := by
  let ψ : ZFCLanguage.Formula (Fin (n + 1)) := freeFirst (k := 0) φ
  have hsep := LModel_models_axSep (M := M) n ψ
  rw [axSep, Sentence.Realize, BoundedFormula.realize_alls] at hsep
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_substVars,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff] at hsep
  let psL : Fin n → LModel M := fun i => ⟨ps i, hps i⟩
  have hψ_iff : ∀ x : LModel M, ψ.Realize (Fin.snoc psL x) ↔ φ.Realize Empty.elim (Fin.snoc ps
    x.val) := by
    intro x
    have h1 := realize_freeFirst (N := LModel M) (n := n + 1) (k := 0) φ (Fin.snoc (α :=
      fun _ => LModel M) psL x) default
    have happ : Fin.append (Fin.snoc (α := fun _ => LModel M) psL x) (default : Fin 0 → LModel M) =
        Fin.snoc (α := fun _ => LModel M) psL x := by
      funext i; rw [append_val]; simp [i.isLt]
    rw [happ] at h1
    have h2 := realize_subStructure InL φ (Fin.snoc (α := fun _ => LModel M) psL x)
    have hfn : (fun i => (Fin.snoc (α := fun _ => LModel M) psL x i).val) = Fin.snoc (α :=
      fun _ => M) ps x.val := by
      funext i; cases i using Fin.lastCases <;> simp [psL]
    rw [hfn] at h2
    have hsnocL : ∀ i : Fin (n + 1), InL (Fin.snoc (α := fun _ => M) ps x.val i) := fun i => by
      cases i using Fin.lastCases <;> simp [x.property, hps]
    exact h1.trans (h2.trans (hd.abs InL (fun _ _ => InL_trans) _ hsnocL))
  obtain ⟨B, hB_spec⟩ := hsep psL ⟨A, hA⟩
  refine ⟨B.val, B.property, fun x => ?_⟩
  constructor
  · intro hxB
    have hxL : InL x := InL_trans B.property hxB
    have h1 := (hB_spec ⟨x, hxL⟩).mp hxB
    refine ⟨h1.1, (hψ_iff ⟨x, hxL⟩).mp ?_⟩
    convert h1.2 using 1
    funext i; dsimp only [Function.comp]
    by_cases h : i.val < n <;> simp [h, snoc_val, show i.val < n + 2 by omega, show i.val < n
      + 1 by omega]
  · rintro ⟨hxA, hreal⟩
    have hxL : InL x := InL_trans hA hxA
    refine (hB_spec ⟨x, hxL⟩).mpr ⟨hxA, ?_⟩
    have h2 := (hψ_iff ⟨x, hxL⟩).mpr hreal
    convert h2 using 1
    funext i; dsimp only [Function.comp]
    by_cases h : i.val < n <;> simp [h, snoc_val, show i.val < n + 2 by omega, show i.val < n
      + 1 by omega]

/-- `InL` is closed under Replacement for EVERY `IsDelta0 φ` (functional on `A` into `InL`)! -/
lemma InL_rep_delta0 {n : ℕ} {φ : ZFCLanguage.BoundedFormula Empty (n + 2)} (hd : IsDelta0 φ)
    {A : M} (hA : InL A) (ps : Fin n → M) (hps : ∀ i, InL (ps i))
    (hfunc : ∀ x : M, x ∈ₘ A → ∀ y z : M, InL y → InL z →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) z) → y = z) :
    ∃ B : M, InL B ∧ ∀ y : M, y ∈ₘ B ↔
      InL y ∧ ∃ x : M, x ∈ₘ A ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) := by
  let ψ : ZFCLanguage.Formula (Fin (n + 2)) := freeFirst (k := 0) φ
  have hrep := LModel_models_axRep (M := M) n ψ
  rw [axRep, Sentence.Realize, BoundedFormula.realize_alls] at hrep
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    realize_memF, realize_eqF, realize_substVars,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff] at hrep
  let psL : Fin n → LModel M := fun i => ⟨ps i, hps i⟩
  have hψ_iff : ∀ (x y : LModel M),
      ψ.Realize (Fin.snoc (Fin.snoc psL x) y) ↔ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x.val)
        y.val) := by
    intro x y
    have h1 := realize_freeFirst (N := LModel M) (n := n + 2) (k := 0) φ
      (Fin.snoc (α := fun _ => LModel M) (Fin.snoc (α := fun _ => LModel M) psL x) y) default
    have happ : Fin.append (Fin.snoc (α := fun _ => LModel M) (Fin.snoc (α := fun _ => LModel M)
      psL x) y)
        (default : Fin 0 → LModel M) =
        Fin.snoc (α := fun _ => LModel M) (Fin.snoc (α := fun _ => LModel M) psL x) y := by
      funext i; rw [append_val]; simp [i.isLt]
    rw [happ] at h1
    have h2 := realize_subStructure InL φ (Fin.snoc (α := fun _ => LModel M) (Fin.snoc (α :=
      fun _ => LModel M) psL x) y)
    have hfn : (fun i => (Fin.snoc (α := fun _ => LModel M) (Fin.snoc (α := fun _ => LModel M) psL
      x) y i).val) =
        Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps x.val) y.val := by
      funext i; cases i using Fin.lastCases with
      | last => simp
      | cast j => cases j using Fin.lastCases <;> simp [psL]
    rw [hfn] at h2
    have hsnocL : ∀ i : Fin (n + 2), InL (Fin.snoc (α := fun _ => M) (Fin.snoc (α :=
      fun _ => M) ps x.val) y.val i) := fun i => by
      cases i using Fin.lastCases with
      | last => simp [y.property]
      | cast j => cases j using Fin.lastCases <;> simp [x.property, hps]
    exact h1.trans (h2.trans (hd.abs InL (fun _ _ => InL_trans) _ hsnocL))
  have hfuncL : ∀ a : LModel M, a.val ∈ₘ A → ∀ y z : LModel M,
      ψ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc psL ⟨A, hA⟩) a) y) z ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then ⟨i.val, by omega⟩
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) ∧
      ψ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc psL ⟨A, hA⟩) a) y) z ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then ⟨i.val, by omega⟩
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 3, by omega⟩) →
      y = z := by
    intro a ha y z ⟨h1, h2⟩
    have h1' : ψ.Realize (Fin.snoc (Fin.snoc psL a) y) := by
      convert h1 using 1; funext i; dsimp only [Function.comp]
      split_ifs with hlt heq
      · simp [snoc_val, hlt, show i.val < n + 3 by omega, show i.val < n + 2 by omega,
          show i.val < n + 1 by omega]
      · simp [snoc_val, heq]
      · have hi : i.val = n + 1 := by omega
        simp [snoc_val, hi, show n + 2 < n + 3 by omega]
    have h2' : ψ.Realize (Fin.snoc (Fin.snoc psL a) z) := by
      convert h2 using 1; funext i; dsimp only [Function.comp]
      split_ifs with hlt heq
      · simp [snoc_val, hlt, show i.val < n + 3 by omega, show i.val < n + 2 by omega,
          show i.val < n + 1 by omega]
      · simp [snoc_val, heq]
      · have hi : i.val = n + 1 := by omega
        simp [snoc_val, hi]
    exact Subtype.ext (hfunc a.val ha y.val z.val y.property z.property
      ((hψ_iff a y).mp h1') ((hψ_iff a z).mp h2'))
  obtain ⟨B, hB_spec⟩ := hrep psL ⟨A, hA⟩ hfuncL
  refine ⟨B.val, B.property, fun y => ?_⟩
  constructor
  · intro hyB
    have hyL : InL y := InL_trans B.property hyB
    obtain ⟨x, hxA, hxψ⟩ := (hB_spec ⟨y, hyL⟩).mp hyB
    have hψ' : ψ.Realize (Fin.snoc (Fin.snoc psL x) ⟨y, hyL⟩) := by
      convert hxψ using 1; funext i; dsimp only [Function.comp]
      split_ifs with hlt heq
      · simp [snoc_val, hlt, show i.val < n + 3 by omega, show i.val < n + 2 by omega,
          show i.val < n + 1 by omega]
      · simp [snoc_val, heq]
      · have hi : i.val = n + 1 := by omega
        simp [snoc_val, hi, show n + 2 < n + 3 by omega]
    exact ⟨hyL, x.val, hxA, (hψ_iff x ⟨y, hyL⟩).mp hψ'⟩
  · rintro ⟨hyL, x, hxA, hreal⟩
    refine (hB_spec ⟨y, hyL⟩).mpr ⟨⟨x, InL_trans hA hxA⟩, hxA, ?_⟩
    have hψ' := (hψ_iff ⟨x, InL_trans hA hxA⟩ ⟨y, hyL⟩).mpr hreal
    convert hψ' using 1; funext i; dsimp only [Function.comp]
    split_ifs with hlt heq
    · simp [snoc_val, hlt, show i.val < n + 3 by omega, show i.val < n + 2 by omega, show i.val < n
      + 1 by omega]
    · simp [snoc_val, heq]
    · have hi : i.val = n + 1 := by omega
      simp [snoc_val, hi, show n + 2 < n + 3 by omega]

end InLClosure

/-! ### 3. Explicit Δ₀ Primitives -/

/-- `xs 0 = ∅ₘ`. -/
def emptyD : ZFCLanguage.BoundedFormula Empty 1 := ballF 0 .falsum
lemma isDelta0_emptyD : IsDelta0 emptyD := IsDelta0.ball 0 IsDelta0.falsum

/-- `xs 0 ⊆ₘ xs 1`. -/
def subD : ZFCLanguage.BoundedFormula Empty 2 := ballF 0 (memF 2 1)
lemma isDelta0_subD : IsDelta0 subD := IsDelta0.ball 0 (IsDelta0.memF 2 1)

/-- `xs 0 = singM (xs 1)`. -/
def singD : ZFCLanguage.BoundedFormula Empty 2 := memF 1 0 ⊓ ballF 0 (eqF 2 1)
lemma isDelta0_singD : IsDelta0 singD := IsDelta0.and (IsDelta0.memF 1 0) (IsDelta0.ball 0
  (IsDelta0.eqF 2 1))

/-- `xs 0 = pairM (xs 1) (xs 2)`. -/
def pairD : ZFCLanguage.BoundedFormula Empty 3 :=
  memF 1 0 ⊓ (memF 2 0 ⊓ ballF 0 (eqF 3 1 ⊔ eqF 3 2))
lemma isDelta0_pairD : IsDelta0 pairD :=
  IsDelta0.and (IsDelta0.memF 1 0)
    (IsDelta0.and (IsDelta0.memF 2 0) (IsDelta0.ball 0 (IsDelta0.or (IsDelta0.eqF 3 1)
      (IsDelta0.eqF 3 2))))

/-- `xs 0 = opairM (xs 1) (xs 2)` (100% Δ₀: `s₁, s₂` are bounded by `xs 0`!). -/
def opairD : ZFCLanguage.BoundedFormula Empty 3 :=
  bexF 0 (bexF 0 (relabelVars ![3, 1] singD ⊓ (relabelVars ![4, 1, 2] pairD ⊓ relabelVars ![0, 3,
    4] pairD)))
lemma isDelta0_opairD : IsDelta0 opairD :=
  IsDelta0.bex 0 (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_singD)
    (IsDelta0.and (IsDelta0.relabel _ isDelta0_pairD) (IsDelta0.relabel _ isDelta0_pairD))))

/-- `opairM (xs 1) (xs 2) ∈ₘ xs 0`. -/
def memOpairD : ZFCLanguage.BoundedFormula Empty 3 := bexF 0 (relabelVars ![3, 1, 2] opairD)
lemma isDelta0_memOpairD : IsDelta0 memOpairD := IsDelta0.bex 0 (IsDelta0.relabel _ isDelta0_opairD)

/-- `xs 0 = xs 1 ∪ₘ xs 2`. -/
def unionD : ZFCLanguage.BoundedFormula Empty 3 :=
  relabelVars ![1, 0] subD ⊓ (relabelVars ![2, 0] subD ⊓ ballF 0 (memF 3 1 ⊔ memF 3 2))
lemma isDelta0_unionD : IsDelta0 unionD :=
  IsDelta0.and (IsDelta0.relabel _ isDelta0_subD)
    (IsDelta0.and (IsDelta0.relabel _ isDelta0_subD) (IsDelta0.ball 0 (IsDelta0.or (IsDelta0.memF
      3 1) (IsDelta0.memF 3 2))))

/-- `xs 0 = xs 1 \ₘ xs 2`. -/
def sdiffD : ZFCLanguage.BoundedFormula Empty 3 :=
  ballF 0 (memF 3 1 ⊓ ∼ (memF 3 2)) ⊓ ballF 1 ((∼ (memF 3 2)) ⟹ memF 3 0)
lemma isDelta0_sdiffD : IsDelta0 sdiffD :=
  IsDelta0.and (IsDelta0.ball 0 (IsDelta0.and (IsDelta0.memF 3 1) (IsDelta0.not (IsDelta0.memF 3
    2))))
    (IsDelta0.ball 1 (IsDelta0.imp (IsDelta0.not (IsDelta0.memF 3 2)) (IsDelta0.memF 3 0)))

/-- `xs 0 = xs 1 ∩ₘ xs 2`. -/
def interD : ZFCLanguage.BoundedFormula Empty 3 :=
  ballF 0 (memF 3 1 ⊓ memF 3 2) ⊓ ballF 1 (memF 3 2 ⟹ memF 3 0)
lemma isDelta0_interD : IsDelta0 interD :=
  IsDelta0.and (IsDelta0.ball 0 (IsDelta0.and (IsDelta0.memF 3 1) (IsDelta0.memF 3 2)))
    (IsDelta0.ball 1 (IsDelta0.imp (IsDelta0.memF 3 2) (IsDelta0.memF 3 0)))

/-- `xs 0 = insertM (xs 1) (xs 2)`. -/
def insertD : ZFCLanguage.BoundedFormula Empty 3 :=
  memF 1 0 ⊓ (relabelVars ![2, 0] subD ⊓ ballF 0 (eqF 3 1 ⊔ memF 3 2))
lemma isDelta0_insertD : IsDelta0 insertD :=
  IsDelta0.and (IsDelta0.memF 1 0)
    (IsDelta0.and (IsDelta0.relabel _ isDelta0_subD) (IsDelta0.ball 0 (IsDelta0.or (IsDelta0.eqF 3
      1) (IsDelta0.memF 3 2))))

/-- `xs 0 = sUnionM (xs 1)`. -/
def sUnionD : ZFCLanguage.BoundedFormula Empty 2 :=
  ballF 0 (bexF 1 (memF 2 3)) ⊓ ballF 1 (ballF 2 (memF 3 0))
lemma isDelta0_sUnionD : IsDelta0 sUnionD :=
  IsDelta0.and (IsDelta0.ball 0 (IsDelta0.bex 1 (IsDelta0.memF 2 3)))
    (IsDelta0.ball 1 (IsDelta0.ball 2 (IsDelta0.memF 3 0)))

/-- `xs 0 = succOrdM (xs 1)`. -/
def succOrdD : ZFCLanguage.BoundedFormula Empty 2 := relabelVars ![0, 1, 1] insertD
lemma isDelta0_succOrdD : IsDelta0 succOrdD := IsDelta0.relabel _ isDelta0_insertD

/-- `xs 0 = xs 1 ×ₘ xs 2`. -/
def prodD : ZFCLanguage.BoundedFormula Empty 3 :=
  ballF 0 (bexF 1 (bexF 2 (relabelVars ![3, 4, 5] opairD))) ⊓
  ballF 1 (ballF 2 (relabelVars ![0, 3, 4] memOpairD))
lemma isDelta0_prodD : IsDelta0 prodD :=
  IsDelta0.and (IsDelta0.ball 0 (IsDelta0.bex 1 (IsDelta0.bex 2 (IsDelta0.relabel _
    isDelta0_opairD))))
    (IsDelta0.ball 1 (IsDelta0.ball 2 (IsDelta0.relabel _ isDelta0_memOpairD)))

/-- `IsFuncM (xs 0) (xs 1) (xs 2)`. -/
def isFuncD : ZFCLanguage.BoundedFormula Empty 3 :=
  ballF 0 (bexF 1 (bexF 2 (relabelVars ![3, 4, 5] opairD))) ⊓
  ballF 1 (bexF 2 (relabelVars ![0, 3, 4] memOpairD ⊓ ballF 2 (relabelVars ![0, 3, 5] memOpairD ⟹
    eqF 5 4)))
lemma isDelta0_isFuncD : IsDelta0 isFuncD :=
  IsDelta0.and (IsDelta0.ball 0 (IsDelta0.bex 1 (IsDelta0.bex 2 (IsDelta0.relabel _
    isDelta0_opairD))))
    (IsDelta0.ball 1 (IsDelta0.bex 2 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
      (IsDelta0.ball 2 (IsDelta0.imp (IsDelta0.relabel _ isDelta0_memOpairD) (IsDelta0.eqF 5 4))))))

/-- `IsOrdinalM (xs 0)`. -/
def isOrdinalD : ZFCLanguage.BoundedFormula Empty 1 :=
  ballF 0 (ballF 1 (memF 2 0)) ⊓
  (ballF 0 (∼ (memF 1 1)) ⊓
    (ballF 0 (ballF 0 (ballF 0 ((memF 1 2 ⊓ memF 2 3) ⟹ memF 1 3))) ⊓
     ballF 0 (ballF 0 (memF 1 2 ⊔ (eqF 1 2 ⊔ memF 2 1)))))
lemma isDelta0_isOrdinalD : IsDelta0 isOrdinalD :=
  IsDelta0.and (IsDelta0.ball 0 (IsDelta0.ball 1 (IsDelta0.memF 2 0)))
    (IsDelta0.and (IsDelta0.ball 0 (IsDelta0.not (IsDelta0.memF 1 1)))
      (IsDelta0.and (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.ball 0
          (IsDelta0.imp (IsDelta0.and (IsDelta0.memF 1 2) (IsDelta0.memF 2 3)) (IsDelta0.memF 1
            3)))))
        (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.or (IsDelta0.memF 1 2) (IsDelta0.or
          (IsDelta0.eqF 1 2) (IsDelta0.memF 2 1)))))))

/-- `IsLimitOrdM (xs 0)`. -/
def isLimitOrdD : ZFCLanguage.BoundedFormula Empty 1 :=
  isOrdinalD ⊓ (bexF 0 (eqF 1 1) ⊓ ballF 0 (bexF 0 (memF 1 2)))
lemma isDelta0_isLimitOrdD : IsDelta0 isLimitOrdD :=
  IsDelta0.and isDelta0_isOrdinalD
    (IsDelta0.and (IsDelta0.bex 0 (IsDelta0.eqF 1 1)) (IsDelta0.ball 0 (IsDelta0.bex 0
      (IsDelta0.memF 1 2))))

/-- `xs 0 = omegaM M`. -/
def isOmegaD : ZFCLanguage.BoundedFormula Empty 1 :=
  isLimitOrdD ⊓ ballF 0 (∼ (relabelVars ![1] isLimitOrdD))
lemma isDelta0_isOmegaD : IsDelta0 isOmegaD :=
  IsDelta0.and isDelta0_isLimitOrdD (IsDelta0.ball 0 (IsDelta0.not (IsDelta0.relabel _
    isDelta0_isLimitOrdD)))

section RealizeD0

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

lemma realize_emptyD (a : M) : emptyD.Realize Empty.elim ![a] ↔ a = emptyM M := by
  simp only [emptyD, realize_ballF, eq_emptyM_iff]; rfl

omit hM in
lemma realize_subD (a b : M) : subD.Realize Empty.elim ![a, b] ↔ a ⊆ₘ b := by
  simp only [subD, realize_ballF, realize_memF]; rfl

lemma realize_singD (s a : M) : singD.Realize Empty.elim ![s, a] ↔ s = singM a := by
  simp only [singD, BoundedFormula.realize_inf, realize_memF, realize_ballF, realize_eqF]
  constructor
  · rintro ⟨has, hall⟩; exact extM fun z => ⟨fun hz => mem_singM.mpr (hall z hz), fun hz =>
    (mem_singM.mp hz) ▸ has⟩
  · rintro rfl; exact ⟨mem_singM.mpr rfl, fun z hz => mem_singM.mp hz⟩

lemma realize_pairD (p a b : M) : pairD.Realize Empty.elim ![p, a, b] ↔ p = pairM a b := by
  simp only [pairD, BoundedFormula.realize_inf, realize_memF, realize_ballF,
    BoundedFormula.realize_sup, realize_eqF]
  constructor
  · rintro ⟨ha, hb, hall⟩
    exact extM fun z => ⟨fun hz => mem_pairM.mpr (hall z hz), fun hz => (mem_pairM.mp hz).elim
      (· ▸ ha) (· ▸ hb)⟩
  · rintro rfl
    exact ⟨mem_pairM.mpr (Or.inl rfl), mem_pairM.mpr (Or.inr rfl), fun z hz => mem_pairM.mp hz⟩

lemma realize_opairD (p a b : M) : opairD.Realize Empty.elim ![p, a, b] ↔ p = opairM a b := by
  simp only [opairD, realize_bexF, BoundedFormula.realize_inf, realize_relabelVars]
  constructor
  · rintro ⟨s₁, _, s₂, _, hs₁, hs₂, hp⟩
    have h1 : s₁ = singM a := (realize_singD s₁ a).mp (by
      convert hs₁ using 1; funext i; fin_cases i <;> rfl)
    have h2 : s₂ = pairM a b := (realize_pairD s₂ a b).mp (by
      convert hs₂ using 1; funext i; fin_cases i <;> rfl)
    have h3 : p = pairM s₁ s₂ := (realize_pairD p s₁ s₂).mp (by
      convert hp using 1; funext i; fin_cases i <;> rfl)
    rw [h3, h1, h2]; rfl
  · rintro rfl
    refine ⟨singM a, mem_pairM.mpr (Or.inl rfl), pairM a b, mem_pairM.mpr (Or.inr rfl), ?_, ?_, ?_⟩
    · convert (realize_singD (singM a) a).mpr rfl using 1; funext i; fin_cases i <;> rfl
    · convert (realize_pairD (pairM a b) a b).mpr rfl using 1
      funext i; fin_cases i <;> rfl
    · convert (realize_pairD (opairM a b) (singM a) (pairM a b)).mpr rfl using 1
      funext i; fin_cases i <;> rfl

lemma realize_memOpairD (r a b : M) : memOpairD.Realize Empty.elim ![r, a, b] ↔ opairM a b ∈ₘ r :=
  by
  simp only [memOpairD, realize_bexF, realize_relabelVars]
  constructor
  · rintro ⟨p, hpr, hp⟩
    have hpeq : p = opairM a b := (realize_opairD p a b).mp (by
      convert hp using 1; funext i; fin_cases i <;> rfl)
    exact hpeq ▸ hpr
  · intro hr
    refine ⟨opairM a b, hr, ?_⟩
    convert (realize_opairD (opairM a b) a b).mpr rfl using 1
    funext i; fin_cases i <;> rfl

lemma realize_unionD (u a b : M) : unionD.Realize Empty.elim ![u, a, b] ↔ u = (a ∪ₘ b) := by
  simp only [unionD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    BoundedFormula.realize_sup, realize_memF]
  constructor
  · rintro ⟨h1, h2, hall⟩
    have ha : a ⊆ₘ u := (realize_subD a u).mp (by convert h1 using 1; funext i; fin_cases i <;> rfl)
    have hb : b ⊆ₘ u := (realize_subD b u).mp (by convert h2 using 1; funext i; fin_cases i <;> rfl)
    exact extM fun z => ⟨fun hz => mem_unionM.mpr (hall z hz), fun hz => (mem_unionM.mp hz).elim
      (ha z) (hb z)⟩
  · rintro rfl
    refine ⟨?_, ?_, fun z hz => mem_unionM.mp hz⟩
    · convert (realize_subD a (a ∪ₘ b)).mpr (fun _ h => mem_unionM.mpr (Or.inl h)) using 1
      funext i; fin_cases i <;> rfl
    · convert (realize_subD b (a ∪ₘ b)).mpr (fun _ h => mem_unionM.mpr (Or.inr h)) using 1
      funext i; fin_cases i <;> rfl

lemma realize_sdiffD (d a b : M) : sdiffD.Realize Empty.elim ![d, a, b] ↔ d = (a \ₘ b) := by
  simp only [sdiffD, BoundedFormula.realize_inf, realize_ballF, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, realize_memF]
  constructor
  · rintro ⟨h1, h2⟩; exact extM fun z => ⟨fun hz => mem_sdiffM.mpr (h1 z hz), fun hz => h2 z
    (mem_sdiffM.mp hz).1 (mem_sdiffM.mp hz).2⟩
  · rintro rfl; exact ⟨fun z hz => mem_sdiffM.mp hz, fun z ha hnb => mem_sdiffM.mpr ⟨ha, hnb⟩⟩

lemma realize_interD (i a b : M) : interD.Realize Empty.elim ![i, a, b] ↔ i = (a ∩ₘ b) := by
  simp only [interD, BoundedFormula.realize_inf, realize_ballF, BoundedFormula.realize_imp,
    realize_memF]
  constructor
  · rintro ⟨h1, h2⟩; exact extM fun z => ⟨fun hz => mem_interM.mpr (h1 z hz), fun hz => h2 z
    (mem_interM.mp hz).1 (mem_interM.mp hz).2⟩
  · rintro rfl; exact ⟨fun z hz => mem_interM.mp hz, fun z ha hb => mem_interM.mpr ⟨ha, hb⟩⟩

lemma realize_insertD (u a b : M) : insertD.Realize Empty.elim ![u, a, b] ↔ u = insertM a b := by
  simp only [insertD, BoundedFormula.realize_inf, realize_memF, realize_relabelVars, realize_ballF,
    BoundedFormula.realize_sup, realize_eqF]
  constructor
  · rintro ⟨ha, hsub, hall⟩
    have hb : b ⊆ₘ u := (realize_subD b u).mp (by
      convert hsub using 1
      funext i
      fin_cases i <;> rfl)
    exact extM fun z => ⟨fun hz => mem_insertM.mpr (hall z hz), fun hz => (mem_insertM.mp hz).elim
      (· ▸ ha) (hb z)⟩
  · rintro rfl
    refine ⟨mem_insertM.mpr (Or.inl rfl), ?_, fun z hz => mem_insertM.mp hz⟩
    convert (realize_subD b (insertM a b)).mpr (fun _ h => mem_insertM.mpr (Or.inr h)) using 1
    funext i; fin_cases i <;> rfl

lemma realize_sUnionD (u a : M) : sUnionD.Realize Empty.elim ![u, a] ↔ u = sUnionM a := by
  simp only [sUnionD, BoundedFormula.realize_inf, realize_ballF, realize_bexF, realize_memF]
  constructor
  · rintro ⟨h1, h2⟩
    exact extM fun z => ⟨fun hz => mem_sUnionM.mpr (h1 z hz), fun hz => by
      rcases mem_sUnionM.mp hz with ⟨y, hya, hzy⟩; exact h2 y hya z hzy⟩
  · rintro rfl; exact ⟨fun z hz => mem_sUnionM.mp hz, fun y hya z hzy => mem_sUnionM.mpr ⟨y, hya,
    hzy⟩⟩

lemma realize_succOrdD (s a : M) : succOrdD.Realize Empty.elim ![s, a] ↔ s = succOrdM a := by
  rw [succOrdD, realize_relabelVars]
  have h := realize_insertD (M := M) s a a
  have heq : (![s, a] ∘ ![0, 1, 1]) = ![s, a, a] := by
    funext i; fin_cases i <;> rfl
  rw [heq]; exact h

lemma realize_prodD (P A B : M) : prodD.Realize Empty.elim ![P, A, B] ↔ P = (A ×ₘ B) := by
  simp only [prodD, BoundedFormula.realize_inf, realize_ballF, realize_bexF, realize_relabelVars]
  constructor
  · rintro ⟨h1, h2⟩
    apply extM; intro p
    rw [mem_prodM]
    constructor
    · intro hp
      obtain ⟨a, ha, b, hb, hpeq⟩ := h1 p hp
      have hpeq' : p = opairM a b := (realize_opairD p a b).mp (by
        convert hpeq using 1; funext i; fin_cases i <;> rfl)
      exact ⟨a, ha, b, hb, hpeq'⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact (realize_memOpairD P a b).mp (by
        convert h2 a ha b hb using 1; funext i; fin_cases i <;> rfl)
  · rintro rfl
    refine ⟨fun p hp => ?_, fun a ha b hb => ?_⟩
    · rcases mem_prodM.mp hp with ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      convert (realize_opairD (opairM a b) a b).mpr rfl using 1
      funext i; fin_cases i <;> rfl
    · convert (realize_memOpairD (A ×ₘ B) a b).mpr (opairM_mem_prodM.mpr ⟨ha, hb⟩) using 1
      funext i; fin_cases i <;> rfl

lemma realize_isFuncD (f X Y : M) : isFuncD.Realize Empty.elim ![f, X, Y] ↔ IsFuncM f X Y := by
  simp only [isFuncD, BoundedFormula.realize_inf, realize_ballF, realize_bexF, realize_relabelVars,
    BoundedFormula.realize_imp, realize_eqF]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · obtain ⟨a, ha, b, hb, hpeq⟩ := h1 p hp
      have hpeq' : p = opairM a b := (realize_opairD p a b).mp (by
        convert hpeq using 1; funext i; fin_cases i <;> rfl)
      exact hpeq' ▸ opairM_mem_prodM.mpr ⟨ha, hb⟩
    · obtain ⟨b, hb, hmem, huniq⟩ := h2 x hx
      have hmem' : opairM x b ∈ₘ f := (realize_memOpairD f x b).mp (by
        convert hmem using 1; funext i; fin_cases i <;> rfl)
      refine ⟨b, hb, hmem', fun b' hb' => ?_⟩
      have hb'Y : b' ∈ₘ Y := by
        obtain ⟨a', _, b'', hb''Y, heq⟩ := h1 (opairM x b') hb'
        have hpeq' : opairM x b' = opairM a' b'' := (realize_opairD _ a' b'').mp (by
          convert heq using 1; funext i; fin_cases i <;> rfl)
        exact (opairM_inj hpeq').2 ▸ hb''Y
      exact huniq b' hb'Y ((realize_memOpairD f x b').mpr hb' |> fun h => by
        convert h using 1; funext i; fin_cases i <;> rfl)
  · intro hf
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      convert (realize_opairD (opairM a b) a b).mpr rfl using 1
      funext i; fin_cases i <;> rfl
    · obtain ⟨b, hb, hxb, huniq⟩ := hf.2 x hx
      refine ⟨b, hb, ?_, fun b' _ hb' => huniq b' ((realize_memOpairD f x b').mp (by
        convert hb' using 1; funext i; fin_cases i <;> rfl))⟩
      convert (realize_memOpairD f x b).mpr hxb using 1
      funext i; fin_cases i <;> rfl

omit hM in
lemma realize_isOrdinalD (α : M) : isOrdinalD.Realize Empty.elim ![α] ↔ IsOrdinalM α := by
  simp only [isOrdinalD, BoundedFormula.realize_inf, realize_ballF, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_memF, realize_eqF]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall₂_congr fun _ _ => forall₂_congr fun _ _ => forall₂_congr fun _ _ => and_imp) Iff.rfl))

omit hM in
lemma realize_isLimitOrdD (α : M) : isLimitOrdD.Realize Empty.elim ![α] ↔ IsLimitOrdM α := by
  simp only [isLimitOrdD, BoundedFormula.realize_inf, realize_isOrdinalD, realize_bexF,
    realize_ballF, realize_eqF, realize_memF]
  exact and_congr Iff.rfl (and_congr ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha,
    trivial⟩⟩ Iff.rfl)

lemma realize_isOmegaD (w : M) : isOmegaD.Realize Empty.elim ![w] ↔ w = omegaM M := by
  simp only [isOmegaD, BoundedFormula.realize_inf, realize_isLimitOrdD, realize_ballF,
    BoundedFormula.realize_not, realize_relabelVars]
  constructor
  · rintro ⟨hlim, hmin⟩
    have hmin' : ∀ u : M, u ∈ₘ w → ¬ IsLimitOrdM u := fun u hu hl => by
      apply hmin u hu
      have h := (realize_isLimitOrdD u).mpr hl
      convert h using 1; funext i; fin_cases i; rfl
    rcases ord_trichotomy hlim.1 omegaM_isOrdinal with hlt | heq | hgt
    · exact (omegaM_minimal hlt hlim).elim
    · exact heq
    · exact (hmin' (omegaM M) hgt omegaM_isLimitOrd).elim
  · rintro rfl
    refine ⟨omegaM_isLimitOrd, fun u hu hl => omegaM_minimal hu ((realize_isLimitOrdD u).mp ?_)⟩
    convert hl using 1; funext i; fin_cases i; rfl

/-- Basic closure of `InL` under ordered pairs, unions, products, and differences. -/
lemma InL_sing {a : M} (ha : InL a) : InL (singM a) := InL_pair ha ha
lemma InL_opair {a b : M} (ha : InL a) (hb : InL b) : InL (opairM a b) := InL_pair (InL_sing ha)
  (InL_pair ha hb)
lemma InL_union {a b : M} (ha : InL a) (hb : InL b) : InL (a ∪ₘ b) := InL_sUnion (InL_pair ha hb)
lemma InL_insert {a b : M} (ha : InL a) (hb : InL b) : InL (insertM a b) := InL_union
  (InL_sing ha) hb

lemma InL_prod {A B : M} (hA : InL A) (hB : InL B) : InL (A ×ₘ B) := by
  -- `A ×ₘ B ⊆ P_L(P_L(A ∪ₘ B))` via `InL_powerset_L` + `InL_sep_delta0`!
  obtain ⟨P₁, hP₁L, hP₁⟩ := InL_powerset_L (InL_union hA hB)
  obtain ⟨P₂, hP₂L, hP₂⟩ := InL_powerset_L hP₁L
  -- `bexF 0 (bexF 1 (relabelVars ![2, 3, 4] opairD))` has free vars `0=A, 1=B, 2=p`!
  let φ_prod : ZFCLanguage.BoundedFormula Empty 3 :=
    bexF 0 (bexF 1 (relabelVars ![2, 3, 4] opairD))
  have hd : IsDelta0 φ_prod := IsDelta0.bex 0 (IsDelta0.bex 1 (IsDelta0.relabel _ isDelta0_opairD))
  obtain ⟨C, hCL, hC⟩ := InL_sep_delta0 hd hP₂L ![A, B] (by
    intro i
    fin_cases i
    · exact hA
    · exact hB)
  have hC_eq : C = (A ×ₘ B) := by
    apply extM; intro p
    rw [hC p, mem_prodM]
    simp only [φ_prod, realize_bexF, realize_relabelVars]
    constructor
    · rintro ⟨_, a, ha, b, hb, hp⟩
      exact ⟨a, ha, b, hb, (realize_opairD p a b).mp (by
        convert hp using 1; funext i; fin_cases i <;> rfl)⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      have haL : InL a := InL_trans hA ha
      have hbL : InL b := InL_trans hB hb
      have hpP₂ : opairM a b ∈ₘ P₂ := (hP₂ _).mpr ⟨InL_opair haL hbL, fun z hz => by
        rcases mem_pairM.mp hz with rfl | rfl
        · exact (hP₁ _).mpr ⟨InL_sing haL, fun w hw => mem_unionM.mpr (Or.inl ((mem_singM.mp hw) ▸
          ha))⟩
        · exact (hP₁ _).mpr ⟨InL_pair haL hbL, fun w hw => (mem_pairM.mp hw).elim
            (fun h => mem_unionM.mpr (Or.inl (h ▸ ha))) (fun h => mem_unionM.mpr (Or.inr
              (h ▸ hb)))⟩⟩
      refine ⟨hpP₂, a, ha, b, hb, ?_⟩
      convert (realize_opairD (opairM a b) a b).mpr rfl using 1
      funext i; fin_cases i <;> rfl
  exact hC_eq ▸ hCL

end RealizeD0

end Constructible
end Erdos1127
