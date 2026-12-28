/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Model.Bridge

/-!
# Relativized Satisfaction, Submodel Isomorphisms, and Skolem Functions in `M ⊨ ZFC`

For any model `M ⊨ ZFC`, this module defines:
1. `realizeInP P φ xs`: relativization of a Mathlib `ZFCLanguage.BoundedFormula Empty n` to an
arbitrary
   predicate (class) `P : M → Prop`, and `realizeInM U φ xs := realizeInP (· ∈ₘ U) φ xs`.
2. `def_realizeInP` / `def_realizeInM`: every relativized formula is `Definable M`.
3. `realizeInM_iso`: any `∈ₘ`-isomorphism `π : H ≃ₘ T` preserves `realizeInM` for all formulas.
4. `IsWellOrderM U R` and canonical Skolem functions `skolemOpM` picking the `R`-least witness
   in `U`, plus the Tarski–Vaught criterion `tarski_vaught_hull` for `hullM U Ops A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Relativized Satisfaction `realizeInP` and `realizeInM` -/

/-- Extract the bound variable index from any `ZFCLanguage.Term (Empty ⊕ Fin n)`. -/
def termVarIdx {n : ℕ} : ZFCLanguage.Term (Empty ⊕ Fin n) → Fin n
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => i
  | .func f _ => PEmpty.elim f

/-- Relativization of a `ZFCLanguage.BoundedFormula Empty n` to a class `P : M → Prop`. -/
def realizeInP (P : M → Prop) : ∀ {n : ℕ}, ZFCLanguage.BoundedFormula Empty n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, xs => xs (termVarIdx t₁) = xs (termVarIdx t₂)
  | _, .rel (l := 2) _ ts, xs => xs (termVarIdx (ts 0)) ∈ₘ xs (termVarIdx (ts 1))
  | _, .rel (l := 0) r _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _, _ => PEmpty.elim r
  | _, .imp φ ψ, xs => realizeInP P φ xs → realizeInP P ψ xs
  | _, .all φ, xs => ∀ y : M, P y → realizeInP P φ (Fin.snoc xs y)

/-- Relativization of a `ZFCLanguage.BoundedFormula Empty n` to an internal set `U : M`. -/
def realizeInM (U : M) {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) (xs : Fin n → M) : Prop :=
  realizeInP (fun x => x ∈ₘ U) φ xs

/-- The `ZFCLanguage.Structure` on `{x : M // P x}` induced by `∈ₘ`. -/
@[implicit_reducible]
def subStructure (P : M → Prop) : ZFCLanguage.Structure {x : M // P x} where
  funMap := fun f => PEmpty.elim f
  RelMap := fun {n} r xs =>
    match n, r with
    | 2, _ => (xs 0).val ∈ₘ (xs 1).val
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | _ + 3, r => PEmpty.elim r

omit hM in
lemma term_realize_subStructure (P : M → Prop) {n : ℕ}
    (t : ZFCLanguage.Term (Empty ⊕ Fin n)) (xs : Fin n → {x : M // P x}) :
    @Term.realize ZFCLanguage {x : M // P x} (subStructure P) (Empty ⊕ Fin n)
      (Sum.elim Empty.elim xs) t = xs (termVarIdx t) := by
  cases t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact PEmpty.elim f

omit hM in
lemma realize_subStructure (P : M → Prop) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) (xs : Fin n → {x : M // P x}),
      @BoundedFormula.Realize ZFCLanguage {x : M // P x} (subStructure P) Empty n φ Empty.elim xs ↔
        realizeInP P φ (fun i => (xs i).val)
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
      change @Term.realize ZFCLanguage {x :
        M // P x} (subStructure P) _ (Sum.elim Empty.elim xs) t₁ =
        @Term.realize ZFCLanguage {x : M // P x} (subStructure P) _ (Sum.elim Empty.elim xs) t₂ ↔ _
      rw [term_realize_subStructure, term_realize_subStructure, Subtype.ext_iff]
      rfl
  | _, .rel (l := 2) r ts, xs => by
      change (subStructure P).RelMap r
        (fun i => @Term.realize ZFCLanguage {x :
          M // P x} (subStructure P) _ (Sum.elim Empty.elim xs)
          (ts i)) ↔ _
      simp only [term_realize_subStructure, realizeInP]
      rfl
  | _, .rel (l := 0) r _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _, _ => PEmpty.elim r
  | _, .imp φ ψ, xs =>
      imp_congr (realize_subStructure P φ xs) (realize_subStructure P ψ xs)
  | _, .all φ, xs => by
      change (∀ a : {x : M // P x},
        @BoundedFormula.Realize ZFCLanguage {x : M // P x} (subStructure P) Empty _ φ Empty.elim
          (Fin.snoc xs a)) ↔
        ∀ y : M, P y → realizeInP P φ (Fin.snoc (fun i => (xs i).val) y)
      constructor
      · intro h y hy
        have h' := (realize_subStructure P φ (Fin.snoc (α := fun _ => {x : M // P x}) xs ⟨y,
          hy⟩)).mp (h ⟨y, hy⟩)
        have heq : (fun i => (Fin.snoc (α := fun _ => {x : M // P x}) xs ⟨y, hy⟩ i).val) =
            Fin.snoc (α := fun _ => M) (fun i => (xs i).val) y := by
          funext i; cases i using Fin.lastCases <;> simp
        rwa [heq] at h'
      · intro h a
        have heq : (fun i => (Fin.snoc (α := fun _ => {x : M // P x}) xs a i).val) =
            Fin.snoc (α := fun _ => M) (fun i => (xs i).val) a.val := by
          funext i; cases i using Fin.lastCases <;> simp
        exact (realize_subStructure P φ (Fin.snoc (α := fun _ => {x : M // P x}) xs a)).mpr
          (heq.symm ▸ h a.val a.property)

omit hM in
lemma def_realizeInP {P : M → Prop} (hP : Def1 M P) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n), Definable M (realizeInP P φ)
  | _, .falsum => Definable.false
  | _, .equal t₁ t₂ => Definable.eq (termVarIdx t₁) (termVarIdx t₂)
  | _, .rel (l := 2) _ ts => Definable.mem (termVarIdx (ts 0)) (termVarIdx (ts 1))
  | _, .rel (l := 0) r _ => PEmpty.elim r
  | _, .rel (l := 1) r _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _ => PEmpty.elim r
  | _, .imp φ ψ => (def_realizeInP hP φ).imp (def_realizeInP hP ψ)
  | n, .all φ => by
      have hsub : Definable M (realizeInP P φ) := def_realizeInP hP φ
      have hmem : Definable M (fun xs : Fin (n + 1) → M => P (xs (Fin.last n))) :=
        (Definable.reindex (g := fun _ : Fin 1 => Fin.last n) hP).iff_of_equiv fun _ => Iff.rfl
      exact (Definable.all (hmem.imp hsub)).iff_of_equiv fun xs => by
        simp only [realizeInP, Fin.snoc_last]

omit hM in
lemma def_realizeInM (U : M) {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) :
    Definable M (realizeInM U φ) :=
  def_realizeInP (Def1.mem_const U) φ

/-! ### 2. Isomorphism Invariance of `realizeInM` -/

omit hM in
lemma snoc_mem {n : ℕ} {U : M} {xs : Fin n → M} {y : M} (hxs : ∀ i, xs i ∈ₘ U) (hy : y ∈ₘ U) :
    ∀ i : Fin (n + 1), Fin.snoc (α := fun _ => M) xs y i ∈ₘ U := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hy
  | cast j => simpa using hxs j

/-- Any `∈ₘ`-isomorphism `π : H ≃ₘ T` preserves `realizeInM` for all formulas. -/
lemma realizeInM_iso {H T π : M} (hbij : IsBijM π H T)
    (hmem : ∀ x y : M, x ∈ₘ H → y ∈ₘ H → (x ∈ₘ y ↔ (π ⬝ₘ x) ∈ₘ (π ⬝ₘ y))) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) (xs : Fin n → M),
      (∀ i, xs i ∈ₘ H) →
      (realizeInM H φ xs ↔ realizeInM T φ (fun i => π ⬝ₘ xs i))
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, xs, hxs => by
      simp only [realizeInM, realizeInP]
      exact ⟨fun h => by rw [h], fun h => hbij.1.2 _ (hxs _) _ (hxs _) h⟩
  | _, .rel (l := 2) _ ts, xs, hxs => by
      simp only [realizeInM, realizeInP]
      exact hmem _ _ (hxs _) (hxs _)
  | _, .rel (l := 0) r _, _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _, _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _, _, _ => PEmpty.elim r
  | _, .imp φ ψ, xs, hxs => by
      simp only [realizeInM, realizeInP]
      exact imp_congr (realizeInM_iso hbij hmem φ xs hxs) (realizeInM_iso hbij hmem ψ xs hxs)
  | n, .all φ, xs, hxs => by
      simp only [realizeInM, realizeInP]
      constructor
      · intro h z hz
        obtain ⟨y, hyH, rfl⟩ := hbij.2 z hz
        have hiff := realizeInM_iso hbij hmem φ (Fin.snoc (α := fun _ => M) xs y) (snoc_mem hxs hyH)
        have heq : (fun i => π ⬝ₘ Fin.snoc (α := fun _ => M) xs y i) =
            Fin.snoc (α := fun _ => M) (fun i => π ⬝ₘ xs i) (π ⬝ₘ y) := by
          funext i; cases i using Fin.lastCases <;> simp
        rw [← heq]
        exact hiff.mp (h y hyH)
      · intro h y hyH
        have hiff := realizeInM_iso hbij hmem φ (Fin.snoc (α := fun _ => M) xs y) (snoc_mem hxs hyH)
        have heq : (fun i => π ⬝ₘ Fin.snoc (α := fun _ => M) xs y i) =
            Fin.snoc (α := fun _ => M) (fun i => π ⬝ₘ xs i) (π ⬝ₘ y) := by
          funext i; cases i using Fin.lastCases <;> simp
        rw [heq] at hiff
        exact hiff.mpr (h (π ⬝ₘ y) (appM_mem hbij.1.1 hyH))

/-! ### 3. Internal Well-Orders & Canonical Skolem Operations -/

/-- `IsWellOrderM U R`: `R ⊆ₘ U ×ₘ U` is a strict well-order on `U`. -/
def IsWellOrderM (U R : M) : Prop :=
  R ⊆ₘ (U ×ₘ U) ∧
  (∀ x : M, x ∈ₘ U → ¬ (opairM x x ∈ₘ R)) ∧
  (∀ x y z : M, x ∈ₘ U → y ∈ₘ U → z ∈ₘ U →
    opairM x y ∈ₘ R → opairM y z ∈ₘ R → opairM x z ∈ₘ R) ∧
  (∀ x y : M, x ∈ₘ U → y ∈ₘ U → opairM x y ∈ₘ R ∨ x = y ∨ opairM y x ∈ₘ R) ∧
  (∀ S : M, S ⊆ₘ U → (∃ x : M, x ∈ₘ S) →
    ∃ m : M, m ∈ₘ S ∧ ∀ y : M, y ∈ₘ S → y = m ∨ opairM m y ∈ₘ R)

lemma isWellOrderM_asymm {U R x y : M} (hWO : IsWellOrderM U R) (hx : x ∈ₘ U) (hy : y ∈ₘ U)
    (hxy : opairM x y ∈ₘ R) (hyx : opairM y x ∈ₘ R) : False :=
  hWO.2.1 x hx (hWO.2.2.1 x y x hx hy hx hxy hyx)

/-- Every definable nonempty subset of a well-ordered set `(U, R)` has a unique `R`-least element.
-/
lemma wellOrder_least {U R : M} (hWO : IsWellOrderM U R) {P : M → Prop} (hP : Def1 M P)
    (hex : ∃ x : M, x ∈ₘ U ∧ P x) :
    ∃ m : M, m ∈ₘ U ∧ P m ∧ ∀ y : M, y ∈ₘ U → P y → y = m ∨ opairM m y ∈ₘ R := by
  set S := sepM U hP
  have hS_sub : S ⊆ₘ U := sepM_sub hP
  have hS_ne : ∃ x : M, x ∈ₘ S := by
    obtain ⟨x, hxU, hPx⟩ := hex; exact ⟨x, (mem_sepM hP).mpr ⟨hxU, hPx⟩⟩
  obtain ⟨m, hmS, hmin⟩ := hWO.2.2.2.2 S hS_sub hS_ne
  obtain ⟨hmU, hPm⟩ := (mem_sepM hP).mp hmS
  exact ⟨m, hmU, hPm, fun y hyU hPy => hmin y ((mem_sepM hP).mpr ⟨hyU, hPy⟩)⟩

/-- Convert an internal tuple `t : funsM (natToM M n) U` into a metalevel `Fin n → M`. -/
noncomputable def tupleToFin {n : ℕ} (t : M) : Fin n → M :=
  fun i => t ⬝ₘ natToM M i.val

/-- Convert a metalevel `Fin n → M` into an internal function `finToTuple xs ∈ₘ funsM (natToM M n)
  U`. -/
noncomputable def finToTuple : ∀ {n : ℕ}, (Fin n → M) → M
  | 0, _ => emptyM M
  | n + 1, xs => insertM (opairM (natToM M n) (xs (Fin.last n))) (finToTuple (Fin.init xs))

lemma natToM_mem_omegaM (n : ℕ) : natToM M n ∈ₘ omegaM M := by
  induction n with
  | zero => exact mem_omegaM_zero
  | succ n ih => exact mem_omegaM_succ ih

lemma natToM_lt_of_lt {i j : ℕ} (h : i < j) : natToM M i ∈ₘ natToM M j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [natToM, mem_succOrdM]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl rfl

lemma natToM_inj {i j : ℕ} (h : natToM M i = natToM M j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact mem_irreflM _ (h ▸ natToM_lt_of_lt (M := M) hlt)
  · exact mem_irreflM _ (h.symm ▸ natToM_lt_of_lt (M := M) hgt)

lemma mem_natToM_iff_exists {n : ℕ} {a : M} :
    a ∈ₘ natToM M n ↔ ∃ i : Fin n, a = natToM M i.val := by
  induction n with
  | zero =>
    simp only [natToM, IsEmpty.exists_iff, iff_false]
    exact notMem_emptyM a
  | succ n ih =>
    rw [natToM, mem_succOrdM]
    constructor
    · rintro (rfl | ha)
      · exact ⟨Fin.last n, rfl⟩
      · obtain ⟨i, rfl⟩ := ih.mp ha
        exact ⟨i.castSucc, rfl⟩
    · rintro ⟨i, rfl⟩
      cases i using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast j => exact Or.inr (ih.mpr ⟨j, rfl⟩)

lemma isFuncM_finToTuple {U : M} : ∀ {n : ℕ} {xs : Fin n → M},
    (∀ i, xs i ∈ₘ U) → IsFuncM (finToTuple xs) (natToM M n) U
  | 0, _, _ => ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ h).elim⟩
  | n + 1, xs, hxs => by
      have ih := isFuncM_finToTuple (xs := Fin.init xs) fun i => hxs i.castSucc
      refine ⟨fun p hp => ?_, fun a ha => ?_⟩
      · rcases mem_insertM.mp hp with rfl | hp'
        · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hxs (Fin.last n)⟩
        · rcases mem_prodM.mp (ih.1 p hp') with ⟨k, hk, v, hv, rfl⟩
          exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hk), hv⟩
      · rcases mem_succOrdM.mp ha with rfl | han
        · refine ⟨xs (Fin.last n), hxs (Fin.last n), mem_insertM.mpr (Or.inl rfl), fun v hv => ?_⟩
          rcases mem_insertM.mp hv with heq | hv'
          · exact (opairM_inj heq).2
          · exact (mem_irreflM _ (opairM_mem_prodM.mp (ih.1 _ hv')).1).elim
        · obtain ⟨v, hvU, hav, huniq⟩ := ih.2 a han
          refine ⟨v, hvU, mem_insertM.mpr (Or.inr hav), fun v' hv' => ?_⟩
          rcases mem_insertM.mp hv' with heq | hv''
          · exact (mem_irreflM _ ((opairM_inj heq).1 ▸ han)).elim
          · exact huniq v' hv''

lemma tupleToFin_finToTuple {U : M} : ∀ {n : ℕ} {xs : Fin n → M},
    (∀ i, xs i ∈ₘ U) → tupleToFin (finToTuple xs) = xs
  | 0, xs, _ => by funext i; exact Fin.elim0 i
  | n + 1, xs, hxs => by
      funext i
      have hfn := isFuncM_finToTuple hxs
      cases i using Fin.lastCases with
      | last =>
        exact appM_eq_of_mem hfn (mem_insertM.mpr (Or.inl rfl))
      | cast j =>
        have hih := isFuncM_finToTuple (xs := Fin.init xs) fun k => hxs k.castSucc
        have hpair : opairM (natToM M j.val) (finToTuple (Fin.init xs) ⬝ₘ natToM M j.val) ∈ₘ
            finToTuple xs :=
          mem_insertM.mpr (Or.inr (opairM_appM_mem hih (natToM_lt_of_lt j.isLt)))
        have happ : (finToTuple xs ⬝ₘ natToM M j.val) =
            (finToTuple (Fin.init xs) ⬝ₘ natToM M j.val) := appM_eq_of_mem hfn hpair
        have hrec := congrFun (tupleToFin_finToTuple (xs := Fin.init xs) fun k => hxs k.castSucc) j
        simpa only [tupleToFin, Fin.val_castSucc, Fin.init] using happ.trans hrec

/-- Substituting the last variable with `xs 0 ⬝ₘ c` preserves `Definable M`. -/
lemma Definable.subst_last_app {k : ℕ} (c : M) {P : (Fin (k + 2) → M) → Prop}
    (hP : Definable M P) :
    Definable M (fun xs : Fin (k + 1) → M => P (Fin.snoc xs (xs 0 ⬝ₘ c))) := by
  have hfn : Definable M (fun ys : Fin (k + 2) → M => (ys 0 ⬝ₘ c) = ys (Fin.last (k + 1))) :=
    (Definable.reindex (g := ![0, Fin.last (k + 1)]) (DefFn2.fix_right defFn2_appM c)).iff_of_equiv
      fun _ => Iff.rfl
  exact (Definable.ex (hfn.and hP)).iff_of_equiv fun xs => by
    have h0 : ∀ v : M, Fin.snoc (α := fun _ => M) xs v (0 : Fin (k + 2)) = xs 0 := fun v => by
      simp [Fin.snoc]
    constructor
    · rintro ⟨v, hv, hPv⟩
      simp only [Fin.snoc_last, h0] at hv
      rwa [hv]
    · intro h
      refine ⟨xs 0 ⬝ₘ c, ?_, h⟩
      simp only [Fin.snoc_last, h0]

/-- Definability of `t ↦ realizeInM U φ (Fin.snoc (tupleToFin t) y)` as `Def2 M`. -/
lemma def2_realizeInM_tuple (U : M) {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) :
    Def2 M (fun t y => realizeInM U φ (Fin.snoc (tupleToFin t) y)) := by
  let vec : ∀ k : ℕ, M → M → Fin (k + 2) → M := fun _ t y i =>
    match i.val with
    | 0 => t
    | 1 => y
    | j + 2 => t ⬝ₘ natToM M j
  suffices ∀ (k : ℕ) (Q : (Fin (k + 2) → M) → Prop),
      Definable M Q → Def2 M (fun t y => Q (vec k t y)) by
    let g : Fin (n + 1) → Fin (n + 2) :=
      Fin.snoc (α := fun _ => Fin (n + 2))
        (fun i : Fin n => (⟨i.val + 2, by omega⟩ : Fin (n + 2))) 1
    have hQ : Definable M (fun ws : Fin (n + 2) → M =>
        realizeInM U φ (Fin.snoc (α := fun _ => M) (fun i : Fin n => ws ⟨i.val + 2, by omega⟩)
          (ws 1))) :=
      (Definable.reindex (g := g) (def_realizeInM U φ)).iff_of_equiv fun ws => by
          have heq : ws ∘ g = Fin.snoc (α := fun _ => M) (fun i : Fin n => ws ⟨i.val + 2, by omega⟩)
            (ws 1) := by
            funext i; cases i using Fin.lastCases <;> simp [g]
          rw [heq]
    exact (this n _ hQ).iff_of_equiv fun t y => by
      have heq : Fin.snoc (α := fun _ => M) (fun i : Fin n => vec n t y ⟨i.val + 2, by omega⟩)
        (vec n t y 1) =
          Fin.snoc (α := fun _ => M) (tupleToFin t) y := by
        funext i; cases i using Fin.lastCases <;> simp [vec, tupleToFin]
      rw [heq]
  intro k
  induction k with
  | zero =>
    intro Q hQ
    exact hQ.iff_of_equiv fun xs => by
      have heq : xs = vec 0 (xs 0) (xs 1) := by
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      conv_lhs => rw [heq]
  | succ k ih =>
    intro Q hQ
    have hstep := Definable.subst_last_app (natToM M k) hQ
    exact (ih _ hstep).iff_of_equiv fun t y => by
      have heq : Fin.snoc (vec k t y) (vec k t y 0 ⬝ₘ natToM M k) = vec (k + 1) t y := by
        funext i
        cases i using Fin.lastCases with
        | last => simp [vec]
        | cast j =>
          simp only [Fin.snoc_castSucc]
          match j with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
          | ⟨r + 2, _⟩ => rfl
      rw [heq]

/-- Canonical `n`-ary Skolem function on `(U, R)` for `φ : BoundedFormula Empty (n + 1)`:
given `t : funsM (natToM M n) U`, picks the `R`-least `y ∈ₘ U` with `¬ realizeInM U φ (snoc t y)`
(or `d₀ ∈ₘ U` if none exists). -/
noncomputable def skolemFnM (U R d₀ : M) {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) (t :
  M) : M :=
  open Classical in
  if h : ∃ y : M, y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin t) y) ∧
      ∀ z : M, z ∈ₘ U → ¬ realizeInM U φ (Fin.snoc (tupleToFin t) z) → z = y ∨ opairM y z ∈ₘ R then
    Classical.choose h
  else d₀

lemma defFn1_skolemFnM {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) {n : ℕ}
    (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) :
    DefFn1 M (skolemFnM U R d₀ φ) := by
  have hneg : Def2 M (fun t y => y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin t) y)) :=
    (Def2.of_def1_right (Def1.mem_const U)).and (def2_realizeInM_tuple U φ).not
  have hord : Def2 M (fun y z => z = y ∨ opairM y z ∈ₘ R) :=
    Def2.eq.swap.or (Def2.of_def3_third R (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)))
  have hmin : Def2 M (fun t y => y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin t) y) ∧
      ∀ z : M, z ∈ₘ U → ¬ realizeInM U φ (Fin.snoc (tupleToFin t) z) → z = y ∨ opairM y z ∈ₘ R) :=
        by
    have hall : Def2 M (fun t y =>
        ∀ z : M, (z ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin t) z)) → z = y ∨ opairM y z ∈ₘ
          R) :=
      Def2.all_of_def3 ((Def3.of_def2_02 hneg).imp (Def3.of_def2_12 hord))
    exact (hneg.and hall).iff_of_equiv fun t y => by
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun z hz1 hz2 => h3 z ⟨hz1, hz2⟩⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun z ⟨hz1, hz2⟩ => h3 z hz1 hz2⟩
  have hex : Def1 M (fun t => ∃ y : M, y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin t) y) ∧
      ∀ z : M, z ∈ₘ U → ¬ realizeInM U φ (Fin.snoc (tupleToFin t) z) → z = y ∨ opairM y z ∈ₘ R) :=
    Def1.ex_of_def2 hmin
  refine (hmin.or ((Def2.of_def1_left hex.not).and (Def2.of_def1_right (Def1.eq_const
    d₀)))).iff_of_equiv ?_
  intro t y
  dsimp only [skolemFnM]
  by_cases h : ∃ y : M, y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin t) y) ∧
      ∀ z : M, z ∈ₘ U → ¬ realizeInM U φ (Fin.snoc (tupleToFin t) z) → z = y ∨ opairM y z ∈ₘ R
  · simp only [h, ↓reduceDIte]
    have hch := Classical.choose_spec h
    constructor
    · rintro (⟨hyU, hyN, hyM⟩ | ⟨hnot, _⟩)
      · rcases hch.2.2 y hyU hyN with rfl | hlt
        · rfl
        · rcases hyM _ hch.1 hch.2.1 with heq | hgt
          · exact heq
          · exact (isWellOrderM_asymm hWO hch.1 hyU hlt hgt).elim
      · exact (hnot trivial).elim
    · rintro rfl; exact Or.inl hch
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (hpos | ⟨_, hy0⟩)
      · exact (h ⟨y, hpos⟩).elim
      · exact hy0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

/-- Internal `n`-ary Skolem operation `skolemOpM d₀ hWO φ : funsM (natToM M n) U → U`. -/
noncomputable def skolemOpM {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) {n : ℕ}
    (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) : M :=
  mkFuncM (funsM (natToM M n) U) (defFn1_skolemFnM d₀ hWO φ)

lemma isFuncM_skolemOpM {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) (hd₀ : d₀ ∈ₘ U) {n : ℕ}
    (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) :
    IsFuncM (skolemOpM d₀ hWO φ) (funsM (natToM M n) U) U := by
  refine isFuncM_mkFuncM (defFn1_skolemFnM d₀ hWO φ) fun t _ => ?_
  dsimp only [skolemFnM]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact hd₀

lemma skolemOpM_witness {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) (hd₀ : d₀ ∈ₘ U) {n : ℕ}
    (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) {xs : Fin n → M} (hxs : ∀ i, xs i ∈ₘ U)
    (hfail : ∃ y : M, y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc xs y)) :
    (skolemOpM d₀ hWO φ ⬝ₘ finToTuple xs) ∈ₘ U ∧
    ¬ realizeInM U φ (Fin.snoc xs (skolemOpM d₀ hWO φ ⬝ₘ finToTuple xs)) := by
  have ht_mem : finToTuple xs ∈ₘ funsM (natToM M n) U := mem_funsM.mpr (isFuncM_finToTuple hxs)
  have hmem : ∀ t : M, t ∈ₘ funsM (natToM M n) U → skolemFnM U R d₀ φ t ∈ₘ U := fun t _ => by
    dsimp only [skolemFnM]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hd₀
  rw [skolemOpM, appM_mkFuncM (defFn1_skolemFnM d₀ hWO φ) hmem ht_mem]
  have hP : Def1 M (fun y => ¬ realizeInM U φ (Fin.snoc (tupleToFin (finToTuple xs)) y)) :=
    (Def1.of_def2_left (finToTuple xs) (def2_realizeInM_tuple U φ)).not
  have hex : ∃ y : M, y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin (finToTuple xs)) y) := by
    rw [tupleToFin_finToTuple hxs]; exact hfail
  obtain ⟨m, hmU, hmN, hmMin⟩ := wellOrder_least hWO hP hex
  have hcond : ∃ y : M, y ∈ₘ U ∧ ¬ realizeInM U φ (Fin.snoc (tupleToFin (finToTuple xs)) y) ∧
      ∀ z : M, z ∈ₘ U → ¬ realizeInM U φ (Fin.snoc (tupleToFin (finToTuple xs)) z) →
        z = y ∨ opairM y z ∈ₘ R := ⟨m, hmU, hmN, hmMin⟩
  dsimp only [skolemFnM]
  simp only [hcond, ↓reduceDIte]
  set w := Classical.choose hcond
  have hch := Classical.choose_spec hcond
  have h1 : w ∈ₘ U := hch.1
  have h2 : ¬ realizeInM U φ (Fin.snoc xs w) := by
    rw [← tupleToFin_finToTuple hxs]; exact hch.2.1
  exact ⟨h1, h2⟩

/-- Predicate: `Ops` contains Skolem operations for all universal subformulas of `φ`. -/
def HasSkolemOpsFor {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) (Ops : M) :
    ∀ {n : ℕ}, ZFCLanguage.BoundedFormula Empty n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ ψ => HasSkolemOpsFor d₀ hWO Ops φ ∧ HasSkolemOpsFor d₀ hWO Ops ψ
  | _, .all φ => skolemOpM d₀ hWO φ ∈ₘ Ops ∧ HasSkolemOpsFor d₀ hWO Ops φ

/-- Collect the finite list of all Skolem operations needed for a formula `φ`. -/
noncomputable def skolemOpsList {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) :
    ∀ {n : ℕ}, ZFCLanguage.BoundedFormula Empty n → List M
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel _ _ => []
  | _, .imp φ ψ => skolemOpsList d₀ hWO φ ++ skolemOpsList d₀ hWO ψ
  | _, .all φ => skolemOpM d₀ hWO φ :: skolemOpsList d₀ hWO φ

/-- Convert a metalevel `List M` into an internal finite set inside `M`. -/
noncomputable def listToSetM : List M → M
  | [] => emptyM M
  | a :: l => insertM a (listToSetM l)

lemma mem_listToSetM {x : M} {l : List M} : x ∈ₘ listToSetM l ↔ x ∈ l := by
  induction l with
  | nil => simp [listToSetM, notMem_emptyM]
  | cons a l ih => simp [listToSetM, mem_insertM, ih]

lemma isFiniteM_listToSetM (l : List M) : IsFiniteM (listToSetM l) := by
  induction l with
  | nil => exact isFiniteM_empty
  | cons a l ih => exact isFiniteM_insert ih

lemma isAlgOpsM_skolemOpsList {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) (hd₀ : d₀ ∈ₘ U) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n) (f : M),
      f ∈ skolemOpsList d₀ hWO φ →
      ∃ k : M, k ∈ₘ omegaM M ∧ IsFuncM f (funsM k U) U
  | _, .falsum, _, h => by simp [skolemOpsList] at h
  | _, .equal _ _, _, h => by simp [skolemOpsList] at h
  | _, .rel _ _, _, h => by simp [skolemOpsList] at h
  | _, .imp φ ψ, f, h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact isAlgOpsM_skolemOpsList d₀ hWO hd₀ φ f h1
      · exact isAlgOpsM_skolemOpsList d₀ hWO hd₀ ψ f h2
  | n, .all φ, f, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨natToM M n, natToM_mem_omegaM n, isFuncM_skolemOpM d₀ hWO hd₀ φ⟩
      · exact isAlgOpsM_skolemOpsList d₀ hWO hd₀ φ f h'

lemma hasSkolemOpsFor_of_sub {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) {Ops : M} :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n),
      (∀ f : M, f ∈ skolemOpsList d₀ hWO φ → f ∈ₘ Ops) →
      HasSkolemOpsFor d₀ hWO Ops φ
  | _, .falsum, _ => trivial
  | _, .equal _ _, _ => trivial
  | _, .rel _ _, _ => trivial
  | _, .imp φ ψ, h =>
      ⟨hasSkolemOpsFor_of_sub d₀ hWO φ fun f hf => h f (List.mem_append_left _ hf),
       hasSkolemOpsFor_of_sub d₀ hWO ψ fun f hf => h f (List.mem_append_right _ hf)⟩
  | _, .all φ, h =>
      ⟨h _ (List.mem_cons_self),
       hasSkolemOpsFor_of_sub d₀ hWO φ fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

/-- **Tarski–Vaught Theorem for `hullM`**: if `H = hullM U Ops A` and `Ops` contains the Skolem
operations for `φ`, then `φ` is absolute between `H` and `U` on all tuples from `H`. -/
theorem tarski_vaught_hull {U R : M} (d₀ : M) (hWO : IsWellOrderM U R) (hd₀ : d₀ ∈ₘ U)
    {Ops A : M} (hOps : IsAlgOpsM U Ops) :
    ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n),
      HasSkolemOpsFor d₀ hWO Ops φ →
      ∀ (xs : Fin n → M), (∀ i, xs i ∈ₘ hullM U Ops A) →
      (realizeInM (hullM U Ops A) φ xs ↔ realizeInM U φ xs)
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal _ _, _, _, _ => Iff.rfl
  | _, .rel (l := 2) _ _, _, _, _ => Iff.rfl
  | _, .rel (l := 0) r _, _, _, _ => PEmpty.elim r
  | _, .rel (l := 1) r _, _, _, _ => PEmpty.elim r
  | _, .rel (l := _ + 3) r _, _, _, _ => PEmpty.elim r
  | _, .imp φ ψ, h, xs, hxs =>
      imp_congr (tarski_vaught_hull d₀ hWO hd₀ hOps φ h.1 xs hxs)
        (tarski_vaught_hull d₀ hWO hd₀ hOps ψ h.2 xs hxs)
  | n, .all φ, h, xs, hxs => by
      rcases h with ⟨hsk_in, hsub⟩
      simp only [realizeInM, realizeInP]
      constructor
      · intro hH
        by_contra hnotU
        push Not at hnotU
        have hxsU : ∀ i, xs i ∈ₘ U := fun i => hullM_sub_U _ (hxs i)
        obtain ⟨_, hw_fail⟩ := skolemOpM_witness d₀ hWO hd₀ φ hxsU hnotU
        set w := skolemOpM d₀ hWO φ ⬝ₘ finToTuple xs
        have htH : IsFuncM (finToTuple xs) (natToM M n) (hullM U Ops A) := isFuncM_finToTuple hxs
        have htdom : finToTuple xs ∈ₘ domM (skolemOpM d₀ hWO φ) := by
          rw [domM_eq_of_isFuncM (isFuncM_skolemOpM d₀ hWO hd₀ φ)]
          exact mem_funsM.mpr (isFuncM_finToTuple hxsU)
        have hwH : w ∈ₘ hullM U Ops A :=
          hullM_closed hOps hsk_in (natToM_mem_omegaM n) htH htdom
        exact hw_fail ((tarski_vaught_hull d₀ hWO hd₀ hOps φ hsub (Fin.snoc (α := fun _ => M) xs
          w) (snoc_mem hxs hwH)).mp (hH w hwH))
      · intro hU y hyH
        exact (tarski_vaught_hull d₀ hWO hd₀ hOps φ hsub (Fin.snoc (α := fun _ => M) xs y)
          (snoc_mem hxs hyH)).mpr
          (hU y (hullM_sub_U y hyH))

end Constructible
end Erdos1127
