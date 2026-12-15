/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
/- Upstream file notice: Released under MIT license as described in the file LICENSE. -/
module

public import LeanPool.Erdos1127.Constructible.CH

/-!
# Internal Complete Ordered Fields and Realization of `erdos1127Sentence` in `N ⊨ ZFC`

Inside any model `N ⊨ ZFC`:

1. `CompleteOrderedFieldM N`: packages a 6-tuple `(R, add, mul, le, zero, one)` inside `N`
   satisfying `isCompleteOrderedFieldF`.
2. `realize_isCompleteOrderedFieldF`, `realize_isSqDistSeqF`, `realize_sqDistEqF`,
   `realize_E1127DimF`, `models_E1127_iff`: exact realization of `erdos1127Sentence` in `N`.
3. `ElemM F := {x : N // x ∈ₘ F.R}` endowed with a Mathlib `Field`, `LinearOrder`, and
   `IsStrictOrderedRing` instance, enabling standard algebraic tactics (`ring`, `linarith`,
   `nlinarith`, `field_simp`) on elements of any internal complete ordered field `F`.
4. Internal Dedekind supremum `supM F S`, square root `sqrtM F x`, internal natural embedding
   `natEmbedM F : omegaM N → F.R`, Archimedean property, internal rational subfield `ratSetM F`,
   density of `ratSetM F`, `CardLeM (ratSetM F) (omegaM N)`, `CardLeM F.R (powersetM (omegaM N))`,
   and `CardLeM (powersetM (omegaM N)) (openIntervalM F a b)` for all `a < b` (which gives both
   `CardEqM F.R (powersetM (omegaM N))` and uncountability of every open interval).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section Realization

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

private lemma fin_snoc_mk_lt {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) {k : ℕ}
    (h1 : k < n + 1) (h2 : k < n) :
    Fin.snoc (α := fun _ => α) f a ⟨k, h1⟩ = f ⟨k, h2⟩ := by
  simp [Fin.snoc, h2]

private lemma fin_snoc_mk_eq {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) (h1 : n < n + 1) :
    Fin.snoc (α := fun _ => α) f a ⟨n, h1⟩ = a := by
  simp [Fin.snoc]

lemma realize_isProdF_M {n : ℕ} (P X Y : Fin n) (v : Empty → N) (xs : Fin n → N) :
    (isProdF P X Y).Realize v xs ↔ xs P = (xs X ×ₘ xs Y) := by
  simp only [isProdF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_bexF, realize_opairF_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h; exact extM fun p => (h p).trans (mem_prodM (M := N)).symm
  · intro h p; rw [h, mem_prodM]

lemma realize_isFuncSpaceF_M {n : ℕ} (F X Y : Fin n) (v : Empty → N) (xs : Fin n → N) :
    (isFuncSpaceF F X Y).Realize v xs ↔ xs F = funsM (xs X) (xs Y) := by
  simp only [isFuncSpaceF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_isFuncF_iff, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h; exact extM fun f => (h f).trans (mem_funsM (M := N)).symm
  · intro h f; rw [h, mem_funsM]

lemma realize_binOpAppF_M {n : ℕ} (op a b c : Fin n) (v : Empty → N) (xs : Fin n → N) :
    (binOpAppF op a b c).Realize v xs ↔ opairM (opairM (xs a) (xs b)) (xs c) ∈ₘ xs op := by
  simp only [binOpAppF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_opairF_iff, realize_memOpairF_iff, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨p, rfl, hp⟩; exact hp
  · intro h; exact ⟨opairM (xs a) (xs b), rfl, h⟩

/-- A Dedekind-complete ordered field inside `N ⊨ ZFC`, matching `isCompleteOrderedFieldF`. -/
structure CompleteOrderedFieldM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] where
  /-- The underlying set of field elements in the model. -/
  R : N
  /-- The internal graph of addition. -/
  add : N
  /-- The internal graph of multiplication. -/
  mul : N
  /-- The internal graph of the field order. -/
  le : N
  /-- The additive identity in the model. -/
  zero : N
  /-- The multiplicative identity in the model. -/
  one : N
  add_fn : IsFuncM add (R ×ₘ R) R
  mul_fn : IsFuncM mul (R ×ₘ R) R
  le_sub : le ⊆ₘ (R ×ₘ R)
  zero_mem : zero ∈ₘ R
  one_mem : one ∈ₘ R
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → ∀ c, c ∈ₘ R →
    (add ⬝ₘ opairM (add ⬝ₘ opairM a b) c) = (add ⬝ₘ opairM a (add ⬝ₘ opairM b c))
  add_comm : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → (add ⬝ₘ opairM a b) = (add ⬝ₘ opairM b a)
  mul_assoc : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → ∀ c, c ∈ₘ R →
    (mul ⬝ₘ opairM (mul ⬝ₘ opairM a b) c) = (mul ⬝ₘ opairM a (mul ⬝ₘ opairM b c))
  mul_comm : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → (mul ⬝ₘ opairM a b) = (mul ⬝ₘ opairM b a)
  left_distrib : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → ∀ c, c ∈ₘ R →
    (mul ⬝ₘ opairM a (add ⬝ₘ opairM b c)) =
      (add ⬝ₘ opairM (mul ⬝ₘ opairM a b) (mul ⬝ₘ opairM a c))
  add_zero : ∀ a, a ∈ₘ R → (add ⬝ₘ opairM a zero) = a
  mul_one : ∀ a, a ∈ₘ R → (mul ⬝ₘ opairM a one) = a
  exists_neg : ∀ a, a ∈ₘ R → ∃ b, b ∈ₘ R ∧ (add ⬝ₘ opairM a b) = zero
  exists_inv : ∀ a, a ∈ₘ R → a ≠ zero → ∃ b, b ∈ₘ R ∧ (mul ⬝ₘ opairM a b) = one
  le_refl : ∀ a, a ∈ₘ R → opairM a a ∈ₘ le
  le_antisymm : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → opairM a b ∈ₘ le → opairM b a ∈ₘ le → a = b
  le_trans : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → ∀ c, c ∈ₘ R →
    opairM a b ∈ₘ le → opairM b c ∈ₘ le → opairM a c ∈ₘ le
  le_total : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → opairM a b ∈ₘ le ∨ opairM b a ∈ₘ le
  add_le_add_right : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R → ∀ c, c ∈ₘ R →
    opairM a b ∈ₘ le → opairM (add ⬝ₘ opairM a c) (add ⬝ₘ opairM b c) ∈ₘ le
  mul_nonneg : ∀ a, a ∈ₘ R → ∀ b, b ∈ₘ R →
    opairM zero a ∈ₘ le → opairM zero b ∈ₘ le → opairM zero (mul ⬝ₘ opairM a b) ∈ₘ le
  complete : ∀ S : N, S ⊆ₘ R → (∃ x, x ∈ₘ S) →
    (∃ u, u ∈ₘ R ∧ ∀ x, x ∈ₘ S → opairM x u ∈ₘ le) →
    ∃ s, s ∈ₘ R ∧ (∀ x, x ∈ₘ S → opairM x s ∈ₘ le) ∧
      ∀ u, u ∈ₘ R → (∀ x, x ∈ₘ S → opairM x u ∈ₘ le) → opairM s u ∈ₘ le

/-- Helper: `binOpAppF` realization in terms of `⬝ₘ` when `op` is a binary function on `R ×ₘ R`. -/
private lemma mem_binOp_iff {op R a b c : N} (hop : IsFuncM op (R ×ₘ R) R)
    (ha : a ∈ₘ R) (hb : b ∈ₘ R) :
    opairM (opairM a b) c ∈ₘ op ↔ (op ⬝ₘ opairM a b) = c := by
  have hab : opairM a b ∈ₘ (R ×ₘ R) := opairM_mem_prodM.mpr ⟨ha, hb⟩
  constructor
  · intro h; exact appM_eq_of_mem hop h
  · intro h; rw [← h]; exact opairM_appM_mem hop hab

/-- Exact realization of `isCompleteOrderedFieldF` inside `N ⊨ ZFC`. -/
theorem realize_isCompleteOrderedFieldF_M {n : ℕ} (R add mul le zero one : Fin n)
    (v : Empty → N) (xs : Fin n → N) :
    (isCompleteOrderedFieldF R add mul le zero one).Realize v xs ↔
      Nonempty { F : CompleteOrderedFieldM N //
        F.R = xs R ∧ F.add = xs add ∧ F.mul = xs mul ∧ F.le = xs le ∧
        F.zero = xs zero ∧ F.one = xs one } := by
  -- Helper lemmas for `isAssocOpF`, `isCommOpF`, `isDistribF`:
  have hAssoc : ∀ (op : Fin n), IsFuncM (xs op) (xs R ×ₘ xs R) (xs R) →
      ((isAssocOpF op R).Realize v xs ↔
        ∀ a, a ∈ₘ xs R → ∀ b, b ∈ₘ xs R → ∀ c, c ∈ₘ xs R →
          (xs op ⬝ₘ opairM (xs op ⬝ₘ opairM a b) c) =
            (xs op ⬝ₘ opairM a (xs op ⬝ₘ opairM b c))) := fun op hop => by
    simp only [isAssocOpF, realize_ballF, realize_bexF, BoundedFormula.realize_inf,
      realize_binOpAppF_M, z0, z1, z2, z3, z4, z5, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro h a ha b hb c hc
      rcases h a ha b hb c hc with ⟨ab, habR, bc, hbcR, res, hresR, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      rw [mem_binOp_iff hop ha hb] at h1
      rw [mem_binOp_iff hop habR hc] at h2
      rw [mem_binOp_iff hop hb hc] at h3
      rw [mem_binOp_iff hop ha hbcR] at h4
      rw [h1, h2, ← h4, ← h3]
    · intro h a ha b hb c hc
      set ab := xs op ⬝ₘ opairM a b
      set bc := xs op ⬝ₘ opairM b c
      set res := xs op ⬝ₘ opairM ab c
      have habR : ab ∈ₘ xs R := appM_mem hop (opairM_mem_prodM.mpr ⟨ha, hb⟩)
      have hbcR : bc ∈ₘ xs R := appM_mem hop (opairM_mem_prodM.mpr ⟨hb, hc⟩)
      have hresR : res ∈ₘ xs R := appM_mem hop (opairM_mem_prodM.mpr ⟨habR, hc⟩)
      refine ⟨ab, habR, bc, hbcR, res, hresR, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · exact (mem_binOp_iff hop ha hb).mpr rfl
      · exact (mem_binOp_iff hop habR hc).mpr rfl
      · exact (mem_binOp_iff hop hb hc).mpr rfl
      · exact (mem_binOp_iff hop ha hbcR).mpr (h a ha b hb c hc).symm
  have hComm : ∀ (op : Fin n), IsFuncM (xs op) (xs R ×ₘ xs R) (xs R) →
      ((isCommOpF op R).Realize v xs ↔
        ∀ a, a ∈ₘ xs R → ∀ b, b ∈ₘ xs R → (xs op ⬝ₘ opairM a b) = (xs op ⬝ₘ opairM b a)) :=
          fun op hop => by
    simp only [isCommOpF, realize_ballF, realize_bexF, BoundedFormula.realize_inf,
      realize_binOpAppF_M, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro h a ha b hb
      rcases h a ha b hb with ⟨c, _, h1, h2⟩
      rw [mem_binOp_iff hop ha hb] at h1
      rw [mem_binOp_iff hop hb ha] at h2
      exact h1.trans h2.symm
    · intro h a ha b hb
      exact ⟨xs op ⬝ₘ opairM a b, appM_mem hop (opairM_mem_prodM.mpr ⟨ha, hb⟩),
        (mem_binOp_iff hop ha hb).mpr rfl, (mem_binOp_iff hop hb ha).mpr (h a ha b hb).symm⟩
  have hDist : IsFuncM (xs add) (xs R ×ₘ xs R) (xs R) → IsFuncM (xs mul) (xs R ×ₘ xs R) (xs R) →
      ((isDistribF add mul R).Realize v xs ↔
        ∀ a, a ∈ₘ xs R → ∀ b, b ∈ₘ xs R → ∀ c, c ∈ₘ xs R →
          (xs mul ⬝ₘ opairM a (xs add ⬝ₘ opairM b c)) =
            (xs add ⬝ₘ opairM (xs mul ⬝ₘ opairM a b) (xs mul ⬝ₘ opairM a c))) := fun hadd hmul => by
    simp only [isDistribF, realize_ballF, realize_bexF, BoundedFormula.realize_inf,
      realize_binOpAppF_M, Fin.snoc_castSucc]
    have hsnoc7 : ∀ (a b c bc ab ac res : N),
        let env : Fin (n + 7) → N :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) bc) ab)
            ac) res
        env ⟨n, by omega⟩ = a ∧ env ⟨n + 1, by omega⟩ = b ∧ env ⟨n + 2, by omega⟩ = c ∧
        env ⟨n + 3, by omega⟩ = bc ∧ env ⟨n + 4, by omega⟩ = ab ∧ env ⟨n + 5, by omega⟩ = ac ∧
        env ⟨n + 6, by omega⟩ = res := fun a b c bc ab ac res => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
      · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
      · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
      · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
      · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
      · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
      · simp [fin_snoc_mk_eq]
    constructor
    · intro h a ha b hb c hc
      rcases h a ha b hb c hc with ⟨bc, hbcR, ab, habR, ac, hacR, res, _, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
        h5⟩⟩
      obtain ⟨ea, eb, ec, ebc, eab, eac, eres⟩ := hsnoc7 a b c bc ab ac res
      rw [eb, ec, ebc] at h1; rw [ea, eb, eab] at h2; rw [ea, ec, eac] at h3
      rw [ea, ebc, eres] at h4; rw [eab, eac, eres] at h5
      rw [mem_binOp_iff hadd hb hc] at h1
      rw [mem_binOp_iff hmul ha hb] at h2
      rw [mem_binOp_iff hmul ha hc] at h3
      rw [mem_binOp_iff hmul ha hbcR] at h4
      rw [mem_binOp_iff hadd habR hacR] at h5
      rw [h1, h4, ← h5, ← h2, ← h3]
    · intro h a ha b hb c hc
      set bc := xs add ⬝ₘ opairM b c
      set ab := xs mul ⬝ₘ opairM a b
      set ac := xs mul ⬝ₘ opairM a c
      set res := xs mul ⬝ₘ opairM a bc
      have hbcR : bc ∈ₘ xs R := appM_mem hadd (opairM_mem_prodM.mpr ⟨hb, hc⟩)
      have habR : ab ∈ₘ xs R := appM_mem hmul (opairM_mem_prodM.mpr ⟨ha, hb⟩)
      have hacR : ac ∈ₘ xs R := appM_mem hmul (opairM_mem_prodM.mpr ⟨ha, hc⟩)
      have hresR : res ∈ₘ xs R := appM_mem hmul (opairM_mem_prodM.mpr ⟨ha, hbcR⟩)
      obtain ⟨ea, eb, ec, ebc, eab, eac, eres⟩ := hsnoc7 a b c bc ab ac res
      refine ⟨bc, hbcR, ab, habR, ac, hacR, res, hresR, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [eb, ec, ebc]; exact (mem_binOp_iff hadd hb hc).mpr rfl
      · rw [ea, eb, eab]; exact (mem_binOp_iff hmul ha hb).mpr rfl
      · rw [ea, ec, eac]; exact (mem_binOp_iff hmul ha hc).mpr rfl
      · rw [ea, ebc, eres]; exact (mem_binOp_iff hmul ha hbcR).mpr rfl
      · rw [eab, eac, eres]; exact (mem_binOp_iff hadd habR hacR).mpr (h a ha b hb c hc).symm
  constructor
  · intro h
    simp only [isCompleteOrderedFieldF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      BoundedFormula.realize_not, realize_eqF, realize_memF, realize_subF, realize_ballF,
        realize_bexF,
      realize_isProdF_M, realize_isFuncF_iff, realize_binOpAppF_M, realize_memOpairF_iff,
      z0, z1, z2, z3, z4, Fin.snoc_last, Fin.snoc_castSucc] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprod, h0R⟩, h1R⟩, h01⟩, ha_as⟩, ha_cm⟩, hm_as⟩, hm_cm⟩, hdi⟩,
      ha0⟩, hm1⟩, hneg⟩, hinv⟩, hlr⟩, hla⟩, hlt⟩, hltot⟩, hadd_le⟩, hmul_nn⟩, hcomp⟩
    rcases hprod with ⟨P, ⟨⟨⟨rfl, hadd_fn⟩, hmul_fn⟩, hle_sub⟩⟩
    refine ⟨⟨⟨xs R, xs add, xs mul, xs le, xs zero, xs one,
      hadd_fn, hmul_fn, hle_sub, h0R, h1R, h01,
      (hAssoc add hadd_fn).mp ha_as, (hComm add hadd_fn).mp ha_cm,
      (hAssoc mul hmul_fn).mp hm_as, (hComm mul hmul_fn).mp hm_cm,
      (hDist hadd_fn hmul_fn).mp hdi,
      fun a ha => (mem_binOp_iff hadd_fn ha h0R).mp (ha0 a ha),
      fun a ha => (mem_binOp_iff hmul_fn ha h1R).mp (hm1 a ha),
      fun a ha => by rcases hneg a ha with ⟨b, hb, h1⟩; exact ⟨b, hb, (mem_binOp_iff hadd_fn ha
        hb).mp h1⟩,
      fun a ha hne => by rcases hinv a ha hne with ⟨b, hb, h1⟩; exact ⟨b, hb, (mem_binOp_iff
        hmul_fn ha hb).mp h1⟩,
      hlr, fun a ha b hb h1 h2 => hla a ha b hb ⟨h1, h2⟩,
      fun a ha b hb c hc h1 h2 => hlt a ha b hb c hc ⟨h1, h2⟩,
      hltot,
      fun a ha b hb c hc hab => by
        rcases hadd_le a ha b hb c hc hab with ⟨ac, _, bc, _, ⟨h1, h2⟩, h3⟩
        rw [mem_binOp_iff hadd_fn ha hc] at h1
        rw [mem_binOp_iff hadd_fn hb hc] at h2
        rwa [h1, h2],
      fun a ha b hb h0a h0b => by
        rcases hmul_nn a ha b hb ⟨h0a, h0b⟩ with ⟨ab, _, h1, h2⟩
        rw [mem_binOp_iff hmul_fn ha hb] at h1
        rwa [h1],
      fun S hSR hSne hSbdd => hcomp S ⟨⟨hSR, hSne⟩, hSbdd⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨⟨F, hR, hadd, hmul, hle, h0, h1⟩⟩
    simp only [isCompleteOrderedFieldF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      BoundedFormula.realize_not, realize_eqF, realize_memF, realize_subF, realize_ballF,
        realize_bexF,
      realize_isProdF_M, realize_isFuncF_iff, realize_binOpAppF_M, realize_memOpairF_iff,
      z0, z1, z2, z3, z4, Fin.snoc_last, Fin.snoc_castSucc]
    have h1' : IsFuncM (xs add) (xs R ×ₘ xs R) (xs R) := hR ▸ hadd ▸ F.add_fn
    have h2' : IsFuncM (xs mul) (xs R ×ₘ xs R) (xs R) := hR ▸ hmul ▸ F.mul_fn
    have h3' : xs le ⊆ₘ (xs R ×ₘ xs R) := hR ▸ hle ▸ F.le_sub
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨xs R ×ₘ xs R, ⟨⟨⟨rfl, h1'⟩, h2'⟩, h3'⟩⟩,
      hR ▸ h0 ▸ F.zero_mem⟩, hR ▸ h1 ▸ F.one_mem⟩, h0 ▸ h1 ▸ F.zero_ne_one⟩,
      (hAssoc add h1').mpr (hR ▸ hadd ▸ F.add_assoc)⟩,
      (hComm add h1').mpr (hR ▸ hadd ▸ F.add_comm)⟩,
      (hAssoc mul h2').mpr (hR ▸ hmul ▸ F.mul_assoc)⟩,
      (hComm mul h2').mpr (hR ▸ hmul ▸ F.mul_comm)⟩,
      (hDist h1' h2').mpr (hR ▸ hadd ▸ hmul ▸ F.left_distrib)⟩,
      fun a ha => (mem_binOp_iff h1' ha (hR ▸ h0 ▸ F.zero_mem)).mpr (by
        rw [← hadd, ← h0]
        exact F.add_zero a (hR.symm ▸ ha))⟩,
      fun a ha => (mem_binOp_iff h2' ha (hR ▸ h1 ▸ F.one_mem)).mpr (by
        rw [← hmul, ← h1]
        exact F.mul_one a (hR.symm ▸ ha))⟩,
      fun a ha => by
        obtain ⟨b, hb, hEq⟩ := F.exists_neg a (hR.symm ▸ ha)
        exact ⟨b, hR ▸ hb, (mem_binOp_iff h1' ha (hR ▸ hb)).mpr (by rw [← hadd, ← h0]; exact hEq)⟩⟩,
      fun a ha hne => by
        obtain ⟨b, hb, hEq⟩ := F.exists_inv a (hR.symm ▸ ha) (h0.symm ▸ hne)
        exact ⟨b, hR ▸ hb, (mem_binOp_iff h2' ha (hR ▸ hb)).mpr (by rw [← hmul, ← h1]; exact hEq)⟩⟩,
      fun a ha => hle ▸ F.le_refl a (hR.symm ▸ ha)⟩,
      fun a ha b hb ⟨hab, hba⟩ => F.le_antisymm a (hR.symm ▸ ha) b (hR.symm ▸ hb) (hle.symm ▸ hab)
        (hle.symm ▸ hba)⟩,
      fun a ha b hb c hc ⟨hab, hbc⟩ => hle ▸ F.le_trans a (hR.symm ▸ ha) b (hR.symm ▸ hb) c
        (hR.symm ▸ hc) (hle.symm ▸ hab) (hle.symm ▸ hbc)⟩,
      fun a ha b hb => by
        rcases F.le_total a (hR.symm ▸ ha) b (hR.symm ▸ hb) with h | h
        · exact Or.inl (hle ▸ h)
        · exact Or.inr (hle ▸ h)⟩,
      fun a ha b hb c hc hab => by
        refine ⟨xs add ⬝ₘ opairM a c, appM_mem h1' (opairM_mem_prodM.mpr ⟨ha, hc⟩),
          xs add ⬝ₘ opairM b c, appM_mem h1' (opairM_mem_prodM.mpr ⟨hb, hc⟩),
          ⟨(mem_binOp_iff h1' ha hc).mpr rfl, (mem_binOp_iff h1' hb hc).mpr rfl⟩, ?_⟩
        rw [← hle, ← hadd]
        exact F.add_le_add_right a (hR.symm ▸ ha) b (hR.symm ▸ hb) c (hR.symm ▸ hc)
          (hle.symm ▸ hab)⟩,
      fun a ha b hb ⟨h0a, h0b⟩ => by
        refine ⟨xs mul ⬝ₘ opairM a b, appM_mem h2' (opairM_mem_prodM.mpr ⟨ha, hb⟩),
          (mem_binOp_iff h2' ha hb).mpr rfl, ?_⟩
        rw [← hle, ← h0, ← hmul]
        exact F.mul_nonneg a (hR.symm ▸ ha) b (hR.symm ▸ hb) (hle.symm ▸ h0.symm ▸ h0a)
          (hle.symm ▸ h0.symm ▸ h0b)⟩,
      fun S ⟨⟨hSR, hSne⟩, hSbdd⟩ => by
        have := F.complete S (hR.symm ▸ hSR) hSne (by rcases hSbdd with ⟨u, hu, hbu⟩; exact ⟨u,
          hR.symm ▸ hu, fun x hx => hle.symm ▸ hbu x hx⟩)
        rcases this with ⟨s, hsR, hsub, hlub⟩
        exact ⟨s, hR ▸ hsR, fun x hx => hle ▸ hsub x hx,
          fun u hu hbu => hle ▸ hlub u (hR.symm ▸ hu) (fun x hx => hle.symm ▸ hbu x hx)⟩⟩

end Realization

/-! ### 2. Mathlib `LinearOrderedField` Instance on `ElemM F` -/

section FieldInstance

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Wrapper type of elements of an internal complete ordered field `F` in `N ⊨ ZFC`. -/
structure ElemM (F : CompleteOrderedFieldM N) where
  /-- The underlying element of the internal field. -/
  val : N
  mem : val ∈ₘ F.R

namespace ElemM

variable {F : CompleteOrderedFieldM N}

@[ext]
lemma ext {a b : ElemM F} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance : Zero (ElemM F) := ⟨⟨F.zero, F.zero_mem⟩⟩
noncomputable instance : One (ElemM F) := ⟨⟨F.one, F.one_mem⟩⟩

noncomputable instance : Add (ElemM F) :=
  ⟨fun a b => ⟨F.add ⬝ₘ opairM a.val b.val, appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨a.mem,
    b.mem⟩)⟩⟩

noncomputable instance : Mul (ElemM F) :=
  ⟨fun a b => ⟨F.mul ⬝ₘ opairM a.val b.val, appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨a.mem,
    b.mem⟩)⟩⟩

noncomputable instance : Neg (ElemM F) :=
  ⟨fun a => ⟨Classical.choose (F.exists_neg a.val a.mem),
    (Classical.choose_spec (F.exists_neg a.val a.mem)).1⟩⟩

noncomputable instance : Inv (ElemM F) := by
  classical
  exact ⟨fun a =>
    if h : a.val = F.zero then 0
    else ⟨Classical.choose (F.exists_inv a.val a.mem h),
      (Classical.choose_spec (F.exists_inv a.val a.mem h)).1⟩⟩

instance : LE (ElemM F) := ⟨fun a b => opairM a.val b.val ∈ₘ F.le⟩
instance : LT (ElemM F) := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

@[simp] lemma zero_val : (0 : ElemM F).val = F.zero := rfl
@[simp] lemma one_val : (1 : ElemM F).val = F.one := rfl
@[simp] lemma add_val (a b : ElemM F) : (a + b).val = (F.add ⬝ₘ opairM a.val b.val) := rfl
@[simp] lemma mul_val (a b : ElemM F) : (a * b).val = (F.mul ⬝ₘ opairM a.val b.val) := rfl
lemma le_iff_val (a b : ElemM F) : a ≤ b ↔ opairM a.val b.val ∈ₘ F.le := Iff.rfl

private lemma add_neg_cancel' (a : ElemM F) : a + (-a) = 0 :=
  ext (Classical.choose_spec (F.exists_neg a.val a.mem)).2

private lemma add_comm' (a b : ElemM F) : a + b = b + a :=
  ext (F.add_comm a.val a.mem b.val b.mem)

private lemma add_assoc' (a b c : ElemM F) : (a + b) + c = a + (b + c) :=
  ext (F.add_assoc a.val a.mem b.val b.mem c.val c.mem)

private lemma add_zero' (a : ElemM F) : a + 0 = a :=
  ext (F.add_zero a.val a.mem)

private lemma zero_add' (a : ElemM F) : 0 + a = a :=
  (add_comm' 0 a).trans (add_zero' a)

private lemma mul_comm' (a b : ElemM F) : a * b = b * a :=
  ext (F.mul_comm a.val a.mem b.val b.mem)

private lemma mul_assoc' (a b c : ElemM F) : (a * b) * c = a * (b * c) :=
  ext (F.mul_assoc a.val a.mem b.val b.mem c.val c.mem)

private lemma mul_one' (a : ElemM F) : a * 1 = a :=
  ext (F.mul_one a.val a.mem)

private lemma one_mul' (a : ElemM F) : 1 * a = a :=
  (mul_comm' 1 a).trans (mul_one' a)

private lemma left_distrib' (a b c : ElemM F) : a * (b + c) = a * b + a * c :=
  ext (F.left_distrib a.val a.mem b.val b.mem c.val c.mem)

private lemma right_distrib' (a b c : ElemM F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

private lemma zero_mul' (a : ElemM F) : (0 : ElemM F) * a = 0 := by
  have h : (0 : ElemM F) * a + (0 : ElemM F) * a = (0 : ElemM F) * a + 0 := by
    rw [← right_distrib', add_zero', add_zero']
  have h2 := congrArg (fun x => x + -((0 : ElemM F) * a)) h
  change (0 * a + 0 * a) + -(0 * a) = (0 * a + 0) + -(0 * a) at h2
  rw [add_assoc', add_neg_cancel', add_zero', add_neg_cancel'] at h2
  exact h2

private lemma mul_zero' (a : ElemM F) : a * (0 : ElemM F) = 0 :=
  (mul_comm' a 0).trans (zero_mul' a)

noncomputable instance : CommRing (ElemM F) where
  add := (· + ·)
  add_assoc := by exact add_assoc'
  zero := 0
  zero_add := by exact zero_add'
  add_zero := by exact add_zero'
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel := by exact fun a => (add_comm' (-a) a).trans (add_neg_cancel' a)
  add_comm := by exact add_comm'
  mul := (· * ·)
  left_distrib := by exact left_distrib'
  right_distrib := by exact right_distrib'
  zero_mul := by exact zero_mul'
  mul_zero := by exact mul_zero'
  mul_assoc := by exact mul_assoc'
  one := 1
  one_mul := by exact one_mul'
  mul_one := by exact mul_one'
  mul_comm := by exact mul_comm'

noncomputable instance : Field (ElemM F) where
  exists_pair_ne := ⟨0, 1, fun h => F.zero_ne_one (congrArg ElemM.val h)⟩
  inv := Inv.inv
  mul_inv_cancel := fun a ha => by
    classical
    have hv : a.val ≠ F.zero := fun h => ha (ext h)
    have hinv : a⁻¹ = ⟨Classical.choose (F.exists_inv a.val a.mem hv),
        (Classical.choose_spec (F.exists_inv a.val a.mem hv)).1⟩ := by
      change (if h : a.val = F.zero then 0 else _) = _
      split_ifs with h
      · exact (hv h).elim
      · rfl
    rw [hinv]
    exact ext (Classical.choose_spec (F.exists_inv a.val a.mem hv)).2
  inv_zero := by
    classical
    change (if h : (0 : ElemM F).val = F.zero then 0 else _) = 0
    split_ifs with h
    · rfl
    · exact (h rfl).elim
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

noncomputable instance : LinearOrder (ElemM F) := by
  classical
  exact {
    le := (· ≤ ·)
    lt := (· < ·)
    le_refl := fun a => F.le_refl a.val a.mem
    le_trans := fun a b c hab hbc => F.le_trans a.val a.mem b.val b.mem c.val c.mem hab hbc
    le_antisymm := fun a b hab hba => ext (F.le_antisymm a.val a.mem b.val b.mem hab hba)
    le_total := fun a b => F.le_total a.val a.mem b.val b.mem
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _
  }

instance : IsOrderedAddMonoid (ElemM F) where
  add_le_add_left a b hab c :=
    F.add_le_add_right a.val a.mem b.val b.mem c.val c.mem hab

instance : ZeroLEOneClass (ElemM F) where
  zero_le_one := by
    rcases le_total (0 : ElemM F) 1 with h | h
    · exact h
    · have hneg : (0 : ElemM F) ≤ -1 := by
        have h1 := add_le_add_right h (-1)
        simpa using h1
      have hmul : (0 : ElemM F) ≤ (-1) * (-1) :=
        F.mul_nonneg (-1 : ElemM F).val (-1 : ElemM F).mem (-1 : ElemM F).val (-1 : ElemM F).mem
          hneg hneg
      simpa using hmul

instance : IsStrictOrderedRing (ElemM F) :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    have hnn : (0 : ElemM F) ≤ a * b := F.mul_nonneg a.val a.mem b.val b.mem ha.1 hb.1
    refine ⟨hnn, fun hle => ?_⟩
    have hab0 : a * b = 0 := le_antisymm hle hnn
    rcases mul_eq_zero.mp hab0 with rfl | rfl
    · exact ha.2 le_rfl
    · exact hb.2 le_rfl

/-- Internal Dedekind supremum of a nonempty bounded-above internal set `S ⊆ₘ F.R`. -/
lemma exists_lubM {S : N} (hSR : S ⊆ₘ F.R) (hSne : ∃ x : N, x ∈ₘ S)
    (hSbdd : ∃ u : ElemM F, ∀ x : N, (hx : x ∈ₘ S) → (⟨x, hSR x hx⟩ : ElemM F) ≤ u) :
    ∃ s : ElemM F,
      (∀ x : N, (hx : x ∈ₘ S) → (⟨x, hSR x hx⟩ : ElemM F) ≤ s) ∧
      (∀ u : ElemM F, (∀ x : N, (hx : x ∈ₘ S) → (⟨x, hSR x hx⟩ : ElemM F) ≤ u) → s ≤ u) := by
  obtain ⟨u₀, hu₀⟩ := hSbdd
  obtain ⟨s, hsR, hsub, hlub⟩ := F.complete S hSR hSne ⟨u₀.val, u₀.mem, fun x hx => hu₀ x hx⟩
  exact ⟨⟨s, hsR⟩, fun x hx => hsub x hx, fun u hu => hlub u.val u.mem fun x hx => hu x hx⟩

/-- Definability of `a + b = c`, `a * b = c`, `a ≤ b` in `N`. -/
lemma defFn2_addF (F : CompleteOrderedFieldM N) :
    DefFn2 N (fun a b => F.add ⬝ₘ opairM a b) := by
  have h4 : Definable N (k := 4) (fun xs => opairM (xs 0) (xs 1) = xs 3 ∧ (F.add ⬝ₘ xs 3) = xs 2) :=
    (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_opairM).and
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM F.add))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨p, hp, h⟩
      change opairM (xs 0) (xs 1) = p at hp
      change (F.add ⬝ₘ p) = xs 2 at h
      rw [← hp] at h; exact h
    · intro h; exact ⟨opairM (xs 0) (xs 1), rfl, h⟩

lemma defFn2_mulF (F : CompleteOrderedFieldM N) :
    DefFn2 N (fun a b => F.mul ⬝ₘ opairM a b) := by
  have h4 : Definable N (k := 4) (fun xs => opairM (xs 0) (xs 1) = xs 3 ∧ (F.mul ⬝ₘ xs 3) = xs 2) :=
    (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_opairM).and
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM F.mul))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨p, hp, h⟩
      change opairM (xs 0) (xs 1) = p at hp
      change (F.mul ⬝ₘ p) = xs 2 at h
      rw [← hp] at h; exact h
    · intro h; exact ⟨opairM (xs 0) (xs 1), rfl, h⟩

lemma def2_leF (F : CompleteOrderedFieldM N) : Def2 N (fun a b => opairM a b ∈ₘ F.le) :=
  Def2.of_def3_third F.le (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)

/-- Internal square root: every `a ≥ 0` in `ElemM F` has a unique `s ≥ 0` with `s * s = a`. -/
lemma exists_sqrt (a : ElemM F) (ha : 0 ≤ a) : ∃ s : ElemM F, 0 ≤ s ∧ s * s = a := by
  by_cases ha0 : a = 0
  · exact ⟨0, le_rfl, by simp [ha0]⟩
  have hP : Def1 N (fun x => opairM F.zero x ∈ₘ F.le ∧ opairM (F.mul ⬝ₘ opairM x x) a.val ∈ₘ F.le)
    := by
    have hsq : DefFn1 N (fun x => F.mul ⬝ₘ opairM x x) :=
      DefFn1.comp2 (f := id) (g := id) (h := fun x y => F.mul ⬝ₘ opairM x y) Def2.eq Def2.eq
        (defFn2_mulF F)
    have hle1 : Def1 N (fun x => opairM F.zero x ∈ₘ F.le) := Def1.of_def2_left F.zero (def2_leF F)
    have hle2 : Def1 N (fun x => opairM (F.mul ⬝ₘ opairM x x) a.val ∈ₘ F.le) :=
      (Def1.of_def2_right a.val (def2_leF F)).comp_fn hsq
    exact hle1.and hle2
  let S := sepM F.R hP
  have hSR : S ⊆ₘ F.R := sepM_sub hP
  have h0S : F.zero ∈ₘ S := (mem_sepM hP).mpr ⟨F.zero_mem, F.le_refl F.zero F.zero_mem, by
    change (0 : ElemM F) * 0 ≤ a; simpa using ha⟩
  have hub : ∀ x : N, (hx : x ∈ₘ S) → (⟨x, hSR x hx⟩ : ElemM F) ≤ a + 1 := fun x hx => by
    have hxx : (⟨x, hSR x hx⟩ : ElemM F) * ⟨x, hSR x hx⟩ ≤ a := ((mem_sepM hP).mp hx).2.2
    by_contra hlt
    push Not at hlt
    have h1 : (1 : ElemM F) < ⟨x, hSR x hx⟩ := by linarith
    have h2 : a + 1 < ⟨x, hSR x hx⟩ * ⟨x, hSR x hx⟩ := by nlinarith
    linarith
  obtain ⟨s, hs_ub, hs_lub⟩ := exists_lubM hSR ⟨F.zero, h0S⟩ ⟨a + 1, hub⟩
  have hs_nn : 0 ≤ s := hs_ub F.zero h0S
  refine ⟨s, hs_nn, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hs_pos : 0 < s := by
      rcases lt_or_eq_of_le hs_nn with h | h
      · exact h
      · rw [← h] at hgt; simp at hgt; linarith
    let ε := min s ((s * s - a) / (2 * s))
    have hε_pos : 0 < ε := lt_min hs_pos (div_pos (by linarith) (by linarith))
    have hε_le_s : ε ≤ s := min_le_left _ _
    have hε_le_d : ε ≤ (s * s - a) / (2 * s) := min_le_right _ _
    have hsq_gt : a < (s - ε) * (s - ε) := by
      have h1 : 2 * s * ε ≤ s * s - a := by
        have := (le_div_iff₀ (show (0 : ElemM F) < 2 * s by linarith)).mp hε_le_d
        linarith
      nlinarith
    have hlt_s : s - ε < s := by linarith
    have hub2 : ∀ x : N, (hx : x ∈ₘ S) → (⟨x, hSR x hx⟩ : ElemM F) ≤ s - ε := fun x hx => by
      have h0x : (0 : ElemM F) ≤ ⟨x, hSR x hx⟩ := ((mem_sepM hP).mp hx).2.1
      have hxx : (⟨x, hSR x hx⟩ : ElemM F) * ⟨x, hSR x hx⟩ ≤ a := ((mem_sepM hP).mp hx).2.2
      by_contra hbig
      push Not at hbig
      have h0se : 0 ≤ s - ε := by linarith
      nlinarith
    exact not_le_of_gt hlt_s (hs_lub (s - ε) hub2)
  · by_contra hlt
    push Not at hlt
    let ε := min (1 : ElemM F) ((a - s * s) / (2 * s + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_led : ε ≤ (a - s * s) / (2 * s + 1) := min_le_right _ _
    have hsq_le : (s + ε) * (s + ε) ≤ a := by
      have h1 : (2 * s + 1) * ε ≤ a - s * s := by
        have := (le_div_iff₀ (show (0 : ElemM F) < 2 * s + 1 by linarith)).mp hε_led
        linarith
      nlinarith
    have hnonneg : (0 : ElemM F) ≤ s + ε := by linarith
    have hmem : (s + ε).val ∈ₘ S := (mem_sepM hP).mpr ⟨(s + ε).mem, hnonneg, hsq_le⟩
    have hle : s + ε ≤ s := hs_ub (s + ε).val hmem
    linarith

/-- Nonnegative square root function `sqrtM a` on `ElemM F` (0 if `a < 0`). -/
noncomputable def sqrtM (a : ElemM F) : ElemM F :=
  if h : 0 ≤ a then Classical.choose (exists_sqrt a h) else 0

lemma sqrtM_nonneg (a : ElemM F) : 0 ≤ sqrtM a := by
  dsimp only [sqrtM]
  split_ifs with h
  · exact (Classical.choose_spec (exists_sqrt a h)).1
  · exact le_rfl

lemma mul_self_sqrtM {a : ElemM F} (ha : 0 ≤ a) : sqrtM a * sqrtM a = a := by
  simp only [sqrtM, ha, ↓reduceDIte]
  exact (Classical.choose_spec (exists_sqrt a ha)).2

lemma sqrtM_unique {a s : ElemM F} (hs : 0 ≤ s) (hsq : s * s = a) : sqrtM a = s := by
  have ha : 0 ≤ a := by rw [← hsq]; exact mul_self_nonneg s
  have h1 : sqrtM a * sqrtM a = s * s := (mul_self_sqrtM ha).trans hsq.symm
  have h2 : (sqrtM a - s) * (sqrtM a + s) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with hsub | hadd
  · linarith
  · have hnn := sqrtM_nonneg a; linarith

end ElemM

end FieldInstance

/-! ### 3. Internal `ℕ_N → F.R`, Archimedean Property, Internal `ℚ_F`, and Cardinality of `F.R` -/

section InternalRationalsAndCard

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Internal embedding `natEmbedFunc F : omegaM N → F.R` defined by `omega_rec` (`0 ↦ F.zero`,
  `k+1 ↦ x + F.one`). -/
noncomputable def natEmbedFunc (F : CompleteOrderedFieldM N) : N :=
  Classical.choose (omega_rec F.zero (DefFn2.fix_right (ElemM.defFn2_addF F) F.one))

lemma natEmbedFunc_spec (F : CompleteOrderedFieldM N) :
    IsFuncM (natEmbedFunc F) (omegaM N) (ranM (natEmbedFunc F)) ∧
    (natEmbedFunc F ⬝ₘ emptyM N) = F.zero ∧
    ∀ k : N, k ∈ₘ omegaM N →
      (natEmbedFunc F ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (natEmbedFunc F ⬝ₘ k) F.one) :=
  Classical.choose_spec (omega_rec F.zero (DefFn2.fix_right (ElemM.defFn2_addF F) F.one))

lemma natEmbedFunc_mem_R (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N) :
    (natEmbedFunc F ⬝ₘ k) ∈ₘ F.R := by
  have hP : Def1 N (fun k => (natEmbedFunc F ⬝ₘ k) ∈ₘ F.R) :=
    (Def1.mem_const F.R).comp_fn (DefFn2.fix_left defFn2_appM (natEmbedFunc F))
  refine omegaM_ind hP ?_ (fun m hm ih => ?_) k hk
  · rw [(natEmbedFunc_spec F).2.1]; exact F.zero_mem
  · rw [(natEmbedFunc_spec F).2.2 m hm]
    exact appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨ih, F.one_mem⟩)

/-- Element-level internal natural embedding `natToF F k : ElemM F` for `k ∈ₘ omegaM N`. -/
noncomputable def natToF (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N) : ElemM F :=
  ⟨natEmbedFunc F ⬝ₘ k, natEmbedFunc_mem_R F hk⟩

lemma natToF_zero (F : CompleteOrderedFieldM N) :
    natToF F (mem_omegaM_zero (M := N)) = 0 :=
  ElemM.ext (natEmbedFunc_spec F).2.1

lemma natToF_succ (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N) :
    natToF F (mem_omegaM_succ hk) = natToF F hk + 1 :=
  ElemM.ext ((natEmbedFunc_spec F).2.2 k hk)

lemma natToF_nonneg (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N) :
    (0 : ElemM F) ≤ natToF F hk := by
  have hP : Def1 N (fun k => opairM F.zero (natEmbedFunc F ⬝ₘ k) ∈ₘ F.le) :=
    (Def1.of_def2_left F.zero (ElemM.def2_leF F)).comp_fn (DefFn2.fix_left defFn2_appM
      (natEmbedFunc F))
  refine omegaM_ind hP ?_ (fun m hm ih => ?_) k hk
  · change (0 : ElemM F) ≤ natToF F mem_omegaM_zero; rw [natToF_zero]
  · change (0 : ElemM F) ≤ natToF F (mem_omegaM_succ hm)
    rw [natToF_succ F hm]; have h0m : (0 : ElemM F) ≤ natToF F hm := ih
    exact add_nonneg h0m zero_le_one

lemma natToF_pos_of_ne_zero (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N)
    (hne : k ≠ emptyM N) : (0 : ElemM F) < natToF F hk := by
  have hP : Def1 N (fun k => k ≠ emptyM N → ∃ m : N, m ∈ₘ omegaM N ∧ k = succOrdM m) :=
    (Def1.eq_const (emptyM N)).not.imp
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM N))).and
        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
  obtain ⟨m, hm, rfl⟩ := omegaM_ind hP (fun h => (h rfl).elim) (fun m hm _ _ => ⟨m, hm,
    rfl⟩) k hk hne
  rw [natToF_succ F hm]
  have := natToF_nonneg F hm
  linarith

/-- Internal Archimedean property: for every `x : ElemM F`, there exists `k ∈ₘ omegaM N` with `x <
  natToF F k`. -/
theorem archimedeanM (F : CompleteOrderedFieldM N) (x : ElemM F) :
    ∃ k : N, ∃ hk : k ∈ₘ omegaM N, x < natToF F hk := by
  by_contra hno
  push Not at hno
  have hdef : DefFn1 N (fun k => natEmbedFunc F ⬝ₘ k) := DefFn2.fix_left defFn2_appM (natEmbedFunc
    F)
  let S := imageM (omegaM N) hdef
  have hSR : S ⊆ₘ F.R := fun y hy => by
    rcases (mem_imageM hdef).mp hy with ⟨k, hk, rfl⟩
    exact natEmbedFunc_mem_R F hk
  have hSne : ∃ y : N, y ∈ₘ S := ⟨F.zero, (mem_imageM hdef).mpr ⟨emptyM N, mem_omegaM_zero,
    (natEmbedFunc_spec F).2.1⟩⟩
  have hSbdd : ∀ y : N, (hy : y ∈ₘ S) → (⟨y, hSR y hy⟩ : ElemM F) ≤ x := fun y hy => by
    rcases (mem_imageM hdef).mp hy with ⟨k, hk, rfl⟩
    exact hno k hk
  obtain ⟨s, hs_ub, hs_lub⟩ := ElemM.exists_lubM hSR hSne ⟨x, hSbdd⟩
  have hnot_ub : ¬ (∀ y : N, (hy : y ∈ₘ S) → (⟨y, hSR y hy⟩ : ElemM F) ≤ s - 1) := fun h => by
    have := hs_lub (s - 1) h; linarith
  push Not at hnot_ub
  obtain ⟨y, hyS, hygt⟩ := hnot_ub
  rcases (mem_imageM hdef).mp hyS with ⟨k, hk, rfl⟩
  have hmem_succ : (natToF F (mem_omegaM_succ hk)).val ∈ₘ S :=
    (mem_imageM hdef).mpr ⟨succOrdM k, mem_omegaM_succ hk, rfl⟩
  have hle : natToF F (mem_omegaM_succ hk) ≤ s := hs_ub _ hmem_succ
  rw [natToF_succ F hk] at hle
  have hygt' : s - 1 < natToF F hk := hygt
  linarith

/-- The rational elements of an internal ordered field form a definable predicate. -/
lemma def1_isRatM (F : CompleteOrderedFieldM N) :
    Def1 N (fun x => ∃ a b c : N, a ∈ₘ omegaM N ∧ b ∈ₘ omegaM N ∧ c ∈ₘ omegaM N ∧
      c ≠ emptyM N ∧
      (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM x (natEmbedFunc F ⬝ₘ c)) (natEmbedFunc F ⬝ₘ b)) =
        (natEmbedFunc F ⬝ₘ a)) := by
  have h4 : Definable N (k := 4) (fun xs =>
      xs 1 ∈ₘ omegaM N ∧ xs 2 ∈ₘ omegaM N ∧ xs 3 ∈ₘ omegaM N ∧ xs 3 ≠ emptyM N ∧
      (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM (xs 0) (natEmbedFunc F ⬝ₘ xs 3)) (natEmbedFunc F ⬝ₘ xs 2)) =
        (natEmbedFunc F ⬝ₘ xs 1)) := by
    have hm1 : Definable N (k := 4) (fun xs => xs 1 ∈ₘ omegaM N) :=
      Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM N))
    have hm2 : Definable N (k := 4) (fun xs => xs 2 ∈ₘ omegaM N) :=
      Definable.reindex (g := (![2] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM N))
    have hm3 : Definable N (k := 4) (fun xs => xs 3 ∈ₘ omegaM N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM N))
    have hne3 : Definable N (k := 4) (fun xs => xs 3 ≠ emptyM N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.eq_const (emptyM N)).not
    have heq_f : Definable N (k := 4) (fun xs =>
        (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM (xs 0) (natEmbedFunc F ⬝ₘ xs 3)) (natEmbedFunc F ⬝ₘ xs
          2)) =
          (natEmbedFunc F ⬝ₘ xs 1)) := by
      have h_na : Definable N (k := 8) (fun ys => (natEmbedFunc F ⬝ₘ ys 1) = ys 4) :=
        Definable.reindex (g := (![1, 4] : Fin 2 → Fin 8)) (DefFn2.fix_left defFn2_appM
          (natEmbedFunc F))
      have h_nb : Definable N (k := 8) (fun ys => (natEmbedFunc F ⬝ₘ ys 2) = ys 5) :=
        Definable.reindex (g := (![2, 5] : Fin 2 → Fin 8)) (DefFn2.fix_left defFn2_appM
          (natEmbedFunc F))
      have h_nc : Definable N (k := 8) (fun ys => (natEmbedFunc F ⬝ₘ ys 3) = ys 6) :=
        Definable.reindex (g := (![3, 6] : Fin 2 → Fin 8)) (DefFn2.fix_left defFn2_appM
          (natEmbedFunc F))
      have h_xc : Definable N (k := 8) (fun ys => (F.mul ⬝ₘ opairM (ys 0) (ys 6)) = ys 7) :=
        Definable.reindex (g := (![0, 6, 7] : Fin 3 → Fin 8)) (ElemM.defFn2_mulF F)
      have h_sum : Definable N (k := 8) (fun ys => (F.add ⬝ₘ opairM (ys 7) (ys 5)) = ys 4) :=
        Definable.reindex (g := (![7, 5, 4] : Fin 3 → Fin 8)) (ElemM.defFn2_addF F)
      have h8 := h_na.and (h_nb.and (h_nc.and (h_xc.and h_sum)))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨na, nb, nc, xc, h1, h2, h3, h4, h5⟩
          change (natEmbedFunc F ⬝ₘ xs 1) = na at h1
          change (natEmbedFunc F ⬝ₘ xs 2) = nb at h2
          change (natEmbedFunc F ⬝ₘ xs 3) = nc at h3
          change (F.mul ⬝ₘ opairM (xs 0) nc) = xc at h4
          change (F.add ⬝ₘ opairM xc nb) = na at h5
          rw [h3, h4, h2, h5, ← h1]
        · intro heq
          exact ⟨natEmbedFunc F ⬝ₘ xs 1, natEmbedFunc F ⬝ₘ xs 2, natEmbedFunc F ⬝ₘ xs 3,
            F.mul ⬝ₘ opairM (xs 0) (natEmbedFunc F ⬝ₘ xs 3), rfl, rfl, rfl, rfl, heq⟩
    exact hm1.and (hm2.and (hm3.and (hne3.and heq_f)))
  exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs => Iff.rfl

/-- Internal set of rationals `ratSetM F ⊆ₘ F.R`: all `(natToF a - natToF b) / natToF c`
  (`c ≠ 0`). -/
noncomputable def ratSetM (F : CompleteOrderedFieldM N) : N :=
  sepM F.R (def1_isRatM F)

lemma mem_ratSetM {F : CompleteOrderedFieldM N} {x : N} :
    x ∈ₘ ratSetM F ↔ ∃ hx : x ∈ₘ F.R, ∃ a b c : N, ∃ (ha : a ∈ₘ omegaM N) (hb : b ∈ₘ omegaM N)
      (hc : c ∈ₘ omegaM N), c ≠ emptyM N ∧
      (⟨x, hx⟩ : ElemM F) = (natToF F ha - natToF F hb) / natToF F hc := by
  unfold ratSetM
  rw [mem_sepM (def1_isRatM F)]
  constructor
  · rintro ⟨hx, a, b, c, ha, hb, hc, hcne, hEq⟩
    refine ⟨hx, a, b, c, ha, hb, hc, hcne, ?_⟩
    have hc_pos : (0 : ElemM F) < natToF F hc := natToF_pos_of_ne_zero F hc hcne
    have hc_ne : natToF F hc ≠ 0 := ne_of_gt hc_pos
    have hEq' : (⟨x, hx⟩ : ElemM F) * natToF F hc + natToF F hb = natToF F ha := ElemM.ext hEq
    rw [eq_div_iff hc_ne]; linarith
  · rintro ⟨hx, a, b, c, ha, hb, hc, hcne, hEq⟩
    refine ⟨hx, a, b, c, ha, hb, hc, hcne, ?_⟩
    have hc_pos : (0 : ElemM F) < natToF F hc := natToF_pos_of_ne_zero F hc hcne
    have hc_ne : natToF F hc ≠ 0 := ne_of_gt hc_pos
    have h1 : (⟨x, hx⟩ : ElemM F) * natToF F hc + natToF F hb = natToF F ha := by
      rw [hEq, div_mul_cancel₀ _ hc_ne]; ring
    exact congrArg ElemM.val h1

lemma ratSetM_sub (F : CompleteOrderedFieldM N) : ratSetM F ⊆ₘ F.R := fun _ hx => (mem_ratSetM.mp
  hx).1

/-- `ratSetM F` is countable inside `N ⊨ ZFC`: `CardLeM (ratSetM F) (omegaM N)`. -/
lemma cardLeM_ratSetM (F : CompleteOrderedFieldM N) : CardLeM (ratSetM F) (omegaM N) := by
  set ω := omegaM N
  have hω_inf : IsInfCardinalM ω := ⟨omegaM_isCardinal (M := N), subM_refl ω⟩
  let Dom := ω ×ₘ (ω ×ₘ (ω \ₘ singM (emptyM N)))
  have hDom_cnt : CardLeM Dom ω :=
    cardLeM_prod hω_inf (cardLeM_refl ω)
      (cardLeM_prod hω_inf (cardLeM_refl ω) (cardLeM_of_subM fun z hz => (mem_sdiffM.mp hz).1))
  have hex_val : ∀ t : N, ∃ y : N,
      (t ∈ₘ Dom ∧ y ∈ₘ F.R ∧
        (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM y (natEmbedFunc F ⬝ₘ sndM (sndM t)))
          (natEmbedFunc F ⬝ₘ fstM (sndM t))) = (natEmbedFunc F ⬝ₘ fstM t)) ∨
      (¬ (t ∈ₘ Dom) ∧ y = F.zero) := fun t => by
    by_cases ht : t ∈ₘ Dom
    · rcases mem_prodM.mp ht with ⟨a, ha, bc, hbc, rfl⟩
      rcases mem_prodM.mp hbc with ⟨b, hb, c, hc', rfl⟩
      rcases mem_sdiffM.mp hc' with ⟨hc, hcne'⟩
      have hcne : c ≠ emptyM N := fun h => hcne' (mem_singM.mpr h)
      have hc_ne : natToF F hc ≠ 0 := ne_of_gt (natToF_pos_of_ne_zero F hc hcne)
      let q : ElemM F := (natToF F ha - natToF F hb) / natToF F hc
      refine ⟨q.val, Or.inl ⟨ht, q.mem, ?_⟩⟩
      rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM]
      exact congrArg ElemM.val (show q * natToF F hc + natToF F hb = natToF F ha by
        dsimp only [q]; rw [div_mul_cancel₀ _ hc_ne]; ring)
    · exact ⟨F.zero, Or.inr ⟨ht, rfl⟩⟩
  let qFun : N → N := fun t => Classical.choose (hex_val t)
  have hqFun_spec := fun t => Classical.choose_spec (hex_val t)
  have hqFun_def : DefFn1 N qFun := by
    have heq_rel : Def2 N (fun t y =>
        (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM y (natEmbedFunc F ⬝ₘ sndM (sndM t)))
          (natEmbedFunc F ⬝ₘ fstM (sndM t))) = (natEmbedFunc F ⬝ₘ fstM t)) := by
      have h1 : Definable N (k := 6) (fun zs => (natEmbedFunc F ⬝ₘ fstM (zs 0)) = zs 2) :=
        Definable.reindex (g := (![0, 2] : Fin 2 → Fin 6))
          (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_appM (natEmbedFunc F)))
      have h2 : Definable N (k := 6) (fun zs => (natEmbedFunc F ⬝ₘ fstM (sndM (zs 0))) = zs 3) :=
        Definable.reindex (g := (![0, 3] : Fin 2 → Fin 6))
          (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_fstM) (DefFn2.fix_left defFn2_appM
            (natEmbedFunc F)))
      have h3 : Definable N (k := 6) (fun zs => (natEmbedFunc F ⬝ₘ sndM (sndM (zs 0))) = zs 4) :=
        Definable.reindex (g := (![0, 4] : Fin 2 → Fin 6))
          (DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_sndM) (DefFn2.fix_left defFn2_appM
            (natEmbedFunc F)))
      have h4 : Definable N (k := 6) (fun zs => (F.mul ⬝ₘ opairM (zs 1) (zs 4)) = zs 5) :=
        Definable.reindex (g := (![1, 4, 5] : Fin 3 → Fin 6)) (ElemM.defFn2_mulF F)
      have h5 : Definable N (k := 6) (fun zs => (F.add ⬝ₘ opairM (zs 5) (zs 3)) = zs 2) :=
        Definable.reindex (g := (![5, 3, 2] : Fin 3 → Fin 6)) (ElemM.defFn2_addF F)
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex
        (h1.and (h2.and (h3.and (h4.and h5)))))))).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨na, nb, nc, yc, e1, e2, e3, e4, e5⟩
            change (natEmbedFunc F ⬝ₘ fstM (xs 0)) = na at e1
            change (natEmbedFunc F ⬝ₘ fstM (sndM (xs 0))) = nb at e2
            change (natEmbedFunc F ⬝ₘ sndM (sndM (xs 0))) = nc at e3
            change (F.mul ⬝ₘ opairM (xs 1) nc) = yc at e4
            change (F.add ⬝ₘ opairM yc nb) = na at e5
            rw [e3, e4, e2, e5, ← e1]
          · intro h
            exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩
    have hb1 : Def2 N (fun t y => t ∈ₘ Dom ∧ y ∈ₘ F.R ∧
        (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM y (natEmbedFunc F ⬝ₘ sndM (sndM t)))
          (natEmbedFunc F ⬝ₘ fstM (sndM t))) = (natEmbedFunc F ⬝ₘ fstM t)) :=
      (Def2.of_def1_left (Def1.mem_const Dom)).and ((Def2.of_def1_right (Def1.mem_const F.R)).and
        heq_rel)
    have hb2 : Def2 N (fun t y => ¬ (t ∈ₘ Dom) ∧ y = F.zero) :=
      (Def2.of_def1_left (Def1.mem_const Dom).not).and (Def2.of_def1_right (Def1.eq_const F.zero))
    refine (hb1.or hb2).iff_of_equiv fun t y => ?_
    have huniq : ∀ y₁ y₂ : N,
        ((t ∈ₘ Dom ∧ y₁ ∈ₘ F.R ∧ (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM y₁ (natEmbedFunc F ⬝ₘ sndM
          (sndM t)))
          (natEmbedFunc F ⬝ₘ fstM (sndM t))) = (natEmbedFunc F ⬝ₘ fstM t)) ∨ (¬ (t ∈ₘ Dom) ∧ y₁ =
            F.zero)) →
        ((t ∈ₘ Dom ∧ y₂ ∈ₘ F.R ∧ (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM y₂ (natEmbedFunc F ⬝ₘ sndM
          (sndM t)))
          (natEmbedFunc F ⬝ₘ fstM (sndM t))) = (natEmbedFunc F ⬝ₘ fstM t)) ∨ (¬ (t ∈ₘ Dom) ∧ y₂ =
            F.zero)) →
        y₁ = y₂ := fun y₁ y₂ h1 h2 => by
      rcases h1 with ⟨ht, hy1, e1⟩ | ⟨hnt, rfl⟩
      · rcases h2 with ⟨_, hy2, e2⟩ | ⟨hnt, _⟩
        · rcases mem_prodM.mp ht with ⟨a, ha, bc, hbc, rfl⟩
          rcases mem_prodM.mp hbc with ⟨b, hb, c, hc', rfl⟩
          rcases mem_sdiffM.mp hc' with ⟨hc, hcne'⟩
          have hcne : c ≠ emptyM N := fun h => hcne' (mem_singM.mpr h)
          have hc_ne : natToF F hc ≠ 0 := ne_of_gt (natToF_pos_of_ne_zero F hc hcne)
          rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at e1 e2
          have e1' : (⟨y₁, hy1⟩ : ElemM F) * natToF F hc + natToF F hb = natToF F ha := ElemM.ext e1
          have e2' : (⟨y₂, hy2⟩ : ElemM F) * natToF F hc + natToF F hb = natToF F ha := ElemM.ext e2
          have : (⟨y₁, hy1⟩ : ElemM F) = ⟨y₂, hy2⟩ := mul_right_cancel₀ hc_ne (by linarith)
          exact congrArg ElemM.val this
        · exact (hnt ht).elim
      · rcases h2 with ⟨ht, _⟩ | ⟨_, rfl⟩
        · exact (hnt ht).elim
        · rfl
    exact ⟨fun hy => (huniq y (qFun t) hy (hqFun_spec t)).symm, fun h => h ▸ hqFun_spec t⟩
  have hmaps : ∀ t : N, t ∈ₘ Dom → qFun t ∈ₘ ratSetM F := fun t ht => by
    rcases hqFun_spec t with ⟨_, hyR, heq⟩ | ⟨hnt, _⟩
    · rcases mem_prodM.mp ht with ⟨a, ha, bc, hbc, rfl⟩
      rcases mem_prodM.mp hbc with ⟨b, hb, c, hc', rfl⟩
      rcases mem_sdiffM.mp hc' with ⟨hc, hcne'⟩
      have hcne : c ≠ emptyM N := fun h => hcne' (mem_singM.mpr h)
      have hc_ne : natToF F hc ≠ 0 := ne_of_gt (natToF_pos_of_ne_zero F hc hcne)
      dsimp only [qFun]
      generalize Classical.choose (hex_val (opairM a (opairM b c))) = qv at hyR heq ⊢
      rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at heq
      have h1 : (⟨qv, hyR⟩ : ElemM F) * natToF F hc + natToF F hb = natToF F ha := ElemM.ext heq
      exact mem_ratSetM.mpr ⟨hyR, a, b, c, ha, hb, hc, hcne, by rw [eq_div_iff hc_ne]; linarith⟩
    · exact (hnt ht).elim
  have hsurj : ∀ y : N, y ∈ₘ ratSetM F → ∃ t : N, t ∈ₘ Dom ∧ (mkFuncM Dom hqFun_def ⬝ₘ t) = y :=
    fun y hy => by
    rcases mem_ratSetM.mp hy with ⟨hyR, a, b, c, ha, hb, hc, hcne, hEq⟩
    let t := opairM a (opairM b c)
    have ht : t ∈ₘ Dom := opairM_mem_prodM.mpr ⟨ha, opairM_mem_prodM.mpr ⟨hb,
      mem_sdiffM.mpr ⟨hc, fun h => hcne (mem_singM.mp h)⟩⟩⟩
    refine ⟨t, ht, ?_⟩
    rw [appM_mkFuncM hqFun_def hmaps ht]
    rcases hqFun_spec t with ⟨_, hqR, heq⟩ | ⟨hnt, _⟩
    · dsimp only [qFun]
      generalize Classical.choose (hex_val t) = qv at hqR heq ⊢
      dsimp only [t] at heq
      rw [fstM_opairM, sndM_opairM, fstM_opairM, sndM_opairM] at heq
      have hc_ne : natToF F hc ≠ 0 := ne_of_gt (natToF_pos_of_ne_zero F hc hcne)
      have h1 : (⟨qv, hqR⟩ : ElemM F) * natToF F hc + natToF F hb = natToF F ha := ElemM.ext heq
      have h2 : (⟨qv, hqR⟩ : ElemM F) = ⟨y, hyR⟩ := by
        rw [hEq, eq_div_iff hc_ne]; linarith
      exact congrArg ElemM.val h2
    · exact (hnt ht).elim
  exact cardLeM_trans (cardLeM_of_surj (isFuncM_mkFuncM hqFun_def hmaps) hsurj) hDom_cnt

/-- Density of `ratSetM F` in `ElemM F`: between any `a < b` lies an element of `ratSetM F`. -/
theorem ratSetM_dense (F : CompleteOrderedFieldM N) {a b : ElemM F} (hab : a < b) :
    ∃ q : ElemM F, q.val ∈ₘ ratSetM F ∧ a < q ∧ q < b := by
  obtain ⟨n₀, hn₀, hn₀_gt⟩ := archimedeanM F ((1 : ElemM F) / (b - a))
  set n := succOrdM n₀
  have hn : n ∈ₘ omegaM N := mem_omegaM_succ hn₀
  have hn_ne : n ≠ emptyM N := fun h => notMem_emptyM n₀ (h ▸ mem_succOrdM.mpr (Or.inl rfl))
  have hn_pos : (0 : ElemM F) < natToF F hn := natToF_pos_of_ne_zero F hn hn_ne
  have h1_lt : 1 < natToF F hn * (b - a) := by
    have hgt : 1 / (b - a) < natToF F hn := by rw [natToF_succ F hn₀]; linarith
    have := (div_lt_iff₀ (show (0 : ElemM F) < b - a by linarith)).mp hgt
    linarith
  obtain ⟨m, hm, hm_gt⟩ := archimedeanM F (max (- (a * natToF F hn)) 0 + 1)
  have ham_pos : 0 < a * natToF F hn + natToF F hm := by
    have := le_max_left (-(a * natToF F hn)) 0; linarith
  have hP : Def1 N (fun k => k ∈ₘ omegaM N ∧
      opairM (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (natEmbedFunc F ⬝ₘ n)) (natEmbedFunc F ⬝ₘ m))
        (natEmbedFunc F ⬝ₘ k) ∈ₘ F.le ∧
      (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (natEmbedFunc F ⬝ₘ n)) (natEmbedFunc F ⬝ₘ m)) ≠
        (natEmbedFunc F ⬝ₘ k)) := by
    set lhs := F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (natEmbedFunc F ⬝ₘ n)) (natEmbedFunc F ⬝ₘ m)
    exact (Def1.mem_const (omegaM N)).and
      (((Def1.of_def2_left lhs (ElemM.def2_leF F)).comp_fn (DefFn2.fix_left defFn2_appM
        (natEmbedFunc F))).and
        ((((Def1.eq_const lhs).not).comp_fn (DefFn2.fix_left defFn2_appM (natEmbedFunc
          F))).iff_of_equiv
          fun k => by simp [ne_comm]))
  obtain ⟨k₁, hk₁, hk₁_gt⟩ := archimedeanM F (a * natToF F hn + natToF F hm)
  obtain ⟨k, _, ⟨hkω, hk_le, hk_ne⟩, hk_min⟩ := ord_least hP
    ⟨k₁, isOrdinalM_mem omegaM_isOrdinal hk₁, hk₁, hk₁_gt.1, fun h => ne_of_lt hk₁_gt (ElemM.ext h)⟩
  have hk_gt : a * natToF F hn + natToF F hm < natToF F hkω :=
    lt_of_le_of_ne hk_le fun h => hk_ne (congrArg ElemM.val h)
  have hk_ne0 : k ≠ emptyM N := fun h => by
    subst h
    have : natToF F hkω = 0 := natToF_zero F
    linarith
  have hpred : ∃ j : N, j ∈ₘ omegaM N ∧ k = succOrdM j := by
    have hR : Def1 N (fun z => z ≠ emptyM N → ∃ j : N, j ∈ₘ omegaM N ∧ z = succOrdM j) :=
      (Def1.eq_const (emptyM N)).not.imp
        (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM N))).and
          (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
    exact omegaM_ind hR (fun h0 => (h0 rfl).elim) (fun z hz _ _ => ⟨z, hz, rfl⟩) k hkω hk_ne0
  rcases hpred with ⟨j, hjω, hk_eq⟩
  have hj_le : natToF F hjω ≤ a * natToF F hn + natToF F hm := by
    by_contra hgt
    push Not at hgt
    exact hk_min j (hk_eq ▸ mem_succOrdM.mpr (Or.inl rfl))
      ⟨hjω, hgt.1, fun h => ne_of_lt hgt (ElemM.ext h)⟩
  have hk_le_hi : natToF F hkω < b * natToF F hn + natToF F hm := by
    have : natToF F hkω = natToF F hjω + 1 := by
      have h1 : natToF F hkω = natToF F (mem_omegaM_succ hjω) :=
        ElemM.ext (congrArg (fun x => natEmbedFunc F ⬝ₘ x) hk_eq)
      rw [h1, natToF_succ F hjω]
    linarith
  let q : ElemM F := (natToF F hkω - natToF F hm) / natToF F hn
  refine ⟨q, mem_ratSetM.mpr ⟨q.mem, k, m, n, hkω, hm, hn, hn_ne, rfl⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hn_pos]; linarith
  · rw [div_lt_iff₀ hn_pos]; linarith

/-- Every Dedekind-complete ordered field `F` in `N ⊨ ZFC` satisfies `CardLeM F.R (powersetM
  (omegaM N))`. -/
theorem cardLeM_R_powerset_omega (F : CompleteOrderedFieldM N) :
    CardLeM F.R (powersetM (omegaM N)) := by
  have hcut_def : DefFn1 N (fun x => sepM (ratSetM F) (Def1.of_def2_right x (ElemM.def2_leF F)))
    := by
    have h3 : Def3 N (fun x y q => q ∈ₘ y ↔ q ∈ₘ ratSetM F ∧ opairM q x ∈ₘ F.le) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        ((Def3.of_def1_2 (Def1.mem_const (ratSetM F))).and (Def3.of_def2_02 (ElemM.def2_leF
          F).swap))
    have h2 : Def2 N (fun x y => ∀ q : N, q ∈ₘ y ↔ q ∈ₘ ratSetM F ∧ opairM q x ∈ₘ F.le) :=
      Def2.all_of_def3 h3
    exact h2.iff_of_equiv fun x y => by
      constructor
      · intro hy; apply extM; intro q
        rw [mem_sepM (Def1.of_def2_right x (ElemM.def2_leF F))]; exact (hy q).symm
      · intro hy q; subst hy
        exact mem_sepM (Def1.of_def2_right x (ElemM.def2_leF F))
  have hmaps : ∀ x : N, x ∈ₘ F.R →
      sepM (ratSetM F) (Def1.of_def2_right x (ElemM.def2_leF F)) ∈ₘ powersetM (ratSetM F) :=
        fun x _ =>
    mem_powersetM.mpr (sepM_sub _)
  let φ := mkFuncM F.R hcut_def
  have hφ_inj : IsInjM φ F.R (powersetM (ratSetM F)) := by
    refine ⟨isFuncM_mkFuncM hcut_def hmaps, fun a ha b hb hab => ?_⟩
    rw [appM_mkFuncM hcut_def hmaps ha, appM_mkFuncM hcut_def hmaps hb] at hab
    by_contra hne
    rcases lt_or_gt_of_ne (show (⟨a, ha⟩ : ElemM F) ≠ ⟨b, hb⟩ from fun h => hne
      (congrArg ElemM.val h)) with hlt | hgt
    · obtain ⟨q, hqQ, haq, hqb⟩ := ratSetM_dense F hlt
      have hqb_mem : q.val ∈ₘ sepM (ratSetM F) (Def1.of_def2_right b (ElemM.def2_leF F)) :=
        (mem_sepM (Def1.of_def2_right b (ElemM.def2_leF F))).mpr ⟨hqQ, hqb.1⟩
      rw [← hab] at hqb_mem
      have hqa : q ≤ ⟨a, ha⟩ := ((mem_sepM (Def1.of_def2_right a (ElemM.def2_leF F))).mp hqb_mem).2
      exact not_lt_of_ge hqa haq
    · obtain ⟨q, hqQ, hbq, hqa⟩ := ratSetM_dense F hgt
      have hqa_mem : q.val ∈ₘ sepM (ratSetM F) (Def1.of_def2_right a (ElemM.def2_leF F)) :=
        (mem_sepM (Def1.of_def2_right a (ElemM.def2_leF F))).mpr ⟨hqQ, hqa.1⟩
      rw [hab] at hqa_mem
      have hqb : q ≤ ⟨b, hb⟩ := ((mem_sepM (Def1.of_def2_right b (ElemM.def2_leF F))).mp hqa_mem).2
      exact not_lt_of_ge hqb hbq
  obtain ⟨e, he_inj⟩ := cardLeM_ratSetM F
  have himg_def : DefFn1 N (fun S => imageM S (DefFn2.fix_left defFn2_appM e)) := by
    have h3 : Def3 N (fun S T y => y ∈ₘ T ↔ ∃ x : N, x ∈ₘ S ∧ (e ⬝ₘ x) = y) :=
      (Def3.of_def2_12 Def2.mem.swap).iff
        (Def3.of_def2_02 (Def2.ex_of_def3
          ((Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM
            e).swap))))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun S T => by
      constructor
      · intro h; apply extM; intro y
        rw [mem_imageM (DefFn2.fix_left defFn2_appM e)]; exact (h y).symm
      · intro h y; subst h; exact mem_imageM (DefFn2.fix_left defFn2_appM e)
  have himg_maps : ∀ S : N, S ∈ₘ powersetM (ratSetM F) →
      imageM S (DefFn2.fix_left defFn2_appM e) ∈ₘ powersetM (omegaM N) := fun S hS =>
    mem_powersetM.mpr fun y hy => by
      rcases (mem_imageM (DefFn2.fix_left defFn2_appM e)).mp hy with ⟨x, hxS, rfl⟩
      exact appM_mem he_inj.1 (mem_powersetM.mp hS x hxS)
  let ψ := mkFuncM (powersetM (ratSetM F)) himg_def
  have hψ_inj : IsInjM ψ (powersetM (ratSetM F)) (powersetM (omegaM N)) := by
    refine ⟨isFuncM_mkFuncM himg_def himg_maps, fun S₁ hS₁ S₂ hS₂ hEq => ?_⟩
    rw [appM_mkFuncM himg_def himg_maps hS₁, appM_mkFuncM himg_def himg_maps hS₂] at hEq
    apply extM; intro x
    constructor
    · intro hx1
      have hmem : (e ⬝ₘ x) ∈ₘ imageM S₂ (DefFn2.fix_left defFn2_appM e) :=
        hEq ▸ (mem_imageM (DefFn2.fix_left defFn2_appM e)).mpr ⟨x, hx1, rfl⟩
      rcases (mem_imageM (DefFn2.fix_left defFn2_appM e)).mp hmem with ⟨x₂, hx₂, heq⟩
      have := he_inj.2 x (mem_powersetM.mp hS₁ x hx1) x₂ (mem_powersetM.mp hS₂ x₂ hx₂) heq.symm
      rwa [this]
    · intro hx2
      have hmem : (e ⬝ₘ x) ∈ₘ imageM S₁ (DefFn2.fix_left defFn2_appM e) :=
        hEq.symm ▸ (mem_imageM (DefFn2.fix_left defFn2_appM e)).mpr ⟨x, hx2, rfl⟩
      rcases (mem_imageM (DefFn2.fix_left defFn2_appM e)).mp hmem with ⟨x₁, hx₁, heq⟩
      have := he_inj.2 x (mem_powersetM.mp hS₂ x hx2) x₁ (mem_powersetM.mp hS₁ x₁ hx₁) heq.symm
      rwa [this]
  exact cardLeM_trans ⟨φ, hφ_inj⟩ ⟨ψ, hψ_inj⟩

/-- Open interval `(a, b) = {x ∈ F.R | a < x < b}` as an internal set in `N`. -/
noncomputable def openIntervalM (F : CompleteOrderedFieldM N) (a b : ElemM F) : N :=
  sepM F.R
    (((Def1.of_def2_left a.val (ElemM.def2_leF F)).and (Def1.eq_const a.val).not).and
     ((Def1.of_def2_right b.val (ElemM.def2_leF F)).and (Def1.eq_const b.val).not))

lemma mem_openIntervalM {F : CompleteOrderedFieldM N} {a b : ElemM F} {x : N} :
    x ∈ₘ openIntervalM F a b ↔ ∃ hx : x ∈ₘ F.R, a < ⟨x, hx⟩ ∧ ⟨x, hx⟩ < b := by
  unfold openIntervalM
  rw [mem_sepM]
  constructor
  · rintro ⟨hx, ⟨hale, hane⟩, ⟨hble, hbne⟩⟩
    exact ⟨hx, lt_of_le_of_ne hale (fun h => hane (congrArg ElemM.val h).symm),
      lt_of_le_of_ne hble (fun h => hbne (congrArg ElemM.val h))⟩
  · rintro ⟨hx, ha, hb⟩
    exact ⟨hx, ⟨ha.1, fun h => ne_of_lt ha (ElemM.ext h.symm)⟩,
      ⟨hb.1, fun h => ne_of_lt hb (ElemM.ext h)⟩⟩

private def IsDigitPartialSum (F : CompleteOrderedFieldM N) (pow4 : N)
    (two : ElemM F) (S f : N) : Prop :=
    IsFuncM f (omegaM N) F.R ∧ (f ⬝ₘ emptyM N) = F.zero ∧
    ∀ k : N, k ∈ₘ omegaM N →
      ((k ∈ₘ S ∧ (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM two.val
        (pow4 ⬝ₘ succOrdM k)))) ∨
       (¬ (k ∈ₘ S) ∧ (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (pow4 ⬝ₘ succOrdM k))))

private lemma exists_digitPartialSum (F : CompleteOrderedFieldM N) (pow4 : N)
    (two : ElemM F) (hpow4_R : ∀ k : N, k ∈ₘ omegaM N → (pow4 ⬝ₘ k) ∈ₘ F.R) (S : N) :
    ∃ f : N, IsDigitPartialSum F pow4 two S f := by
  have hstep_ex : ∀ g : N, ∃ y : N,
      ((∃ j : N, j ∈ₘ omegaM N ∧ domM g = succOrdM j ∧
        ((j ∈ₘ S ∧ y = (F.add ⬝ₘ opairM (g ⬝ₘ j) (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM
          j)))) ∨
         (¬ (j ∈ₘ S) ∧ y = (F.add ⬝ₘ opairM (g ⬝ₘ j) (pow4 ⬝ₘ succOrdM j))))) ∨
       ((¬ ∃ j : N, j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧ y = F.zero)) := fun g => by
    by_cases hex : ∃ j : N, j ∈ₘ omegaM N ∧ domM g = succOrdM j
    · rcases hex with ⟨j, hj, hdom⟩
      by_cases hjS : j ∈ₘ S
      · exact ⟨_, Or.inl ⟨j, hj, hdom, Or.inl ⟨hjS, rfl⟩⟩⟩
      · exact ⟨_, Or.inl ⟨j, hj, hdom, Or.inr ⟨hjS, rfl⟩⟩⟩
    · exact ⟨F.zero, Or.inr ⟨hex, rfl⟩⟩
  let stepG : N → N := fun g => Classical.choose (hstep_ex g)
  have hstepG_spec := fun g => Classical.choose_spec (hstep_ex g)
  have hstepG_def : DefFn1 N stepG := by
    have hterm1 : Def3 N (fun g y j => (F.add ⬝ₘ opairM (g ⬝ₘ j) (F.mul ⬝ₘ opairM two.val
      (pow4 ⬝ₘ succOrdM j))) = y) := by
      have h1 : Definable N (k := 5) (fun zs => (zs 0 ⬝ₘ zs 2) = zs 3) :=
        Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 5)) defFn2_appM
      have h2 : Definable N (k := 5) (fun zs => (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM
        (zs 2))) = zs 4) :=
        Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5))
          (DefFn1.comp (DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_appM pow4))
            (DefFn2.fix_left (ElemM.defFn2_mulF F) two.val))
      have h3 : Definable N (k := 5) (fun zs => (F.add ⬝ₘ opairM (zs 3) (zs 4)) = zs 1) :=
        Definable.reindex (g := (![3, 4, 1] : Fin 3 → Fin 5)) (ElemM.defFn2_addF F)
      exact (Definable.ex (Definable.ex (h1.and (h2.and h3)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, e1, e2, e3⟩
          change (xs 0 ⬝ₘ xs 2) = a at e1
          change (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM (xs 2))) = b at e2
          change (F.add ⬝ₘ opairM a b) = xs 1 at e3
          rw [← e1, ← e2] at e3; exact e3
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    have hterm2 : Def3 N (fun g y j => (F.add ⬝ₘ opairM (g ⬝ₘ j) (pow4 ⬝ₘ succOrdM j)) = y) := by
      have h1 : Definable N (k := 5) (fun zs => (zs 0 ⬝ₘ zs 2) = zs 3) :=
        Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 5)) defFn2_appM
      have h2 : Definable N (k := 5) (fun zs => (pow4 ⬝ₘ succOrdM (zs 2)) = zs 4) :=
        Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5))
          (DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_appM pow4))
      have h3 : Definable N (k := 5) (fun zs => (F.add ⬝ₘ opairM (zs 3) (zs 4)) = zs 1) :=
        Definable.reindex (g := (![3, 4, 1] : Fin 3 → Fin 5)) (ElemM.defFn2_addF F)
      exact (Definable.ex (Definable.ex (h1.and (h2.and h3)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, e1, e2, e3⟩
          change (xs 0 ⬝ₘ xs 2) = a at e1
          change (pow4 ⬝ₘ succOrdM (xs 2)) = b at e2
          change (F.add ⬝ₘ opairM a b) = xs 1 at e3
          rw [← e1, ← e2] at e3; exact e3
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    have hdom_succ : Def2 N (fun g j => j ∈ₘ omegaM N ∧ domM g = succOrdM j) :=
      (Def2.of_def1_right (Def1.mem_const (omegaM N))).and
        ((Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12
          defFn1_succOrdM))).iff_of_equiv
          fun g j => ⟨fun ⟨d, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨domM g, rfl, h.symm⟩⟩)
    have hb1 : Def2 N (fun g y => ∃ j : N, (j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧
        ((j ∈ₘ S ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM j))) =
          y) ∨
         (¬ (j ∈ₘ S) ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (pow4 ⬝ₘ succOrdM j)) = y))) :=
      Def2.ex_of_def3 ((Def3.of_def2_02 hdom_succ).and
        (((Def3.of_def1_2 (Def1.mem_const S)).and hterm1).or
         ((Def3.of_def1_2 (Def1.mem_const S).not).and hterm2)))
    have hb2 : Def2 N (fun g y => (¬ ∃ j : N, j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧ y =
      F.zero) :=
      (Def2.of_def1_left (Def1.ex_of_def2 hdom_succ).not).and (Def2.of_def1_right (Def1.eq_const
        F.zero))
    refine (hb1.or hb2).iff_of_equiv fun g y => ?_
    have huniq : ∀ y₁ y₂ : N,
        ((∃ j : N, (j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧
          ((j ∈ₘ S ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM j))) =
            y₁) ∨
           (¬ (j ∈ₘ S) ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (pow4 ⬝ₘ succOrdM j)) = y₁))) ∨
         ((¬ ∃ j : N, j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧ y₁ = F.zero)) →
        ((∃ j : N, (j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧
          ((j ∈ₘ S ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM j))) =
            y₂) ∨
           (¬ (j ∈ₘ S) ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (pow4 ⬝ₘ succOrdM j)) = y₂))) ∨
         ((¬ ∃ j : N, j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧ y₂ = F.zero)) → y₁ = y₂ :=
           fun y₁ y₂ h1 h2 => by
      rcases h1 with ⟨j₁, ⟨hj₁, hd₁⟩, hr₁⟩ | ⟨hno, rfl⟩
      · rcases h2 with ⟨j₂, ⟨hj₂, hd₂⟩, hr₂⟩ | ⟨hno, _⟩
        · have hj : j₁ = j₂ := succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hj₁)
            (isOrdinalM_mem omegaM_isOrdinal hj₂) (hd₁.symm.trans hd₂)
          subst hj
          rcases hr₁ with ⟨hs, rfl⟩ | ⟨hns, rfl⟩ <;> rcases hr₂ with ⟨hs2, rfl⟩ | ⟨hns2, rfl⟩
          · rfl
          · exact (hns2 hs).elim
          · exact (hns hs2).elim
          · rfl
        · exact (hno ⟨j₁, hj₁, hd₁⟩).elim
      · rcases h2 with ⟨j₂, ⟨hj₂, hd₂⟩, _⟩ | ⟨_, rfl⟩
        · exact (hno ⟨j₂, hj₂, hd₂⟩).elim
        · rfl
    have hsp : (∃ j : N, (j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧
          ((j ∈ₘ S ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM j))) =
            stepG g) ∨
           (¬ (j ∈ₘ S) ∧ (F.add ⬝ₘ opairM (g ⬝ₘ j) (pow4 ⬝ₘ succOrdM j)) = stepG g))) ∨
         ((¬ ∃ j : N, j ∈ₘ omegaM N ∧ domM g = succOrdM j) ∧ stepG g = F.zero) := by
      rcases hstepG_spec g with ⟨j, hj, hd, hr⟩ | ⟨hno, heq⟩
      · rcases hr with ⟨hs, heq⟩ | ⟨hns, heq⟩
        · exact Or.inl ⟨j, ⟨hj, hd⟩, Or.inl ⟨hs, heq.symm⟩⟩
        · exact Or.inl ⟨j, ⟨hj, hd⟩, Or.inr ⟨hns, heq.symm⟩⟩
      · exact Or.inr ⟨hno, heq⟩
    exact ⟨fun hy => (huniq y (stepG g) hy hsp).symm, fun h => h ▸ hsp⟩
  obtain ⟨f, hrec⟩ := transfinite_rec hstepG_def (omegaM N) omegaM_isOrdinal
  have hf0 : (f ⬝ₘ emptyM N) = F.zero := by
    rw [hrec.2.2 _ mem_omegaM_zero]
    have hdom0 : domM (restrictM f (emptyM N)) = emptyM N := extM fun z => by
      rw [mem_domM]
      refine ⟨fun ⟨b, hb⟩ => ?_, fun hz => (notMem_emptyM z hz).elim⟩
      rcases mem_restrictM.mp hb with ⟨_, a, ha, _, _⟩
      exact (notMem_emptyM a ha).elim
    rcases hstepG_spec (restrictM f (emptyM N)) with ⟨j, _, hd, _⟩ | ⟨_, heq⟩
    · rw [hdom0] at hd
      exact (notMem_emptyM j (hd ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
    · exact heq
  have hfs : ∀ k : N, k ∈ₘ omegaM N →
      ((k ∈ₘ S ∧ (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM two.val
        (pow4 ⬝ₘ succOrdM k)))) ∨
       (¬ (k ∈ₘ S) ∧ (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (pow4 ⬝ₘ succOrdM k)))) :=
         fun k hk => by
    rw [hrec.2.2 _ (mem_omegaM_succ hk)]
    have hdomk : domM (restrictM f (succOrdM k)) = succOrdM k := extM fun z => by
      rw [mem_domM]
      constructor
      · rintro ⟨b, hb⟩
        rcases mem_restrictM.mp hb with ⟨_, a, ha, _, hEq⟩
        rw [(opairM_inj hEq).1]; exact ha
      · intro hz
        have hzω : z ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hk) z hz
        exact ⟨f ⬝ₘ z, mem_restrictM.mpr ⟨opairM_appM_mem hrec.2.1 hzω, z, hz, f ⬝ₘ z, rfl⟩⟩
    have happk : (restrictM f (succOrdM k) ⬝ₘ k) = (f ⬝ₘ k) := by
      have hmem : opairM k (f ⬝ₘ k) ∈ₘ restrictM f (succOrdM k) :=
        mem_restrictM.mpr ⟨opairM_appM_mem hrec.2.1 hk, k, mem_succOrdM.mpr (Or.inl rfl),
          f ⬝ₘ k, rfl⟩
      have hr_fn : IsFuncM (restrictM f (succOrdM k)) (succOrdM k) (ranM f) := by
        refine ⟨fun p hp => ?_, fun a ha => ?_⟩
        · rcases mem_restrictM.mp hp with ⟨hpf, a, ha, b, rfl⟩
          exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hpf⟩⟩
        · have haω : a ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hk) a ha
          obtain ⟨b, hb, hab, huniq⟩ := hrec.2.1.2 a haω
          exact ⟨b, hb, mem_restrictM.mpr ⟨hab, a, ha, b, rfl⟩, fun y hy => huniq y
            (mem_restrictM.mp hy).1⟩
      exact appM_eq_of_mem hr_fn hmem
    rcases hstepG_spec (restrictM f (succOrdM k)) with ⟨j, hj, hd, hr⟩ | ⟨hno, _⟩
    · rw [hdomk] at hd
      have hjk : k = j := succOrdM_inj (isOrdinalM_mem omegaM_isOrdinal hk)
        (isOrdinalM_mem omegaM_isOrdinal hj) hd
      subst hjk
      rwa [happk] at hr
    · exact (hno ⟨k, hk, hdomk⟩).elim
  have hf_R : ∀ k : N, k ∈ₘ omegaM N → (f ⬝ₘ k) ∈ₘ F.R := by
    have hP : Def1 N (fun k => (f ⬝ₘ k) ∈ₘ F.R) :=
      (Def1.mem_const F.R).comp_fn (DefFn2.fix_left defFn2_appM f)
    refine omegaM_ind hP (by rw [hf0]; exact F.zero_mem) fun m hm ih => ?_
    rcases hfs m hm with ⟨_, heq⟩ | ⟨_, heq⟩
    · rw [heq]
      exact appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨ih,
        appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨two.mem, hpow4_R _ (mem_omegaM_succ hm)⟩)⟩)
    · rw [heq]
      exact appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨ih, hpow4_R _ (mem_omegaM_succ hm)⟩)
  have hf_fn : IsFuncM f (omegaM N) F.R := by
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · rcases mem_prodM.mp (hrec.2.1.1 p hp) with ⟨a, ha, y, _, rfl⟩
      have hy : y = (f ⬝ₘ a) := (appM_eq_of_mem hrec.2.1 hp).symm
      rw [hy]; exact opairM_mem_prodM.mpr ⟨ha, hf_R a ha⟩
    · obtain ⟨b, _, hab, huniq⟩ := hrec.2.1.2 a ha
      have hb : b = (f ⬝ₘ a) := (appM_eq_of_mem hrec.2.1 hab).symm
      exact ⟨b, hb ▸ hf_R a ha, hab, huniq⟩
  exact ⟨f, hf_fn, hf0, hfs⟩

private noncomputable def digitPower (F : CompleteOrderedFieldM N) (pow4 : N)
    (hpow4_R : ∀ k : N, k ∈ₘ omegaM N → (pow4 ⬝ₘ k) ∈ₘ F.R)
    {k : N} (hk : k ∈ₘ omegaM N) : ElemM F :=
  ⟨pow4 ⬝ₘ k, hpow4_R k hk⟩

private lemma digitPartialSum_estimates (F : CompleteOrderedFieldM N) (pow4 : N)
    (hpow4_R : ∀ k : N, k ∈ₘ omegaM N → (pow4 ⬝ₘ k) ∈ₘ F.R)
    (inv4 : ElemM F) (hmul4 : (1 + 1 + 1 + 1 : ElemM F) * inv4 = 1) :
    let p4 := @digitPower N _ _ F pow4 hpow4_R
    (p4 (mem_omegaM_zero (M := N)) = 1) →
    (∀ {k : N} (hk : k ∈ₘ omegaM N), p4 (mem_omegaM_succ hk) = p4 hk * inv4) →
    (∀ {k : N} (hk : k ∈ₘ omegaM N), (0 : ElemM F) < p4 hk) →
    let IsPS := IsDigitPartialSum F pow4 (1 + 1)
    (∀ {S f : N} (hf : IsPS S f),
      (∀ k : N, (hk : k ∈ₘ omegaM N) →
        (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + (2 : ElemM F) / 3 * p4 hk ≤ 2 / 3) ∧
      (∀ k : N, (hk : k ∈ₘ omegaM N) →
        (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) ≤
          ⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩)) ∧
    (∀ {S f : N} (hf : IsPS S f) {j : N} (hj : j ∈ₘ omegaM N) {k : N} (hk : k ∈ₘ omegaM N),
      j ⊆ₘ k →
      (⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ : ElemM F) ≤ ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ ∧
      (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + (2 : ElemM F) / 3 * p4 hk ≤
        ⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ + (2 : ElemM F) / 3 * p4 hj) := by
  intro p4 hp4_0 hp4_s hp4_pos IsPS
  let four : ElemM F := 1 + 1 + 1 + 1
  let two : ElemM F := 1 + 1
  have hps_bounds : ∀ {S f : N} (hf : IsPS S f),
      (∀ k : N, (hk : k ∈ₘ omegaM N) → (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + (2 : ElemM F) / 3
        * p4 hk ≤ 2 / 3) ∧
      (∀ k : N, (hk : k ∈ₘ omegaM N) → (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) ≤ ⟨f ⬝ₘ succOrdM k,
        appM_mem hf.1 (mem_omegaM_succ hk)⟩) := by
    intro S f hf
    have htwo_eq : two = (2 : ElemM F) := by dsimp only [two]; ring
    have hstep_le : ∀ k : N, (hk : k ∈ₘ omegaM N) →
        (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) ≤
          ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ + 2 * p4 (mem_omegaM_succ hk) ∧
        (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + p4 (mem_omegaM_succ hk) ≤
          ⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ := fun k hk => by
      have hp := hp4_pos (mem_omegaM_succ hk)
      rcases hf.2.2 k hk with ⟨_, e⟩ | ⟨_, e⟩
      · have e' : (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) =
            ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ + two * p4 (mem_omegaM_succ hk) := ElemM.ext e
        have hmul_eq : two * p4 (mem_omegaM_succ hk) = 2 * p4 (mem_omegaM_succ hk) := by
          rw [htwo_eq]
        rw [e', hmul_eq]; exact ⟨le_rfl, by linarith⟩
      · have e' : (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) =
            ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ + p4 (mem_omegaM_succ hk) := ElemM.ext e
        rw [e']; exact ⟨by linarith, le_rfl⟩
    refine ⟨?_, fun k hk => ?_⟩
    swap
    · have := (hstep_le k hk).2
      have := hp4_pos (mem_omegaM_succ hk)
      linarith
    let twoThirds : ElemM F := (2 : ElemM F) / 3
    have hP : Def1 N (fun k => opairM (F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM twoThirds.val
      (pow4 ⬝ₘ k))) twoThirds.val ∈ₘ F.le) := by
      have hf1 : DefFn1 N (fun k => F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM twoThirds.val
        (pow4 ⬝ₘ k))) :=
        DefFn1.comp2 (h := fun x y => F.add ⬝ₘ opairM x y) (DefFn2.fix_left defFn2_appM f)
          (DefFn1.comp (f := fun k => pow4 ⬝ₘ k) (g := fun x => F.mul ⬝ₘ opairM twoThirds.val x)
            (DefFn2.fix_left defFn2_appM pow4) (DefFn2.fix_left (ElemM.defFn2_mulF F)
              twoThirds.val))
          (ElemM.defFn2_addF F)
      exact (Def1.of_def2_right twoThirds.val (ElemM.def2_leF F)).comp_fn hf1
    refine omegaM_ind hP ?_ (fun k hk ih => ?_)
    · change (⟨f ⬝ₘ emptyM N, appM_mem hf.1 mem_omegaM_zero⟩ : ElemM F) +
        twoThirds * p4 mem_omegaM_zero ≤ twoThirds
      have h0 : (⟨f ⬝ₘ emptyM N, appM_mem hf.1 mem_omegaM_zero⟩ : ElemM F) = 0 := ElemM.ext hf.2.1
      rw [h0, hp4_0]; linarith
    · change (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) +
        twoThirds * p4 (mem_omegaM_succ hk) ≤ twoThirds
      have ih' : (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + twoThirds * p4 hk ≤ twoThirds := ih
      have hst := (hstep_le k hk).1
      rw [hp4_s hk] at hst ⊢
      have h4i : (4 : ElemM F) * inv4 = 1 := by
        have hfour_eq : four = (4 : ElemM F) := by dsimp only [four]; ring
        rw [← hfour_eq]; exact hmul4
      have h23 : (2 + twoThirds) * inv4 = twoThirds := by
        dsimp only [twoThirds]
        have : (2 + (2 : ElemM F) / 3) = (2 / 3) * 4 := by field_simp; ring
        rw [this, mul_assoc, h4i, mul_one]
      have : 2 * (p4 hk * inv4) + twoThirds * (p4 hk * inv4) = twoThirds * p4 hk := by
        calc 2 * (p4 hk * inv4) + twoThirds * (p4 hk * inv4)
            = ((2 + twoThirds) * inv4) * p4 hk := by ring
          _ = twoThirds * p4 hk := by rw [h23]
      linarith
  have hps_tail : ∀ {S f : N} (hf : IsPS S f) {j : N} (hj : j ∈ₘ omegaM N) {k : N} (hk :
    k ∈ₘ omegaM N),
      j ⊆ₘ k →
      (⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ : ElemM F) ≤ ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ ∧
      (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + (2 : ElemM F) / 3 * p4 hk ≤
        ⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ + (2 : ElemM F) / 3 * p4 hj := by
    intro S f hf j hj
    have htwo_eq : two = (2 : ElemM F) := by dsimp only [two]; ring
    let twoThirds : ElemM F := (2 : ElemM F) / 3
    have hP : Def1 N (fun k => j ⊆ₘ k →
        opairM (f ⬝ₘ j) (f ⬝ₘ k) ∈ₘ F.le ∧
        opairM (F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM twoThirds.val (pow4 ⬝ₘ k)))
          (F.add ⬝ₘ opairM (f ⬝ₘ j) (F.mul ⬝ₘ opairM twoThirds.val (pow4 ⬝ₘ j))) ∈ₘ F.le) := by
      have h1 : Def1 N (fun k => opairM (f ⬝ₘ j) (f ⬝ₘ k) ∈ₘ F.le) :=
        (Def1.of_def2_left (f ⬝ₘ j) (ElemM.def2_leF F)).comp_fn (DefFn2.fix_left defFn2_appM f)
      have h2 : Def1 N (fun k =>
          opairM (F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM twoThirds.val (pow4 ⬝ₘ k)))
            (F.add ⬝ₘ opairM (f ⬝ₘ j) (F.mul ⬝ₘ opairM twoThirds.val (pow4 ⬝ₘ j))) ∈ₘ F.le) :=
        (Def1.of_def2_right (F.add ⬝ₘ opairM (f ⬝ₘ j) (F.mul ⬝ₘ opairM twoThirds.val (pow4 ⬝ₘ j)))
          (ElemM.def2_leF F)).comp_fn
          (DefFn1.comp2 (h := fun x y => F.add ⬝ₘ opairM x y) (DefFn2.fix_left defFn2_appM f)
            (DefFn1.comp (DefFn2.fix_left defFn2_appM pow4) (DefFn2.fix_left (ElemM.defFn2_mulF F)
              twoThirds.val))
            (ElemM.defFn2_addF F))
      exact (Def1.of_def2_left j def2_subM).imp (h1.and h2)
    refine omegaM_ind hP ?_ (fun k hk ih hjk => ?_)
    · intro hj0
      have hEq : j = emptyM N := extM fun z => ⟨fun hz => hj0 z hz, fun hz => (notMem_emptyM z
        hz).elim⟩
      subst hEq
      exact ⟨F.le_refl _ (appM_mem hf.1 mem_omegaM_zero),
        F.le_refl _ (appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem hf.1 mem_omegaM_zero,
          appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨twoThirds.mem, hpow4_R _ mem_omegaM_zero⟩)⟩))⟩
    · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hj) (isOrdinalM_mem omegaM_isOrdinal
      (mem_omegaM_succ hk))).mp hjk with hlt | hEq
      · have hj_le_k : j ⊆ₘ k := by
          rcases mem_succOrdM.mp hlt with hjk1 | hjk'
          · rw [hjk1]; exact subM_refl k
          · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 j hjk'
        obtain ⟨ih1, ih2⟩ := ih hj_le_k
        have ih1' : (⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ : ElemM F) ≤ ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ := ih1
        have hstep_le : (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) ≤ ⟨f ⬝ₘ succOrdM k, appM_mem hf.1
          (mem_omegaM_succ hk)⟩ :=
          (hps_bounds hf).2 k hk
        have hstep_hi : (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) ≤
            ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ + 2 * p4 (mem_omegaM_succ hk) := by
          have hp := hp4_pos (mem_omegaM_succ hk)
          rcases hf.2.2 k hk with ⟨_, e⟩ | ⟨_, e⟩
          · have e' : (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) =
                ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ + two * p4 (mem_omegaM_succ hk) := ElemM.ext e
            have hmul_eq : two * p4 (mem_omegaM_succ hk) = 2 * p4 (mem_omegaM_succ hk) :=
              by rw [htwo_eq]
            rw [e', hmul_eq]
          · have e' : (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) =
                ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ + p4 (mem_omegaM_succ hk) := ElemM.ext e
            rw [e']; linarith
        refine ⟨le_trans ih1' hstep_le, ?_⟩
        change (⟨f ⬝ₘ succOrdM k, appM_mem hf.1 (mem_omegaM_succ hk)⟩ : ElemM F) + twoThirds * p4
          (mem_omegaM_succ hk) ≤
          ⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ + twoThirds * p4 hj
        have h4i : (4 : ElemM F) * inv4 = 1 := by
          have hfour_eq : four = (4 : ElemM F) := by dsimp only [four]; ring
          rw [← hfour_eq]; exact hmul4
        have h23 : (2 + twoThirds) * inv4 = twoThirds := by
          dsimp only [twoThirds]
          have : (2 + (2 : ElemM F) / 3) = (2 / 3) * 4 := by field_simp; ring
          rw [this, mul_assoc, h4i, mul_one]
        rw [hp4_s hk] at hstep_hi ⊢
        have : 2 * (p4 hk * inv4) + twoThirds * (p4 hk * inv4) = twoThirds * p4 hk := by
          calc 2 * (p4 hk * inv4) + twoThirds * (p4 hk * inv4)
              = ((2 + twoThirds) * inv4) * p4 hk := by ring
            _ = twoThirds * p4 hk := by rw [h23]
        have ih2' : (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + twoThirds * p4 hk ≤
            ⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ + twoThirds * p4 hj := ih2
        linarith
      · rw [hEq]
        exact ⟨F.le_refl _ (appM_mem hf.1 (mem_omegaM_succ hk)),
          F.le_refl _ (appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem hf.1 (mem_omegaM_succ hk),
            appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨twoThirds.mem, hpow4_R _ (mem_omegaM_succ
              hk)⟩)⟩))⟩
  exact ⟨hps_bounds, hps_tail⟩

private lemma def2_isDigitPartialSum (F : CompleteOrderedFieldM N) (pow4 : N) (two : ElemM F) :
    Def2 N (IsDigitPartialSum F pow4 two) := by
  have hfn : Def2 N (fun _ f => IsFuncM f (omegaM N) F.R) := by
    have h3 : Def3 N (fun f B A => IsFuncM f A B) :=
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) (def3_isFuncM (M :=
        N))).iff_of_equiv fun xs => Iff.rfl
    exact Def2.of_def1_right (Def1.of_def2_right F.R (Def2.of_def3_third (omegaM N) h3))
  have h0 : Def2 N (fun _ f => (f ⬝ₘ emptyM N) = F.zero) :=
    Def2.of_def1_right ((Def1.eq_const F.zero).comp_fn (DefFn2.fix_right defFn2_appM (emptyM N)))
  have happ_succ : Def3 N (fun f k y => (f ⬝ₘ succOrdM k) = y) :=
    (Definable.ex ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_succOrdM).and
      (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_appM))).iff_of_equiv
      fun xs => by
        constructor
        · rintro ⟨s, hs, h⟩
          change succOrdM (xs 1) = s at hs
          change (xs 0 ⬝ₘ s) = xs 2 at h
          rw [← hs] at h; exact h
        · intro h; exact ⟨succOrdM (xs 1), rfl, h⟩
  have hstep1 : Def3 N (fun _ f k =>
      (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM
        k)))) := by
    have ha : Definable N (k := 6) (fun zs => (zs 1 ⬝ₘ succOrdM (zs 2)) = zs 3) :=
      Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 6)) happ_succ
    have hb : Definable N (k := 6) (fun zs => (zs 1 ⬝ₘ zs 2) = zs 4) :=
      Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 6)) defFn2_appM
    have hc : Definable N (k := 6) (fun zs => (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM
      (zs 2))) = zs 5) :=
      Definable.reindex (g := (![2, 5] : Fin 2 → Fin 6))
        (DefFn1.comp (DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_appM pow4))
          (DefFn2.fix_left (ElemM.defFn2_mulF F) two.val))
    have hd : Definable N (k := 6) (fun zs => (F.add ⬝ₘ opairM (zs 4) (zs 5)) = zs 3) :=
      Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 6)) (ElemM.defFn2_addF F)
    exact (Definable.ex (Definable.ex (Definable.ex (ha.and (hb.and
      (hc.and hd)))))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, c, e1, e2, e3, e4⟩
        change (xs 1 ⬝ₘ succOrdM (xs 2)) = a at e1
        change (xs 1 ⬝ₘ xs 2) = b at e2
        change (F.mul ⬝ₘ opairM two.val (pow4 ⬝ₘ succOrdM (xs 2))) = c at e3
        change (F.add ⬝ₘ opairM b c) = a at e4
        rw [e1, ← e4, e2, e3]
      · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩
  have hstep2 : Def3 N (fun _ f k =>
      (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (pow4 ⬝ₘ succOrdM k))) := by
    have ha : Definable N (k := 6) (fun zs => (zs 1 ⬝ₘ succOrdM (zs 2)) = zs 3) :=
      Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 6)) happ_succ
    have hb : Definable N (k := 6) (fun zs => (zs 1 ⬝ₘ zs 2) = zs 4) :=
      Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 6)) defFn2_appM
    have hc : Definable N (k := 6) (fun zs => (pow4 ⬝ₘ succOrdM (zs 2)) = zs 5) :=
      Definable.reindex (g := (![2, 5] : Fin 2 → Fin 6))
        (DefFn1.comp defFn1_succOrdM (DefFn2.fix_left defFn2_appM pow4))
    have hd : Definable N (k := 6) (fun zs => (F.add ⬝ₘ opairM (zs 4) (zs 5)) = zs 3) :=
      Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 6)) (ElemM.defFn2_addF F)
    exact (Definable.ex (Definable.ex (Definable.ex (ha.and (hb.and
      (hc.and hd)))))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, c, e1, e2, e3, e4⟩
        change (xs 1 ⬝ₘ succOrdM (xs 2)) = a at e1
        change (xs 1 ⬝ₘ xs 2) = b at e2
        change (pow4 ⬝ₘ succOrdM (xs 2)) = c at e3
        change (F.add ⬝ₘ opairM b c) = a at e4
        rw [e1, ← e4, e2, e3]
      · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩
  have hbody : Def3 N (fun S f k => k ∈ₘ omegaM N →
      ((k ∈ₘ S ∧ (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (F.mul ⬝ₘ opairM two.val
        (pow4 ⬝ₘ succOrdM k)))) ∨
       (¬ (k ∈ₘ S) ∧ (f ⬝ₘ succOrdM k) = (F.add ⬝ₘ opairM (f ⬝ₘ k) (pow4 ⬝ₘ succOrdM k))))) :=
    (Def3.of_def1_2 (Def1.mem_const (omegaM N))).imp
      (((Def3.of_def2_02 Def2.mem.swap).and hstep1).or
       ((Def3.of_def2_02 Def2.mem.swap.not).and hstep2))
  exact hfn.and (h0.and (Def2.all_of_def3 hbody))

private lemma digitPartialSum_sup_injective (F : CompleteOrderedFieldM N) (pow4 : N)
    (hpow4_R : ∀ k : N, k ∈ₘ omegaM N → (pow4 ⬝ₘ k) ∈ₘ F.R) :
    let p4 := @digitPower N _ _ F pow4 hpow4_R
    (∀ {k : N} (hk : k ∈ₘ omegaM N), (0 : ElemM F) < p4 hk) →
    let IsPS := IsDigitPartialSum F pow4 (1 + 1)
    (∀ {S f : N} (hf : IsPS S f) {j : N} (hj : j ∈ₘ omegaM N)
      {k : N} (hk : k ∈ₘ omegaM N), j ⊆ₘ k →
      (⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ : ElemM F) ≤ ⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ ∧
      (⟨f ⬝ₘ k, appM_mem hf.1 hk⟩ : ElemM F) + (2 : ElemM F) / 3 * p4 hk ≤
        ⟨f ⬝ₘ j, appM_mem hf.1 hj⟩ + (2 : ElemM F) / 3 * p4 hj) →
    ∀ {S₁ S₂ f₁ f₂ : N} {s₁ s₂ : ElemM F},
      S₁ ∈ₘ powersetM (omegaM N) → S₂ ∈ₘ powersetM (omegaM N) →
      IsPS S₁ f₁ → IsPS S₂ f₂ →
      (∀ x, x ∈ₘ ranM f₁ → opairM x s₁.val ∈ₘ F.le) →
      (∀ x, x ∈ₘ ranM f₂ → opairM x s₂.val ∈ₘ F.le) →
      (∀ u, u ∈ₘ F.R → (∀ x, x ∈ₘ ranM f₁ → opairM x u ∈ₘ F.le) → opairM s₁.val u ∈ₘ F.le) →
      (∀ u, u ∈ₘ F.R → (∀ x, x ∈ₘ ranM f₂ → opairM x u ∈ₘ F.le) → opairM s₂.val u ∈ₘ F.le) →
      s₁ = s₂ → S₁ = S₂ := by
  intro p4 hp4_pos IsPS hps_tail S₁ S₂ f₁ f₂ s₁ s₂ hS₁ hS₂ hf₁ hf₂ hsub₁ hsub₂ hlub₁ hlub₂ hs_eq
  let two : ElemM F := 1 + 1
  by_contra hSne
  have hdiff_ex : ∃ m : N, IsOrdinalM m ∧ m ∈ₘ omegaM N ∧ ¬ (m ∈ₘ S₁ ↔ m ∈ₘ S₂) := by
    by_contra hall
    push Not at hall
    apply hSne
    apply extM; intro z
    constructor
    · intro hz1
      have hzω := mem_powersetM.mp hS₁ z hz1
      exact (hall z (isOrdinalM_mem omegaM_isOrdinal hzω) hzω).mp hz1
    · intro hz2
      have hzω := mem_powersetM.mp hS₂ z hz2
      exact (hall z (isOrdinalM_mem omegaM_isOrdinal hzω) hzω).mpr hz2
  have hPdiff : Def1 N (fun m => m ∈ₘ omegaM N ∧ ¬ (m ∈ₘ S₁ ↔ m ∈ₘ S₂)) :=
    (Def1.mem_const (omegaM N)).and ((Def1.mem_const S₁).iff (Def1.mem_const S₂)).not
  obtain ⟨m, hm_ord, ⟨hmω, hm_diff⟩, hm_min⟩ := ord_least hPdiff hdiff_ex
  have hagree : (f₁ ⬝ₘ m) = (f₂ ⬝ₘ m) := by
    have hQ : Def1 N (fun k => k ⊆ₘ m → (f₁ ⬝ₘ k) = (f₂ ⬝ₘ k)) :=
      (Def1.of_def2_right m def2_subM).imp
        (DefFn1.eq_fn (DefFn2.fix_left defFn2_appM f₁) (DefFn2.fix_left defFn2_appM f₂))
    refine omegaM_ind hQ (fun _ => hf₁.2.1.trans hf₂.2.1.symm) (fun k hk ih hksm => ?_) m hmω
      (subM_refl m)
    have hkm : k ∈ₘ m := hksm k (mem_succOrdM.mpr (Or.inl rfl))
    have hks : k ⊆ₘ m := hm_ord.1 k hkm
    have hiff : k ∈ₘ S₁ ↔ k ∈ₘ S₂ := by
      by_contra hnd; exact hm_min k hkm ⟨hk, hnd⟩
    rcases hf₁.2.2 k hk with ⟨hs1, e1⟩ | ⟨hns1, e1⟩ <;> rcases hf₂.2.2 k hk with ⟨hs2,
      e2⟩ | ⟨hns2, e2⟩
    · rw [e1, e2, ih hks]
    · exact (hns2 (hiff.mp hs1)).elim
    · exact (hns1 (hiff.mpr hs2)).elim
    · rw [e1, e2, ih hks]
  have hsep : ∀ {A B fA fB : N} {sA sB : ElemM F},
      IsPS A fA → IsPS B fB →
      (∀ x, x ∈ₘ ranM fA → opairM x sA.val ∈ₘ F.le) →
      (∀ u, u ∈ₘ F.R → (∀ x, x ∈ₘ ranM fB → opairM x u ∈ₘ F.le) → opairM sB.val u ∈ₘ F.le) →
      (fA ⬝ₘ m) = (fB ⬝ₘ m) → m ∈ₘ A → ¬ (m ∈ₘ B) → sB < sA := by
    intro A B fA fB sA sB hfA hfB hsubA hlubB hag hmA hmB
    have hsmω : succOrdM m ∈ₘ omegaM N := mem_omegaM_succ hmω
    have htwo_eq : two = (2 : ElemM F) := by dsimp only [two]; ring
    have heA : (⟨fA ⬝ₘ succOrdM m, appM_mem hfA.1 hsmω⟩ : ElemM F) =
        ⟨fA ⬝ₘ m, appM_mem hfA.1 hmω⟩ + 2 * p4 hsmω := by
      rcases hfA.2.2 m hmω with ⟨_, e⟩ | ⟨hno, _⟩
      · rw [← htwo_eq]; exact ElemM.ext e
      · exact (hno hmA).elim
    have heB : (⟨fB ⬝ₘ succOrdM m, appM_mem hfB.1 hsmω⟩ : ElemM F) =
        ⟨fB ⬝ₘ m, appM_mem hfB.1 hmω⟩ + p4 hsmω := by
      rcases hfB.2.2 m hmω with ⟨hno, _⟩ | ⟨_, e⟩
      · exact (hmB hno).elim
      · exact ElemM.ext e
    let hi : ElemM F := ⟨fB ⬝ₘ succOrdM m, appM_mem hfB.1 hsmω⟩ + (2 : ElemM F) / 3 * p4 hsmω
    have hB_ub : ∀ x : N, x ∈ₘ ranM fB → opairM x hi.val ∈ₘ F.le := fun x hx => by
      rcases mem_ranM.mp hx with ⟨k, hkf⟩
      have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp (hfB.1.1 _ hkf)).1
      have hEq : x = (fB ⬝ₘ k) := (appM_eq_of_mem hfB.1 hkf).symm
      change (⟨x, (opairM_mem_prodM.mp (hfB.1.1 _ hkf)).2⟩ : ElemM F) ≤ hi
      have hx_eq : (⟨x, (opairM_mem_prodM.mp (hfB.1.1 _ hkf)).2⟩ : ElemM F) = ⟨fB ⬝ₘ k,
        appM_mem hfB.1 hkω⟩ :=
        ElemM.ext hEq
      rw [hx_eq]
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hkω) (isOrdinalM_mem omegaM_isOrdinal
        hsmω) with hlt | hEq' | hgt
      · have hle := (hps_tail hfB hkω hsmω ((isOrdinalM_mem omegaM_isOrdinal hsmω).1 k hlt)).1
        have hp := hp4_pos hsmω
        dsimp only [hi]; linarith
      · subst hEq'; have hp := hp4_pos hsmω; dsimp only [hi]; linarith
      · have htail := (hps_tail hfB hsmω hkω ((isOrdinalM_mem omegaM_isOrdinal hkω).1 _ hgt)).2
        have hp := hp4_pos hkω
        dsimp only [hi]; linarith
    have hsB_le : sB ≤ hi := hlubB hi.val hi.mem hB_ub
    have hsA_ge : (⟨fA ⬝ₘ succOrdM m, appM_mem hfA.1 hsmω⟩ : ElemM F) ≤ sA :=
      hsubA _ (mem_ranM.mpr ⟨succOrdM m, opairM_appM_mem hfA.1 hsmω⟩)
    have hfm_eq : (⟨fA ⬝ₘ m, appM_mem hfA.1 hmω⟩ : ElemM F) = ⟨fB ⬝ₘ m, appM_mem hfB.1 hmω⟩ :=
      ElemM.ext hag
    have hp := hp4_pos hsmω
    dsimp only [hi] at hsB_le
    rw [heB] at hsB_le
    rw [heA, hfm_eq] at hsA_ge
    linarith
  by_cases hm1 : m ∈ₘ S₁
  · have hm2 : ¬ (m ∈ₘ S₂) := fun h => hm_diff ⟨fun _ => h, fun _ => hm1⟩
    exact ne_of_gt (hsep hf₁ hf₂ hsub₁ hlub₂ hagree hm1 hm2) hs_eq
  · have hm2 : m ∈ₘ S₂ := by
      by_contra h2; exact hm_diff ⟨fun h => (hm1 h).elim, fun h => (h2 h).elim⟩
    exact ne_of_lt (hsep hf₂ hf₁ hsub₂ hlub₁ hagree.symm hm2 hm1) hs_eq

/-- Base-4 digit injection: `powersetM (omegaM N)` injects into ANY nonempty open interval `(a, b)`
of ANY Dedekind-complete ordered field `F` in `N ⊨ ZFC`. -/
theorem cardLeM_powerset_openIntervalM (F : CompleteOrderedFieldM N) {a b : ElemM F} (hab : a < b) :
    CardLeM (powersetM (omegaM N)) (openIntervalM F a b) := by
  let four : ElemM F := 1 + 1 + 1 + 1
  have hfour_pos : (0 : ElemM F) < four := by dsimp only [four]; linarith
  let inv4 : ElemM F := four⁻¹
  have hinv4_pos : (0 : ElemM F) < inv4 := inv_pos.mpr hfour_pos
  have hmul4 : four * inv4 = 1 := mul_inv_cancel₀ (ne_of_gt hfour_pos)
  obtain ⟨pow4, _, hpow4_0, hpow4_s⟩ :=
    omega_rec F.one (DefFn2.fix_right (ElemM.defFn2_mulF F) inv4.val)
  have hpow4_R : ∀ k : N, k ∈ₘ omegaM N → (pow4 ⬝ₘ k) ∈ₘ F.R := by
    have hP : Def1 N (fun k => (pow4 ⬝ₘ k) ∈ₘ F.R) :=
      (Def1.mem_const F.R).comp_fn (DefFn2.fix_left defFn2_appM pow4)
    refine omegaM_ind hP (by rw [hpow4_0]; exact F.one_mem) fun m hm ih => ?_
    rw [hpow4_s m hm]; exact appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨ih, inv4.mem⟩)
  let p4 := @digitPower N _ _ F pow4 hpow4_R
  have hp4_0 : p4 (mem_omegaM_zero (M := N)) = 1 := ElemM.ext hpow4_0
  have hp4_s : ∀ {k : N} (hk : k ∈ₘ omegaM N), p4 (mem_omegaM_succ hk) = p4 hk * inv4 := fun hk =>
    ElemM.ext (hpow4_s _ hk)
  have hp4_pos : ∀ {k : N} (hk : k ∈ₘ omegaM N), (0 : ElemM F) < p4 hk := by
    have hP : Def1 N (fun k => opairM F.zero (pow4 ⬝ₘ k) ∈ₘ F.le ∧ (pow4 ⬝ₘ k) ≠ F.zero) :=
      ((Def1.of_def2_left F.zero (ElemM.def2_leF F)).comp_fn (DefFn2.fix_left defFn2_appM pow4)).and
        (((Def1.eq_const F.zero).not).comp_fn (DefFn2.fix_left defFn2_appM pow4))
    intro k hk
    have hres := omegaM_ind hP
      ⟨by change (0 : ElemM F) ≤ p4 mem_omegaM_zero; rw [hp4_0]; exact zero_le_one,
       by rw [hpow4_0]; exact F.zero_ne_one.symm⟩
      (fun m hm ⟨hle, hne⟩ => by
        have hpos : (0 : ElemM F) < p4 hm := lt_of_le_of_ne hle (fun h => hne (congrArg ElemM.val
          h).symm)
        have hpos' : (0 : ElemM F) < p4 (mem_omegaM_succ hm) := by
          rw [hp4_s hm]
          exact mul_pos hpos hinv4_pos
        exact ⟨hpos'.1, fun h => ne_of_gt hpos' (ElemM.ext h)⟩)
      k hk
    exact lt_of_le_of_ne hres.1 (fun h => hres.2 (congrArg ElemM.val h).symm)
  let two : ElemM F := 1 + 1
  let IsPS := IsDigitPartialSum F pow4 two
  have hps_ex := exists_digitPartialSum F pow4 two hpow4_R
  have hps_uniq : ∀ S f₁ f₂ : N, IsPS S f₁ → IsPS S f₂ → f₁ = f₂ := fun S f₁ f₂ h1 h2 => by
    refine func_extM h1.1 h2.1 ?_
    have hP : Def1 N (fun k => (f₁ ⬝ₘ k) = (f₂ ⬝ₘ k)) :=
      DefFn1.eq_fn (DefFn2.fix_left defFn2_appM f₁) (DefFn2.fix_left defFn2_appM f₂)
    refine omegaM_ind hP (h1.2.1.trans h2.2.1.symm) fun k hk ih => ?_
    rcases h1.2.2 k hk with ⟨hs, e1⟩ | ⟨hns, e1⟩ <;> rcases h2.2.2 k hk with ⟨hs2, e2⟩ | ⟨hns2, e2⟩
    · rw [e1, e2, ih]
    · exact (hns2 hs).elim
    · exact (hns hs2).elim
    · rw [e1, e2, ih]
  obtain ⟨hps_bounds, hps_tail⟩ :=
    digitPartialSum_estimates F pow4 hpow4_R inv4 hmul4 hp4_0 hp4_s hp4_pos
  have hdef_IsPS := def2_isDigitPartialSum F pow4 two
  have hdef_IsLUB : Def2 N (fun f s =>
      s ∈ₘ F.R ∧ (∀ x : N, x ∈ₘ ranM f → opairM x s ∈ₘ F.le) ∧
      (∀ u : N, u ∈ₘ F.R → (∀ x : N, x ∈ₘ ranM f → opairM x u ∈ₘ F.le) → opairM s u ∈ₘ F.le)) := by
    have hmem_ran : Def2 N (fun f x => x ∈ₘ ranM f) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_ranM).and (Def3.of_def2_12 Def2.mem))).iff_of_equiv
        fun f x => ⟨fun ⟨r, hr, hm⟩ => hr ▸ hm, fun hm => ⟨ranM f, rfl, hm⟩⟩
    have hub : Def2 N (fun f s => ∀ x : N, x ∈ₘ ranM f → opairM x s ∈ₘ F.le) :=
      Def2.all_of_def3 ((Def3.of_def2_02 hmem_ran).imp (Def3.of_def2_12 (ElemM.def2_leF F).swap))
    have hlub : Def2 N (fun f s => ∀ u : N, u ∈ₘ F.R → (∀ x : N, x ∈ₘ ranM f → opairM x u ∈ₘ F.le)
      → opairM s u ∈ₘ F.le) :=
      Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const F.R)).imp
        ((Def3.of_def2_02 hub).imp (Def3.of_def2_12 (ElemM.def2_leF F))))
    exact (Def2.of_def1_right (Def1.mem_const F.R)).and (hub.and hlub)
  have hsup_ex : ∀ S : N, ∃ s : ElemM F, ∃ f : N, IsPS S f ∧
      (∀ x : N, x ∈ₘ ranM f → opairM x s.val ∈ₘ F.le) ∧
      (∀ u : N, u ∈ₘ F.R → (∀ x : N, x ∈ₘ ranM f → opairM x u ∈ₘ F.le) → opairM s.val u ∈ₘ F.le)
        := fun S => by
    obtain ⟨f, hf⟩ := hps_ex S
    have hran_sub : ranM f ⊆ₘ F.R := fun x hx => by
      rcases mem_ranM.mp hx with ⟨k, hkf⟩
      exact (opairM_mem_prodM.mp (hf.1.1 _ hkf)).2
    have hne : ∃ x : N, x ∈ₘ ranM f :=
      ⟨f ⬝ₘ emptyM N, mem_ranM.mpr ⟨emptyM N, opairM_appM_mem hf.1 mem_omegaM_zero⟩⟩
    have hbdd : ∃ u : ElemM F, ∀ x : N, (hx : x ∈ₘ ranM f) → (⟨x, hran_sub x hx⟩ : ElemM F) ≤ u :=
      by
      refine ⟨(2 : ElemM F) / 3, fun x hx => ?_⟩
      rcases mem_ranM.mp hx with ⟨k, hkf⟩
      have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp (hf.1.1 _ hkf)).1
      have hEq : x = (f ⬝ₘ k) := (appM_eq_of_mem hf.1 hkf).symm
      have hbd := (hps_bounds hf).1 k hkω
      have hp := hp4_pos hkω
      have hx_eq : (⟨x, hran_sub x hx⟩ : ElemM F) = ⟨f ⬝ₘ k, appM_mem hf.1 hkω⟩ := ElemM.ext hEq
      rw [hx_eq]; linarith
    obtain ⟨s, hsub, hlub⟩ := ElemM.exists_lubM hran_sub hne hbdd
    exact ⟨s, f, hf, fun x hx => hsub x hx, fun u hu hbu => hlub ⟨u, hu⟩ fun x hx => hbu x hx⟩
  let supOf : N → N := fun S => (Classical.choose (hsup_ex S)).val
  have hsupOf_spec := fun S => Classical.choose_spec (hsup_ex S)
  have hsupOf_def : DefFn1 N supOf := by
    have h2 : Def2 N (fun S s => ∃ f : N, IsPS S f ∧
        s ∈ₘ F.R ∧ (∀ x : N, x ∈ₘ ranM f → opairM x s ∈ₘ F.le) ∧
        (∀ u : N, u ∈ₘ F.R → (∀ x : N, x ∈ₘ ranM f → opairM x u ∈ₘ F.le) → opairM s u ∈ₘ F.le)) :=
      Def2.ex_of_def3 ((Def3.of_def2_02 hdef_IsPS).and (Def3.of_def2_12 hdef_IsLUB.swap))
    refine h2.iff_of_equiv fun S s => ?_
    constructor
    · rintro ⟨f, hf, hsR, hsub, hlub⟩
      obtain ⟨f₀, hf₀, hsub₀, hlub₀⟩ := hsupOf_spec S
      have hff : f = f₀ := hps_uniq S f f₀ hf hf₀
      subst hff
      exact F.le_antisymm _ (Classical.choose (hsup_ex S)).mem s hsR
        (hlub₀ s hsR hsub) (hlub _ (Classical.choose (hsup_ex S)).mem hsub₀)
    · rintro rfl
      obtain ⟨f₀, hf₀, hsub₀, hlub₀⟩ := hsupOf_spec S
      exact ⟨f₀, hf₀, (Classical.choose (hsup_ex S)).mem, hsub₀, hlub₀⟩
  let enc : N → N := fun S => F.add ⬝ₘ opairM a.val (F.mul ⬝ₘ opairM (b - a).val (supOf S))
  have henc_def : DefFn1 N enc :=
    DefFn1.comp (f := fun S => F.mul ⬝ₘ opairM (b - a).val (supOf S))
      (DefFn1.comp (f := supOf) hsupOf_def (DefFn2.fix_left (ElemM.defFn2_mulF F) (b - a).val))
      (DefFn2.fix_left (ElemM.defFn2_addF F) a.val)
  have henc_maps : ∀ S : N, S ∈ₘ powersetM (omegaM N) → enc S ∈ₘ openIntervalM F a b :=
    fun S _ => by
    have htwo_eq : two = (2 : ElemM F) := by dsimp only [two]; ring
    set s := Classical.choose (hsup_ex S)
    obtain ⟨f, hf, hsub, hlub⟩ := hsupOf_spec S
    have h1ω : succOrdM (emptyM N) ∈ₘ omegaM N := mem_omegaM_succ mem_omegaM_zero
    have hf1_in : (f ⬝ₘ succOrdM (emptyM N)) ∈ₘ ranM f :=
      mem_ranM.mpr ⟨succOrdM (emptyM N), opairM_appM_mem hf.1 h1ω⟩
    have hf1_pos : (0 : ElemM F) < ⟨f ⬝ₘ succOrdM (emptyM N), appM_mem hf.1 h1ω⟩ := by
      have hp := hp4_pos h1ω
      rcases hf.2.2 (emptyM N) mem_omegaM_zero with ⟨_, e⟩ | ⟨_, e⟩
      · have e' : (⟨f ⬝ₘ succOrdM (emptyM N), appM_mem hf.1 h1ω⟩ : ElemM F) =
            ⟨f ⬝ₘ emptyM N, appM_mem hf.1 mem_omegaM_zero⟩ + two * p4 h1ω := ElemM.ext e
        have h0 : (⟨f ⬝ₘ emptyM N, appM_mem hf.1 mem_omegaM_zero⟩ : ElemM F) = 0 := ElemM.ext hf.2.1
        rw [e', h0, htwo_eq]; linarith
      · have e' : (⟨f ⬝ₘ succOrdM (emptyM N), appM_mem hf.1 h1ω⟩ : ElemM F) =
            ⟨f ⬝ₘ emptyM N, appM_mem hf.1 mem_omegaM_zero⟩ + p4 h1ω := ElemM.ext e
        have h0 : (⟨f ⬝ₘ emptyM N, appM_mem hf.1 mem_omegaM_zero⟩ : ElemM F) = 0 := ElemM.ext hf.2.1
        rw [e', h0]; linarith
    have hs_pos : 0 < s := lt_of_lt_of_le hf1_pos (hsub _ hf1_in)
    have hs_lt1 : s < 1 := by
      have h23_ub : ∀ x : N, x ∈ₘ ranM f → opairM x ((2 : ElemM F) / 3).val ∈ₘ F.le :=
        fun x hx => by
        rcases mem_ranM.mp hx with ⟨k, hkf⟩
        have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp (hf.1.1 _ hkf)).1
        have hEq : x = (f ⬝ₘ k) := (appM_eq_of_mem hf.1 hkf).symm
        have hbd := (hps_bounds hf).1 k hkω
        have hp := hp4_pos hkω
        change (⟨x, (opairM_mem_prodM.mp (hf.1.1 _ hkf)).2⟩ : ElemM F) ≤ (2 : ElemM F) / 3
        have hx_eq : (⟨x, (opairM_mem_prodM.mp (hf.1.1 _ hkf)).2⟩ : ElemM F) = ⟨f ⬝ₘ k,
          appM_mem hf.1 hkω⟩ :=
          ElemM.ext hEq
        rw [hx_eq]; linarith
      have hs_le : s ≤ (2 : ElemM F) / 3 := hlub ((2 : ElemM F) / 3).val ((2 : ElemM F) / 3).mem
        h23_ub
      linarith
    refine mem_openIntervalM.mpr ⟨(a + (b - a) * s).mem, ?_, ?_⟩
    · change a < a + (b - a) * s; nlinarith
    · change a + (b - a) * s < b; nlinarith
  let Φ := mkFuncM (powersetM (omegaM N)) henc_def
  refine ⟨Φ, isFuncM_mkFuncM henc_def henc_maps, fun S₁ hS₁ S₂ hS₂ hEq => ?_⟩
  rw [appM_mkFuncM henc_def henc_maps hS₁, appM_mkFuncM henc_def henc_maps hS₂] at hEq
  set s₁ := Classical.choose (hsup_ex S₁)
  set s₂ := Classical.choose (hsup_ex S₂)
  have hs_eq : s₁ = s₂ := by
    have h1 : a + (b - a) * s₁ = a + (b - a) * s₂ := ElemM.ext hEq
    have h2 : (b - a) * s₁ = (b - a) * s₂ := add_left_cancel h1
    exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hab)) h2
  obtain ⟨f₁, hf₁, hsub₁, hlub₁⟩ := hsupOf_spec S₁
  obtain ⟨f₂, hf₂, hsub₂, hlub₂⟩ := hsupOf_spec S₂
  exact digitPartialSum_sup_injective F pow4 hpow4_R hp4_pos hps_tail
    hS₁ hS₂ hf₁ hf₂ hsub₁ hsub₂ hlub₁ hlub₂ hs_eq

/-- Every Dedekind-complete ordered field `F` in `N ⊨ ZFC` satisfies `CardEqM F.R (powersetM
  (omegaM N))`. -/
theorem cardEqM_R_powerset_omega (F : CompleteOrderedFieldM N) :
    CardEqM F.R (powersetM (omegaM N)) :=
  cardLeM_antisymm (cardLeM_R_powerset_omega F)
    (cardLeM_trans (cardLeM_powerset_openIntervalM F (a := 0) (b := 1) zero_lt_one)
      (cardLeM_of_subM fun _ hx => (mem_openIntervalM.mp hx).1))

/-- Every open interval `(a, b)` (`a < b`) in `F` is uncountable: no countable subset `C ⊆ₘ F.R`
  covers `(a, b)`. -/
theorem exists_mem_openIntervalM_not_mem (F : CompleteOrderedFieldM N) {a b : ElemM F} (hab : a < b)
    {C : N} (hC_cnt : CardLeM C (omegaM N)) :
    ∃ x : ElemM F, a < x ∧ x < b ∧ ¬ (x.val ∈ₘ C) := by
  by_contra hall
  push Not at hall
  have hsub : openIntervalM F a b ⊆ₘ C := fun x hx => by
    rcases mem_openIntervalM.mp hx with ⟨hxR, ha, hb⟩
    exact hall ⟨x, hxR⟩ ha hb
  have hP_le : CardLeM (powersetM (omegaM N)) (omegaM N) :=
    cardLeM_trans (cardLeM_powerset_openIntervalM F hab) (cardLeM_trans (cardLeM_of_subM hsub)
      hC_cnt)
  have hlt := cantor_cardLtM (omegaM N)
  exact not_cardLeM_of_ord_lt (cardM_isCardinal (powersetM (omegaM N))) (cardM_lt_iff.mpr hlt)
    (cardLeM_trans (cardLeM_of_cardEqM (cardM_cardEq _))
      (cardLeM_trans hP_le (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))))

end InternalRationalsAndCard

/-! ### 4. Exact Realization of `isSqDistSeqF`, `sqDistEqF`, `E1127DimF`, and `erdos1127Sentence` -/

section SqDistRealize

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Internal squared Euclidean distance sequence `s : (dim + 1) → F.R` for `x, y : dim → F.R`. -/
def IsSqDistSeqM (F : CompleteOrderedFieldM N) (dim x y s : N) : Prop :=
  IsFuncM s (succOrdM dim) F.R ∧
  (s ⬝ₘ emptyM N) = F.zero ∧
  ∀ i : N, i ∈ₘ dim →
    ∃ d : N, d ∈ₘ F.R ∧
      (F.add ⬝ₘ opairM (y ⬝ₘ i) d) = (x ⬝ₘ i) ∧
      (s ⬝ₘ succOrdM i) = (F.add ⬝ₘ opairM (s ⬝ₘ i) (F.mul ⬝ₘ opairM d d))

/-- Internal squared distance equality matching `sqDistEqF`. -/
def SqDistEqM (F : CompleteOrderedFieldM N) (dim x y u v : N) : Prop :=
  ∃ s₁ s₂ r : N, r ∈ₘ F.R ∧
    IsSqDistSeqM F dim x y s₁ ∧ IsSqDistSeqM F dim u v s₂ ∧
    (s₁ ⬝ₘ dim) = r ∧ (s₂ ⬝ₘ dim) = r

/-- Internal Erdős #1127 property for `(F, dim)`. -/
def E1127DimM (F : CompleteOrderedFieldM N) (dim : N) : Prop :=
  ∃ c : N, IsFuncM c (funsM dim F.R) (omegaM N) ∧
    ∀ x, x ∈ₘ funsM dim F.R → ∀ y, y ∈ₘ funsM dim F.R →
    ∀ u, u ∈ₘ funsM dim F.R → ∀ v, v ∈ₘ funsM dim F.R →
      (c ⬝ₘ x) = (c ⬝ₘ y) → (c ⬝ₘ x) = (c ⬝ₘ u) → (c ⬝ₘ x) = (c ⬝ₘ v) →
      x ≠ y → u ≠ v → SqDistEqM F dim x y u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)

lemma realize_isSqDistSeqF_M {m : ℕ} (s dim R add mul zero x y : Fin m)
    (v : Empty → N) (xs : Fin m → N) (F : CompleteOrderedFieldM N)
    (hdim : xs dim ∈ₘ omegaM N)
    (hR : xs R = F.R) (hadd : xs add = F.add) (hmul : xs mul = F.mul) (h0 : xs zero = F.zero)
    (hx : IsFuncM (xs x) (xs dim) F.R) (hy : IsFuncM (xs y) (xs dim) F.R) :
    (isSqDistSeqF s dim R add mul zero x y).Realize v xs ↔
      IsSqDistSeqM F (xs dim) (xs x) (xs y) (xs s) := by
  simp only [isSqDistSeqF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ballF, realize_bexF,
    realize_isSuccOrdF, realize_isFuncF_iff, realize_emptyF, realize_memOpairF_iff,
    realize_binOpAppF_M, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  rw [hR, hadd, hmul, h0]
  have hsnoc8 : ∀ (i j xi yi d d2 si sj : N),
      let env : Fin (m + 8) → N :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs i) j)
          xi) yi) d) d2) si) sj
      env ⟨m, by omega⟩ = i ∧ env ⟨m + 1, by omega⟩ = j ∧ env ⟨m + 2, by omega⟩ = xi ∧
      env ⟨m + 3, by omega⟩ = yi ∧ env ⟨m + 4, by omega⟩ = d ∧ env ⟨m + 5, by omega⟩ = d2 ∧
      env ⟨m + 6, by omega⟩ = si ∧ env ⟨m + 7, by omega⟩ = sj := fun i j xi yi d d2 si sj => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
    · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
    · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
    · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
    · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
    · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
    · simp [fin_snoc_mk_lt, fin_snoc_mk_eq]
    · simp [fin_snoc_mk_eq]
  have hsucc_eq : ∀ a b : N, (∀ z : N, z ∈ₘ a ↔ z ∈ₘ b ∨ z = b) ↔ a = succOrdM b := fun a b =>
    ⟨fun h => extM fun z => (h z).trans (by rw [mem_succOrdM, or_comm]),
     fun h z => by rw [h, mem_succOrdM, or_comm]⟩
  have hemp_eq : ∀ e : N, (∀ a : N, ¬ (a ∈ₘ e)) ↔ e = emptyM N := fun e =>
    ⟨fun h => extM fun z => ⟨fun hz => (h z hz).elim, fun hz => (notMem_emptyM z hz).elim⟩,
     fun h a ha => notMem_emptyM a (h ▸ ha)⟩
  have h0_dom : emptyM N ∈ₘ succOrdM (xs dim) := by
    have hdim_ord : IsOrdinalM (xs dim) := isOrdinalM_mem omegaM_isOrdinal hdim
    rcases ord_trichotomy isOrdinalM_empty hdim_ord with hlt | hEq | hgt
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · rw [← hEq]; exact mem_succOrdM.mpr (Or.inl rfl)
    · exact (notMem_emptyM _ hgt).elim
  constructor
  · rintro ⟨⟨⟨sn, hsn, hfn⟩, hzero⟩, hstep⟩
    rw [hsucc_eq] at hsn; subst hsn
    refine ⟨hfn, appM_eq_of_mem hfn (hzero (emptyM N) (fun a => notMem_emptyM a)), fun i hi => ?_⟩
    obtain ⟨xi, hxiR, yi, hyiR, d, hdR, d2, hd2R, si, hsiR, sj, _,
      ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩ :=
      hstep i hi (succOrdM i) ((hsucc_eq (succOrdM i) i).mpr rfl)
    obtain ⟨ei, ej, exi, eyi, ed, ed2, esi, esj⟩ := hsnoc8 i (succOrdM i) xi yi d d2 si sj
    rw [ei, exi] at h1; rw [ei, eyi] at h2; rw [eyi, ed, exi] at h3
    rw [ed, ed2] at h4; rw [ei, esi] at h5; rw [esi, ed2, esj] at h6; rw [ej, esj] at h7
    have hxi : (xs x ⬝ₘ i) = xi := appM_eq_of_mem hx h1
    have hyi : (xs y ⬝ₘ i) = yi := appM_eq_of_mem hy h2
    have hsi : (xs s ⬝ₘ i) = si := appM_eq_of_mem hfn h5
    have hsj : (xs s ⬝ₘ succOrdM i) = sj := appM_eq_of_mem hfn h7
    rw [mem_binOp_iff F.add_fn hyiR hdR] at h3
    rw [mem_binOp_iff F.mul_fn hdR hdR] at h4
    rw [mem_binOp_iff F.add_fn hsiR hd2R] at h6
    refine ⟨d, hdR, by rw [hyi, hxi]; exact h3, by rw [hsj, hsi, h4, h6]⟩
  · rintro ⟨hfn, hzero, hstep⟩
    refine ⟨⟨⟨succOrdM (xs dim), (hsucc_eq _ _).mpr rfl, hfn⟩, fun e he => ?_⟩, fun i hi j hj => ?_⟩
    · rw [(hemp_eq e).mp he, ← hzero]; exact opairM_appM_mem hfn h0_dom
    · rw [(hsucc_eq j i).mp hj]
      obtain ⟨d, hdR, hdiff, hsum⟩ := hstep i hi
      have hdim_ord : IsOrdinalM (xs dim) := isOrdinalM_mem omegaM_isOrdinal hdim
      have hi_dom : i ∈ₘ succOrdM (xs dim) := mem_succOrdM.mpr (Or.inr hi)
      have hsi_dom : succOrdM i ∈ₘ succOrdM (xs dim) := by
        have hle : succOrdM i ⊆ₘ xs dim := fun z hz => by
          rcases mem_succOrdM.mp hz with rfl | hzi
          · exact hi
          · exact hdim_ord.1 i hi z hzi
        rcases (ord_sub_iff (isOrdinalM_succ (isOrdinalM_mem hdim_ord hi)) hdim_ord).mp hle with
          hlt | hEq
        · exact mem_succOrdM.mpr (Or.inr hlt)
        · rw [hEq]; exact mem_succOrdM.mpr (Or.inl rfl)
      have hxiR : (xs x ⬝ₘ i) ∈ₘ F.R := appM_mem hx hi
      have hyiR : (xs y ⬝ₘ i) ∈ₘ F.R := appM_mem hy hi
      have hd2R : (F.mul ⬝ₘ opairM d d) ∈ₘ F.R := appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨hdR,
        hdR⟩)
      have hsiR : (xs s ⬝ₘ i) ∈ₘ F.R := appM_mem hfn hi_dom
      have hsjR : (xs s ⬝ₘ succOrdM i) ∈ₘ F.R := appM_mem hfn hsi_dom
      obtain ⟨ei, ej, exi, eyi, ed, ed2, esi, esj⟩ :=
        hsnoc8 i (succOrdM i) (xs x ⬝ₘ i) (xs y ⬝ₘ i) d (F.mul ⬝ₘ opairM d d) (xs s ⬝ₘ i)
          (xs s ⬝ₘ succOrdM i)
      refine ⟨xs x ⬝ₘ i, hxiR, xs y ⬝ₘ i, hyiR, d, hdR, F.mul ⬝ₘ opairM d d, hd2R,
        xs s ⬝ₘ i, hsiR, xs s ⬝ₘ succOrdM i, hsjR,
        ⟨⟨⟨⟨⟨⟨by rw [ei, exi]; exact opairM_appM_mem hx hi,
              by rw [ei, eyi]; exact opairM_appM_mem hy hi⟩,
          by rw [eyi, ed, exi]; exact (mem_binOp_iff F.add_fn hyiR hdR).mpr hdiff⟩,
          by rw [ed, ed2]; exact (mem_binOp_iff F.mul_fn hdR hdR).mpr rfl⟩,
          by rw [ei, esi]; exact opairM_appM_mem hfn hi_dom⟩,
          by rw [esi, ed2, esj]; exact (mem_binOp_iff F.add_fn hsiR hd2R).mpr hsum.symm⟩,
          by rw [ej, esj]; exact opairM_appM_mem hfn hsi_dom⟩⟩

lemma realize_sqDistEqF_M {m : ℕ} (dim R add mul zero x y u v : Fin m)
    (val : Empty → N) (xs : Fin m → N) (F : CompleteOrderedFieldM N)
    (hdim : xs dim ∈ₘ omegaM N)
    (hR : xs R = F.R) (hadd : xs add = F.add) (hmul : xs mul = F.mul) (h0 : xs zero = F.zero)
    (hx : IsFuncM (xs x) (xs dim) F.R) (hy : IsFuncM (xs y) (xs dim) F.R)
    (hu : IsFuncM (xs u) (xs dim) F.R) (hv : IsFuncM (xs v) (xs dim) F.R) :
    (sqDistEqF dim R add mul zero x y u v).Realize val xs ↔
      SqDistEqM F (xs dim) (xs x) (xs y) (xs u) (xs v) := by
  simp only [sqDistEqF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bexF, realize_memOpairF_iff, Fin.snoc_last, Fin.snoc_castSucc, z0, z1, z2]
  constructor
  · rintro ⟨s₁, s₂, r, hr, ⟨⟨hs1, hs2⟩, hm1⟩, hm2⟩
    let env : Fin (m + 3) → N :=
      Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) xs s₁)
        s₂) r
    have h1 := (realize_isSqDistSeqF_M z2 dim.castSucc.castSucc.castSucc
      R.castSucc.castSucc.castSucc
      add.castSucc.castSucc.castSucc mul.castSucc.castSucc.castSucc zero.castSucc.castSucc.castSucc
      x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc val env F
      (by simpa [env] using hdim) (by simpa [env] using hR) (by simpa [env] using hadd)
      (by simpa [env] using hmul) (by simpa [env] using h0) (by simpa [env] using hx)
        (by simpa [env] using hy)).mp hs1
    have h2 := (realize_isSqDistSeqF_M z1 dim.castSucc.castSucc.castSucc
      R.castSucc.castSucc.castSucc
      add.castSucc.castSucc.castSucc mul.castSucc.castSucc.castSucc zero.castSucc.castSucc.castSucc
      u.castSucc.castSucc.castSucc v.castSucc.castSucc.castSucc val env F
      (by simpa [env] using hdim) (by simpa [env] using hR) (by simpa [env] using hadd)
      (by simpa [env] using hmul) (by simpa [env] using h0) (by simpa [env] using hu)
        (by simpa [env] using hv)).mp hs2
    simp only [env, z2, z1, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
    exact ⟨s₁, s₂, r, hR ▸ hr, h1, h2, appM_eq_of_mem h1.1 hm1, appM_eq_of_mem h2.1 hm2⟩
  · rintro ⟨s₁, s₂, r, hr, hs1, hs2, he1, he2⟩
    let env : Fin (m + 3) → N :=
      Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) xs s₁)
        s₂) r
    refine ⟨s₁, s₂, r, hR.symm ▸ hr, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (realize_isSqDistSeqF_M z2 dim.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc
        add.castSucc.castSucc.castSucc mul.castSucc.castSucc.castSucc
          zero.castSucc.castSucc.castSucc
        x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc val env F
        (by simpa [env] using hdim) (by simpa [env] using hR) (by simpa [env] using hadd)
        (by simpa [env] using hmul) (by simpa [env] using h0) (by simpa [env] using hx)
          (by simpa [env] using hy)).mpr
        (by simpa [env, z2] using hs1)
    · exact (realize_isSqDistSeqF_M z1 dim.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc
        add.castSucc.castSucc.castSucc mul.castSucc.castSucc.castSucc
          zero.castSucc.castSucc.castSucc
        u.castSucc.castSucc.castSucc v.castSucc.castSucc.castSucc val env F
        (by simpa [env] using hdim) (by simpa [env] using hR) (by simpa [env] using hadd)
        (by simpa [env] using hmul) (by simpa [env] using h0) (by simpa [env] using hu)
          (by simpa [env] using hv)).mpr
        (by simpa [env, z1] using hs2)
    · rw [← he1]; exact opairM_appM_mem hs1.1 (mem_succOrdM.mpr (Or.inl rfl))
    · rw [← he2]; exact opairM_appM_mem hs2.1 (mem_succOrdM.mpr (Or.inl rfl))

/-- Exact realization of `erdos1127Sentence` inside any model `N ⊨ ZFC`! -/
theorem models_E1127_iff :
    (N ⊨ erdos1127Sentence) ↔
      ∀ (F : CompleteOrderedFieldM N) (dim : N), dim ∈ₘ omegaM N → dim ≠ emptyM N →
        E1127DimM F dim := by
  simp only [erdos1127Sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_ballF, BoundedFormula.realize_not, realize_emptyF,
    realize_isOmegaF_iff, realize_isCompleteOrderedFieldF_M,
    z0, z1, z2, z3, z4, z5, Fin.snoc_last, Fin.snoc_castSucc]
  have hemp_ne : ∀ d : N, (¬ ∀ a : N, ¬ (a ∈ₘ d)) ↔ d ≠ emptyM N := fun d =>
    ⟨fun h hE => h (fun a ha => notMem_emptyM a (hE ▸ ha)),
     fun hne hall => hne (extM fun z => ⟨fun hz => (hall z hz).elim, fun hz => (notMem_emptyM z
       hz).elim⟩)⟩
  have hDim_iff : ∀ (F : CompleteOrderedFieldM N) (dim : N), dim ∈ₘ omegaM N →
      ((E1127DimF ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4,
        by omega⟩).Realize
        default
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default
          F.R) F.add) F.mul) F.le) F.zero) F.one) (omegaM N)) dim) ↔
        E1127DimM F dim) := fun F dim hdim => by
    let base : Fin 8 → N :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default F.R)
        F.add) F.mul) F.le) F.zero) F.one) (omegaM N)) dim
    change (E1127DimF ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4,
      by omega⟩).Realize default base ↔ _
    have hb0 : base ⟨0, by omega⟩ = F.R := rfl
    have hb1 : base ⟨1, by omega⟩ = F.add := rfl
    have hb2 : base ⟨2, by omega⟩ = F.mul := rfl
    have hb4 : base ⟨4, by omega⟩ = F.zero := rfl
    have hb6 : base ⟨6, by omega⟩ = omegaM N := rfl
    have hb7 : base ⟨7, by omega⟩ = dim := rfl
    simp only [E1127DimF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_ballF,
      BoundedFormula.realize_not, realize_eqF, realize_isFuncSpaceF_M, realize_isFuncF_iff,
      realize_memOpairF_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
    have hsnoc7 : ∀ (Rn c x y u v k : N),
        let env : Fin 15 → N :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc base Rn) c) x) y)
            u) v) k
        env ⟨8, by omega⟩ = Rn ∧ env ⟨9, by omega⟩ = c ∧ env ⟨10, by omega⟩ = x ∧
        env ⟨11, by omega⟩ = y ∧ env ⟨12, by omega⟩ = u ∧ env ⟨13, by omega⟩ = v ∧
        env ⟨14, by omega⟩ = k := fun Rn c x y u v k =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hb0, hb6, hb7]
    constructor
    · rintro ⟨Rn, rfl, c, hc, hdist⟩
      refine ⟨c, hc, fun x hx y hy u hu v hv hxy hxu hxv hne1 hne2 hsq => ?_⟩
      set k := c ⬝ₘ x
      have hk : k ∈ₘ omegaM N := appM_mem hc hx
      let env : Fin 15 → N :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc base (funsM dim F.R))
          c) x) y) u) v) k
      have hsq_iff := realize_sqDistEqF_M
        (⟨7, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨0, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨1, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨2, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨4, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        ⟨10, by omega⟩ ⟨11, by omega⟩ ⟨12, by omega⟩ ⟨13, by omega⟩ default env F
        hdim rfl rfl rfl rfl (mem_funsM.mp hx) (mem_funsM.mp hy) (mem_funsM.mp hu) (mem_funsM.mp hv)
      have hkx : opairM x k ∈ₘ c := opairM_appM_mem hc hx
      have hky : opairM y k ∈ₘ c := hxy ▸ opairM_appM_mem hc hy
      have hku : opairM u k ∈ₘ c := hxu ▸ opairM_appM_mem hc hu
      have hkv : opairM v k ∈ₘ c := hxv ▸ opairM_appM_mem hc hv
      exact hdist x hx y hy u hu v hv k hk ⟨⟨⟨⟨⟨⟨hkx, hky⟩, hku⟩, hkv⟩, hne1⟩, hne2⟩,
        hsq_iff.mpr hsq⟩
    · rintro ⟨c, hc, hdist⟩
      refine ⟨funsM dim F.R, rfl, c, hc, fun x hx y hy u hu v hv k _ ⟨⟨⟨⟨⟨⟨hkx, hky⟩, hku⟩, hkv⟩,
        hne1⟩, hne2⟩, hsq'⟩ => ?_⟩
      let env : Fin 15 → N :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc base (funsM dim F.R))
          c) x) y) u) v) k
      have hcx : (c ⬝ₘ x) = k := appM_eq_of_mem hc hkx
      have hcy : (c ⬝ₘ y) = k := appM_eq_of_mem hc hky
      have hcu : (c ⬝ₘ u) = k := appM_eq_of_mem hc hku
      have hcv : (c ⬝ₘ v) = k := appM_eq_of_mem hc hkv
      have hsq_iff := realize_sqDistEqF_M
        (⟨7, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨0, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨1, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨2, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (⟨4, by omega⟩ : Fin 8).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        ⟨10, by omega⟩ ⟨11, by omega⟩ ⟨12, by omega⟩ ⟨13, by omega⟩ default env F
        hdim rfl rfl rfl rfl (mem_funsM.mp hx) (mem_funsM.mp hy) (mem_funsM.mp hu) (mem_funsM.mp hv)
      exact hdist x hx y hy u hu v hv (hcx.trans hcy.symm) (hcx.trans hcu.symm) (hcx.trans hcv.symm)
        hne1 hne2 (hsq_iff.mp hsq')
  constructor
  · intro h F dim hdim hne
    have h1 := h F.R F.add F.mul F.le F.zero F.one ⟨⟨F, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      (omegaM N) rfl dim hdim ((hemp_ne dim).mpr hne)
    exact (hDim_iff F dim hdim).mp h1
  · intro h R add mul le zero one ⟨⟨F, hR, hadd, hmul, hle, h0, h1⟩⟩ w hw dim hdim hne
    subst hw
    have hne' := (hemp_ne dim).mp hne
    rw [← hR, ← hadd, ← hmul, ← hle, ← h0, ← h1]
    exact (hDim_iff F dim hdim).mpr (h F dim hdim hne')

end SqDistRealize

end Internal
end Erdos1127
