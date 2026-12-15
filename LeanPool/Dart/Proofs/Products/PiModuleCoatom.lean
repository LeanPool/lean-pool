/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Products.PiCentralIdempotent
public import Mathlib.Order.Atoms

/-! # Splitting a module over a product ring along a coordinate idempotent

Shared infrastructure for `MP5` (finite products) of `P148` ("max ring": every nonzero module
has a maximal submodule).

Let `A = ∏_{i ∈ ι} R i` and let `M` be an `A`-module.  The coordinate idempotent
`e i = Pi.single i 1` is **central**, so

* `PiCoatom.ann R M i = {x | e i • x = 0}` is an `A`-submodule, and
* on the quotient `PiCoatom.Q R M i = M ⧸ ann R M i` the element `e i` acts as the identity.

The second point is what makes `Q R M i` a module over the *factor* `R i`, via
`r • x := Pi.single i r • x`: `Pi.single i` is additive and multiplicative and sends `1` to `e i`,
which acts as `1` here.  Moreover the two scalar actions have the **same** submodules
(`PiCoatom.smul_eq`: `a • x = (a i) • x`), so coatoms of `Submodule (R i) (Q R M i)` are coatoms of
`Submodule A (Q R M i)`, and pull back to coatoms of `Submodule A M` along `mkQ`.

Finiteness of `ι` is used exactly once, in `PiCoatom.exists_ann_ne_top`: `∑ i, e i = 1`, so a
nonzero element of `M` is not killed by every `e i`.  (For an infinite `ι` that sum does not exist,
which is the shape of the obstruction to `MP6`.)
-/

@[expose] public section

universe u

namespace DartLean



namespace PiCoatom

variable {ι : Type u} [DecidableEq ι] (R : ι → Type u) [∀ i, Ring (R i)]
variable (M : Type u) [AddCommGroup M] [Module (∀ j, R j) M] (i : ι)

/-! ## The annihilator of the coordinate idempotent -/

/-- `{x ∈ M | e i • x = 0}`, an `A`-submodule because `e i` is central. -/
def ann : Submodule (∀ j, R j) M where
  carrier := {x : M | (Pi.single i (1 : R i) : ∀ j, R j) • x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (Pi.single i (1 : R i) : ∀ j, R j) • (x + y) = 0
    rw [smul_add, show (Pi.single i (1 : R i) : ∀ j, R j) • x = 0 from hx,
      show (Pi.single i (1 : R i) : ∀ j, R j) • y = 0 from hy, add_zero]
  smul_mem' a x hx := by
    change (Pi.single i (1 : R i) : ∀ j, R j) • (a • x) = 0
    rw [smul_smul, piSingle_one_central i a, ← smul_smul,
      show (Pi.single i (1 : R i) : ∀ j, R j) • x = 0 from hx, smul_zero]

@[simp] theorem mem_ann {x : M} :
    x ∈ ann R M i ↔ (Pi.single i (1 : R i) : ∀ j, R j) • x = 0 := Iff.rfl

/-- **Some coordinate idempotent does not kill `M`**, when `ι` is finite and `M` is nontrivial:
the `e i` sum to `1`. -/
theorem exists_ann_ne_top [Finite ι] [Nontrivial M] :
    ∃ i : ι, ann R M i ≠ ⊤ := by
  classical
  cases nonempty_fintype ι
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  by_contra hcon
  have hall : ∀ i : ι, ann R M i = ⊤ := fun i => by
    by_contra hi; exact hcon ⟨i, hi⟩
  refine hm ?_
  have hone : ∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j) = 1 := by
    have := Finset.univ_sum_single (1 : ∀ j, R j)
    simpa using this
  calc m = (1 : ∀ j, R j) • m := (one_smul _ m).symm
    _ = (∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j)) • m := by rw [hone]
    _ = ∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j) • m := Finset.sum_smul
    _ = 0 := Finset.sum_eq_zero fun i _ => (mem_ann R M i).mp (by rw [hall i]; trivial)

/-- **The elementwise form of `exists_ann_ne_top`**: a nonzero element of `M` survives some
coordinate idempotent.  (Used for `MP5_P102`.) -/
theorem exists_piSingle_smul_ne_zero [Finite ι] {m : M} (hm : m ≠ 0) :
    ∃ i : ι, (Pi.single i (1 : R i) : ∀ j, R j) • m ≠ 0 := by
  classical
  cases nonempty_fintype ι
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  refine hm ?_
  have hone : ∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j) = 1 := by
    have := Finset.univ_sum_single (1 : ∀ j, R j)
    simpa using this
  calc m = (1 : ∀ j, R j) • m := (one_smul _ m).symm
    _ = (∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j)) • m := by rw [hone]
    _ = ∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j) • m := Finset.sum_smul
    _ = 0 := Finset.sum_eq_zero fun i _ => hcon i

/-! ## The quotient, as a module over the factor -/

/-- `M ⧸ Ann(e i)`, on which `e i` acts as the identity. -/
abbrev Q : Type u := M ⧸ ann R M i

theorem piSingle_one_smul_q (x : Q R M i) :
    (Pi.single i (1 : R i) : ∀ j, R j) • x = x := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (ann R M i) x
  rw [← Submodule.Quotient.mk_smul]
  refine (Submodule.Quotient.eq _).mpr ?_
  change (Pi.single i (1 : R i) : ∀ j, R j) •
    ((Pi.single i (1 : R i) : ∀ j, R j) • m - m) = 0
  rw [smul_sub, smul_smul, (isIdempotentElem_piSingle_one i).eq, sub_self]

instance : SMul (R i) (Q R M i) :=
  ⟨fun r x => (Pi.single i r : ∀ j, R j) • x⟩

theorem smul_def (r : R i) (x : Q R M i) :
    r • x = (Pi.single i r : ∀ j, R j) • x := rfl

theorem piSingle_mul (a b : R i) :
    (Pi.single i (a * b) : ∀ j, R j) = Pi.single i a * Pi.single i b := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

instance : Module (R i) (Q R M i) where
  one_smul x := by rw [smul_def]; exact piSingle_one_smul_q R M i x
  mul_smul r s x := by rw [smul_def, smul_def, smul_def, piSingle_mul, mul_smul]
  smul_zero r := by rw [smul_def, smul_zero]
  smul_add r x y := by rw [smul_def, smul_def, smul_def, smul_add]
  add_smul r s x := by rw [smul_def, smul_def, smul_def, Pi.single_add, add_smul]
  zero_smul x := by rw [smul_def, Pi.single_zero, zero_smul]

/-- **The two scalar actions on `Q R M i` have the same orbits**: `a` acts as its `i`-th coordinate,
because `e i` acts as the identity. -/
theorem smul_eq (a : ∀ j, R j) (x : Q R M i) : a • x = (a i) • x := by
  rw [smul_def]
  conv_lhs => rw [← piSingle_one_smul_q R M i x]
  rw [smul_smul, mul_piSingle_one]

/-! ## Transferring submodules and coatoms -/

variable {R M i}

/-- An `R i`-submodule of `Q R M i` is an `A`-submodule. -/
def toA (N : Submodule (R i) (Q R M i)) : Submodule (∀ j, R j) (Q R M i) where
  carrier := N
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' a x hx := by
    change a • x ∈ N
    rw [smul_eq]
    exact N.smul_mem _ hx

/-- An `A`-submodule of `Q R M i` is an `R i`-submodule. -/
def ofA (N : Submodule (∀ j, R j) (Q R M i)) : Submodule (R i) (Q R M i) where
  carrier := N
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' r x hx := by
    change r • x ∈ N
    rw [smul_def]
    exact N.smul_mem _ hx

@[simp] theorem coe_toA (N : Submodule (R i) (Q R M i)) : (toA N : Set (Q R M i)) = N := rfl
@[simp] theorem coe_ofA (N : Submodule (∀ j, R j) (Q R M i)) : (ofA N : Set (Q R M i)) = N := rfl

/-- Coatoms transfer from the factor's submodule lattice to the product's. -/
theorem isCoatom_toA {N : Submodule (R i) (Q R M i)} (h : IsCoatom N) : IsCoatom (toA N) := by
  refine ⟨fun htop => h.1 ?_, fun P hP => ?_⟩
  · refine SetLike.ext' ?_
    have : (toA N : Set (Q R M i)) = (⊤ : Submodule (∀ j, R j) (Q R M i)) := by rw [htop]
    simpa using this
  · have hlt : N < ofA P := by
      refine lt_of_le_of_ne (fun x hx => (hP.le hx : x ∈ P)) ?_
      intro heq
      refine hP.ne (SetLike.ext' ?_)
      have hset : (N : Set (Q R M i)) = (ofA P : Set (Q R M i)) :=
        congrArg (fun S : Submodule (R i) (Q R M i) => (S : Set (Q R M i))) heq
      simpa using hset
    have := h.2 _ hlt
    refine SetLike.ext' ?_
    have h2 : (ofA P : Set (Q R M i)) = (⊤ : Submodule (R i) (Q R M i)) := by rw [this]
    simpa using h2

/-! ## Pulling a coatom back through `mkQ` -/

variable {S : Type u} [Ring S] {X : Type u} [AddCommGroup X] [Module S X]

/-- A coatom of `X ⧸ p` pulls back to a coatom of `X`. -/
theorem isCoatom_comap_mkQ {p : Submodule S X} {N : Submodule S (X ⧸ p)} (h : IsCoatom N) :
    IsCoatom (N.comap p.mkQ) := by
  rw [← isSimpleModule_iff_isCoatom] at h ⊢
  have hle : p ≤ N.comap p.mkQ := by
    intro x hx
    simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero p).mpr hx]
  have hmap : (N.comap p.mkQ).map p.mkQ = N :=
    Submodule.map_comap_eq_of_surjective p.mkQ_surjective N
  have e : ((X ⧸ p) ⧸ (N.comap p.mkQ).map p.mkQ) ≃ₗ[S] X ⧸ N.comap p.mkQ :=
    Submodule.quotientQuotientEquivQuotient p (N.comap p.mkQ) hle
  rw [hmap] at e
  exact (e.symm.isSimpleModule_iff).mpr h

end PiCoatom

end DartLean
