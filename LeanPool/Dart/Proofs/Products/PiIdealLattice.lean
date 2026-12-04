/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Algebra.Group.Pi.Units

public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

/-! # The ideal lattice and the Jacobson radical of a product of rings

Shared infrastructure for the `MP5`/`MP6` (finite / arbitrary products) column
(semilocal / semiperfect / serial family).

Two independent facts live here.

* **`Ideal (∀ i, R i) ≃o ∀ i, Ideal (R i)` for a *finite* index type** (`piIdealOrderIso`).  The
  forward map is `I ↦ (I.map (Pi.evalRingHom R i))ᵢ` and the inverse is Mathlib's `Ideal.pi`;
  Mathlib already has `Ideal.pi_le_pi_iff` and `Ideal.map_evalRingHom_pi`, but not the surjectivity
  `Ideal.pi (fun i ↦ I.map (eval i)) = I`, which is where finiteness enters: `x = ∑ i, single i (x
    i)`
  is a *finite* sum, and each `single i (x i) = single i 1 * y` for a `y ∈ I` with `y i = x i`.
  This is **false for infinite index types** — the ideal of finitely supported elements of
  `∏_ℕ 𝔽₂` has all coordinate projections equal to `⊤`, but is not `⊤`.
* **`Ring.jacobson (∀ i, R i) = Ideal.pi (fun i ↦ Ring.jacobson (R i))`** (`Ring.jacobson_pi`), and
  the induced `(∀ i, R i) ⧸ J ≃+* ∀ i, (R i ⧸ J (R i))` (`piQuotJacobsonEquiv`).  These need **no**
  finiteness: the Jacobson radical has the elementwise description
  `x ∈ J(R) ↔ ∀ y, IsUnit (1 + y * x)` (`TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left`) and
  units of a product are coordinatewise (`Pi.isUnit_iff`).
-/

@[expose] public section

universe u v

namespace DartLean



namespace PiIdeal

variable {ι : Type u} {R : ι → Type v} [∀ i, Ring (R i)]

theorem evalRingHom_surjective (i : ι) : Function.Surjective (Pi.evalRingHom R i) := by
  classical
  intro y
  exact ⟨Function.update 0 i y, by simp⟩

/-- The `i`-th coordinate ideal of an ideal of a product: the image under evaluation. -/
abbrev proj (I : Ideal (∀ i, R i)) (i : ι) : Ideal (R i) := I.map (Pi.evalRingHom R i)

theorem mem_proj_iff {I : Ideal (∀ i, R i)} {i : ι} {y : R i} :
    y ∈ proj I i ↔ ∃ x ∈ I, x i = y :=
  Ideal.mem_map_iff_of_surjective _ (evalRingHom_surjective i)

theorem le_pi_proj (I : Ideal (∀ j, R j)) : I ≤ Ideal.pi (proj I) := fun x hx =>
  (Ideal.mem_pi _ _).mpr fun _i => mem_proj_iff.mpr ⟨x, hx, rfl⟩

/-- **A nonzero ideal of a product has a nonzero coordinate.**  No finiteness. -/
theorem exists_proj_ne_bot {I : Ideal (∀ i, R i)} (h : I ≠ ⊥) : ∃ i, proj I i ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    exact hx0 (funext fun j => not_not.mp fun hj => hcon ⟨j, hj⟩)
  refine ⟨i, fun hbot => hi ?_⟩
  have : x i ∈ proj I i := mem_proj_iff.mpr ⟨x, hx, rfl⟩
  rw [hbot] at this
  simpa using this

/-- **Every ideal of a finite product of rings is a product of ideals.**  The coordinate ideals
`proj I i` reassemble to `I`; finiteness is used for `x = ∑ i, Pi.single i (x i)`. -/
theorem pi_proj_eq [Finite ι] (I : Ideal (∀ i, R i)) : Ideal.pi (proj I) = I := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm (fun x hx => ?_) (le_pi_proj I)
  have hsingle : ∀ i : ι, (Pi.single i (x i) : ∀ j, R j) ∈ I := by
    intro i
    obtain ⟨y, hyI, hy⟩ := mem_proj_iff.mp ((Ideal.mem_pi _ _).mp hx i)
    have : (Pi.single i (1 : R i) : ∀ j, R j) * y = Pi.single i (x i) := by
      funext j
      by_cases h : j = i
      · subst h; simp [hy]
      · simp [h]
    rw [← this]
    exact I.mul_mem_left _ hyI
  have hsum : ∑ i : ι, (Pi.single i (x i) : ∀ j, R j) = x := Finset.univ_sum_single x
  rw [← hsum]
  exact Ideal.sum_mem _ fun i _ => hsingle i

/-- **The ideal lattice of a finite product is the product of the ideal lattices**, as an order
isomorphism. -/
def piIdealOrderIso [Finite ι] : Ideal (∀ i, R i) ≃o (∀ i, Ideal (R i)) where
  toFun := proj
  invFun := Ideal.pi
  left_inv I := pi_proj_eq I
  right_inv J := funext fun i => Ideal.map_evalRingHom_pi i
  map_rel_iff' {I I'} := by
    constructor
    · intro h
      rw [← pi_proj_eq I, ← pi_proj_eq I']
      exact Ideal.pi_le_pi_iff.mpr h
    · intro h i
      exact Ideal.map_mono h

@[simp] theorem piIdealOrderIso_apply [Finite ι] (I : Ideal (∀ i, R i)) :
    piIdealOrderIso I = proj I := rfl

@[simp] theorem piIdealOrderIso_symm_apply [Finite ι] (J : ∀ i, Ideal (R i)) :
    piIdealOrderIso.symm J = Ideal.pi J := rfl

/-! ## The Jacobson radical of an arbitrary product -/

/-- **The Jacobson radical of a product is the product of the Jacobson radicals**, for an
arbitrary index type.  Both sides are described elementwise by "`1 + y * x` is a unit for all
`y`", and units of a product are coordinatewise. -/
theorem jacobson_pi : Ring.jacobson (∀ i, R i) = Ideal.pi (fun i => Ring.jacobson (R i)) := by
  classical
  ext x
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, Ideal.mem_pi]
  constructor
  · intro h i
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro yi
    have := Pi.isUnit_iff.mp (h (Function.update 0 i yi)) i
    simpa using this
  · intro h y
    refine Pi.isUnit_iff.mpr fun i => ?_
    have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (h i)) (y i)
    simpa using this

/-- The natural surjection `∀ i, R i → ∀ i, (R i ⧸ J (R i))`. -/
def toQuotJacobson : (∀ i, R i) →+* ∀ i, (R i ⧸ Ring.jacobson (R i)) :=
  RingHom.pi fun i => (Ideal.Quotient.mk (Ring.jacobson (R i))).comp (Pi.evalRingHom R i)

theorem toQuotJacobson_apply (x : ∀ i, R i) (i : ι) :
    toQuotJacobson x i = Ideal.Quotient.mk (Ring.jacobson (R i)) (x i) := rfl

theorem toQuotJacobson_surjective :
    Function.Surjective (toQuotJacobson (R := R)) := by
  classical
  intro y
  choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Ring.jacobson (R i)) (y i)
  exact ⟨x, funext fun i => hx i⟩

theorem ker_toQuotJacobson :
    RingHom.ker (toQuotJacobson (R := R)) = Ring.jacobson (∀ i, R i) := by
  rw [jacobson_pi]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_pi, funext_iff, toQuotJacobson_apply, Pi.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem]

/-- **`(∀ i, R i) ⧸ J ≃+* ∀ i, (R i ⧸ J (R i))`**, for an arbitrary index type. -/
noncomputable def piQuotJacobsonEquiv :
    ((∀ i, R i) ⧸ Ring.jacobson (∀ i, R i)) ≃+* ∀ i, (R i ⧸ Ring.jacobson (R i)) :=
  (Ideal.quotEquivOfEq (ker_toQuotJacobson (R := R)).symm).trans
    (RingHom.quotientKerEquivOfSurjective toQuotJacobson_surjective)

theorem piQuotJacobsonEquiv_mk (x : ∀ i, R i) (i : ι) :
    piQuotJacobsonEquiv (Ideal.Quotient.mk _ x) i
      = Ideal.Quotient.mk (Ring.jacobson (R i)) (x i) := rfl

end PiIdeal

end DartLean
