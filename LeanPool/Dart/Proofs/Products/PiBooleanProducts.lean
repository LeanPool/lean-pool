/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.Rings.R57.ULift
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

/-! # `∏_{n ∈ ℕ} 𝔽₂` as a literal `MP6` product, and the two generic refuters

Shared infrastructure for the `MP5`/`MP6` column (semilocal / semiperfect / serial
family).

`MP6` quantifies over *literal* dependent products `∀ i, R i` with `ι, R i : Type u`, whereas the
repo's standing infinite-product witness is `BooleanWitness = ULift (ℕ → 𝔽₂)`
(`DartLean/Slop/Framework/LocalMetaProperty.lean`), which is a `ULift` of a product rather than a
    product of
`ULift`s.  `PiBooleanWitness` below is the same ring presented in the shape `MP6` wants, together
with the ring isomorphism relating the two, so that the whole existing `BooleanWitness` catalogue
(not Noetherian, not Artinian even mod `J`, infinite orthogonal idempotent family, incomparable
principal ideals, …) becomes an `MP6` refutation engine:

`not_MP6_of_booleanWitness` — *a property that holds of the field `𝔽₂` and fails for
`∏_ℕ 𝔽₂` is not stable under arbitrary products.*

This is the infinite-index counterpart of `not_MP5_of_qWitness_pair`
(`DartLean/Slop/Products/PiCentralIdempotent.lean`), which only reaches the two-fold product.

The file also carries the two-fold refuter for **chain conditions on the ideal lattice**
(`not_chain_ideals_of_idempotent`): a nontrivial idempotent — not even required to be central —
makes `Re` and `R(1-e)` incomparable left ideals.
-/

@[expose] public section

universe u

namespace DartLean



/-! ## A nontrivial idempotent breaks comparability of ideals -/

/-- **A ring with an idempotent other than `0` and `1` does not have a linearly ordered ideal
lattice.**  The principal left ideals `Re = span {e}` and `R(1-e) = span {1-e}` are incomparable:
`e ∈ R(1 - e)` would give `e = e² = r(1-e)e = 0`, and `1 - e ∈ Re` would give `1 - e = 0`.

No centrality is needed, so this applies verbatim to the coordinate idempotent `Pi.single i 1` of
any product of two or more nontrivial rings. -/
theorem not_chain_ideals_of_idempotent {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)
    (h0 : e ≠ 0) (h1 : e ≠ 1) : ¬ ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := by
  intro hchain
  have key : ∀ (a b : R), IsIdempotentElem a → b * a = 0 →
      Ideal.span {a} ≤ Ideal.span {b} → a = 0 := by
    intro a b ha hba hle
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self a))
    calc a = a * a := ha.eq.symm
      _ = r * (b * a) := by rw [← hr, mul_assoc]
      _ = 0 := by rw [hba, mul_zero]
  have hone_sub : IsIdempotentElem (1 - e) := he.one_sub
  have hmul : (1 - e) * e = 0 := by
    rw [sub_mul, one_mul, he.eq, sub_self]
  have hmul' : e * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases hchain (Ideal.span {e}) (Ideal.span {1 - e}) with hle | hle
  · exact h0 (key e (1 - e) he hmul hle)
  · exact h1 (sub_eq_zero.mp (key (1 - e) e hone_sub hmul' hle)).symm

/-! ## `∏_ℕ 𝔽₂` in the shape `MP6` demands -/

/-- The index type of the standing infinite product, in `Type u`. -/
abbrev BoolIndex : Type u := ULift.{u} ℕ

/-- The two-element field in `Type u`. -/
abbrev F2Witness : Type u := ULift.{u} (ZMod 2)

instance : Field F2Witness.{u} := ULift.field

/-- `∏_{n ∈ ℕ} 𝔽₂` written as a literal dependent product over `Type u`, which is the shape
`MP5`/`MP6` quantify over. -/
abbrev PiBooleanWitness : Type u := ∀ _ : BoolIndex.{u}, F2Witness.{u}

/-- `PiBooleanWitness ≃+* BooleanWitness`: both are `∏_{n ∈ ℕ} 𝔽₂`, only the `ULift`s sit in
different places. -/
def piBooleanWitnessEquiv : PiBooleanWitness.{u} ≃+* BooleanWitness.{u} where
  toFun f := ULift.up fun n => (f (ULift.up n)).down
  invFun g := fun m => ULift.up (g.down m.down)
  left_inv _f := rfl
  right_inv _g := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **The bulk `MP6` refuter.**  A property that holds of the field `𝔽₂` but fails for
`∏_ℕ 𝔽₂` is not stable under arbitrary products. -/
theorem not_MP6_of_booleanWitness {P : RingProperty} (hwit : P.left F2Witness.{u})
    (hfail : ¬ P.left BooleanWitness.{u}) : ¬ MP6.{u} P := by
  intro h
  dsimp [MP6] at h
  exact hfail (P.well_defined piBooleanWitnessEquiv
    (h (fun _ : BoolIndex.{u} => F2Witness.{u}) (fun _ => hwit)))

end DartLean
