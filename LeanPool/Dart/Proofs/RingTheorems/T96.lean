/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Database of Ring Theory logic entry 000096 -/

@[expose] public section

universe u

namespace DartLean

open P25

variable {R : Type u} [Ring R]

/-- `LOG_000096`: "ring is local ===> ring is semiperfect" (`P23 ⟹ P25`).

Both properties are `SymmetricRingProperty`s here (DART marks `PROP_000023` and `PROP_000025`
`symmetric: true`), so there is no sidedness question and the statement is literally DART's.

The argument is done against `P25`'s two conjuncts, "semilocal" (`P24`: `R ⧸ J(R)` is
Artinian) and "lift/rad" (idempotents of `R ⧸ J(R)` lift to idempotents of `R`).

## Mathematical content

The classical fact underlying both halves is that in a (possibly noncommutative) local ring the
Jacobson radical is *exactly* the set of nonunits. Mathlib has this only for `CommSemiring`
(`IsLocalRing.ringJacobson_eq_maximalIdeal`); the noncommutative inclusion needed here,
`IsLocalRing.mem_jacobson_of_not_isUnit`, comes from `DartLean/Slop/Radicals/LocalRingBasic.lean`
    (via
Dedekind-finiteness of local rings, which in turn rests on idempotents in a local ring being
trivial).

* **Semilocal.** Every element of `R ⧸ J(R)` is a unit or zero (units map to units; nonunits land
  in `J(R)`), and `R ⧸ J(R)` is nontrivial since `J(R) < ⊤`. So it is a *division ring*
  (`DivisionRing.ofIsUnitOrEqZero`), and division rings are Artinian.
* **lift/rad.** By `P25.liftRad_iff` it suffices, given `x * x - x ∈ J(R)`, to produce an
  idempotent `e` with `e - x ∈ J(R)`. Take `e = 0` if `x` is a nonunit (then `x ∈ J(R)`), and
  `e = 1` if `x` is a unit — for then `x - 1 = x⁻¹ * (x * x - x) ∈ J(R)`, as `J(R)` is a left
  ideal. (Concretely: over a local ring the idempotents of `R ⧸ J(R)`, a division ring, are only
  `0` and `1`, which lift trivially.)

This holds for an arbitrary, possibly noncommutative, local
ring; `IsLocalRing` extends `Nontrivial`. -/
@[dart_ring_theorem]
theorem T96 : P23 R → P25 R := by
  dsimp [P23, P25, P24]
  intro h
  have _ : IsLocalRing R := h
  constructor
  · -- Semilocal: `R ⧸ J(R)` is a division ring, hence Artinian.
    have hnt : Nontrivial (R ⧸ Ring.jacobson R) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top R).ne
    have hall : ∀ a : R ⧸ Ring.jacobson R, IsUnit a ∨ a = 0 := by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      by_cases hx : IsUnit x
      · exact Or.inl (hx.map (Ideal.Quotient.mk (Ring.jacobson R)))
      · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr (IsLocalRing.mem_jacobson_of_not_isUnit
          hx))
    let _ : DivisionRing (R ⧸ Ring.jacobson R) := DivisionRing.ofIsUnitOrEqZero hall
    exact inferInstance
  · -- lift/rad: the only idempotents of `R ⧸ J(R)` are `0` and `1`, and both lift.
    rw [liftRad_iff]
    intro x hx
    by_cases hu : IsUnit x
    · refine ⟨1, one_mul 1, ?_⟩
      obtain ⟨u, rfl⟩ := hu
      have hmem : ((u : R) - 1) ∈ Ring.jacobson R := by
        have h1 := Ideal.mul_mem_left (Ring.jacobson R) ((u⁻¹ : Rˣ) : R) hx
        have h2 : ((u⁻¹ : Rˣ) : R) * ((u : R) * (u : R) - (u : R)) = (u : R) - 1 := by
          rw [mul_sub, ← mul_assoc, u.inv_mul, one_mul]
        rwa [h2] at h1
      have h3 : (1 : R) - (u : R) = -((u : R) - 1) := by noncomm_ring
      rw [h3]
      exact neg_mem hmem
    · refine ⟨0, mul_zero 0, ?_⟩
      have h4 : (0 : R) - x = -x := by noncomm_ring
      rw [h4]
      exact neg_mem (IsLocalRing.mem_jacobson_of_not_isUnit hu)

end DartLean
