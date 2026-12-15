/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P118.Def

/-! # Database of Ring Theory logic entry 000329 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000329`: "ring is commutative AND ring is von Neumann regular ===> ring is normal".

All three properties are `SymmetricRingProperty`s (side code 0), so no `.left`/`.right` appears.

`P118` ("normal") asks that `R_p` be an integrally closed domain for every prime `p`.  For a
commutative von Neumann regular ring we prove the much stronger statement that **every `R_p` is a
field**, from which both conjuncts follow by instance search.

Proof that `R_p` is a field: let `z = x/s ≠ 0` and pick `y` with `x = x * y * x`; then
`e := x * y` is idempotent and `x * e = x`.  Since `p` is prime, either `e ∈ p` or `e ∉ p`.

* If `e ∈ p` then `1 - e ∉ p` (otherwise `1 ∈ p`), so `1 - e` lies in `p.primeCompl`, and
  `(1 - e) * x = x - x * e = 0` forces `z = x/s = 0` — contradiction.
* If `e ∉ p` then `e ∈ p.primeCompl`, so `algebraMap e = algebraMap x * algebraMap y` is a unit
  in `R_p`, hence so is `algebraMap x`, hence so is `z = x/s` (as `z * algebraMap s = algebraMap x`
  with `algebraMap s` a unit).

Note the argument never needs `R` to be reduced or Noetherian. -/
@[dart_ring_theorem]
theorem T329 : P1 R ∧ P14 R → P118 R := by
  dsimp [P1, P14, P118]
  rintro ⟨hcomm, hvnr⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro p hp
  -- Every localization at a prime is a field.
  have hfield : IsField (Localization.AtPrime p) := by
    refine ⟨exists_pair_ne _, mul_comm, ?_⟩
    intro z hz
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    obtain ⟨y, hy⟩ := hvnr x
    have hxe : (x * y) * x = x := hy.symm
    have hxunit : IsUnit (algebraMap R (Localization.AtPrime p) x) := by
      by_cases hep : x * y ∈ p
      · exfalso
        have h1 : (1 : R) - x * y ∉ p := by
          intro hc
          exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p (by simpa using p.add_mem hc hep)
            isUnit_one)
        refine hz ?_
        refine IsLocalization.mk'_eq_zero_iff _ _ |>.mpr ⟨⟨1 - x * y, h1⟩, ?_⟩
        change (1 - x * y) * x = 0
        rw [sub_mul, one_mul, hxe, sub_self]
      · have hunit : IsUnit (algebraMap R (Localization.AtPrime p) (x * y)) :=
          IsLocalization.map_units (Localization.AtPrime p) (⟨x * y, hep⟩ : p.primeCompl)
        rw [map_mul] at hunit
        exact isUnit_of_mul_isUnit_left hunit
    have hmul : IsUnit (IsLocalization.mk' (Localization.AtPrime p) x s *
        algebraMap R (Localization.AtPrime p) s) := by
      rw [IsLocalization.mk'_spec]
      exact hxunit
    exact (isUnit_of_mul_isUnit_left hmul).exists_right_inv
  let _ := hfield.toField
  exact ⟨inferInstance, inferInstance⟩

end DartLean
