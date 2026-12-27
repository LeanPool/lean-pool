/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LinearGroupsZModN.Order
public import LeanPool.LinearGroupsZModN.Surjective
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The index of the principal congruence subgroup of level `N`

The principal congruence subgroup `Γₙ(N)` of `SL(n, ℤ)` is the kernel of reduction modulo `N`.
Since reduction is surjective (`map_intCast_surjective`), its index is the order of
`SL(n, ℤ/N)`:

  `[SL(n, ℤ) : Γₙ(N)] = |SL(n, ℤ/N)| = N ^ (n² - 1) ∏_{p ∣ N} ∏_{i = 2}^{n} (1 - p⁻ⁱ)`.

For `n = 2` the subgroup is Mathlib's `CongruenceSubgroup.Gamma N`, of index
`N³ ∏_{p ∣ N} (1 - p⁻²)`, the classical formula for the index of `Γ(N)`.

## Main results

* `index_principalCongruenceSubgroup`: `[SL(ι, ℤ) : Γ(N)] = |SL(ι, ℤ/N)|`.
* `index_principalCongruenceSubgroup_eq`: the closed form for `ι = Fin n`.
* `index_Gamma_eq`, `index_Gamma_mul_prod`: the case `n = 2`, for Mathlib's `Γ(N)`, in `ℚ` and
  cleared of denominators in `ℕ`.
-/

@[expose] public section

namespace LeanPool.LinearGroupsZModN

open Matrix

/-- The principal congruence subgroup of level `N` of `SL(ι, ℤ)`: the kernel of reduction
modulo `N`. -/
def principalCongruenceSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Subgroup (SpecialLinearGroup ι ℤ) :=
  (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod N))).ker

/-- **Index of the principal congruence subgroup:** `[SL(ι, ℤ) : Γ(N)] = |SL(ι, ℤ/N)|`. -/
theorem index_principalCongruenceSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    (principalCongruenceSubgroup ι N).index = Nat.card (SpecialLinearGroup ι (ZMod N)) := by
  rw [principalCongruenceSubgroup, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (map_intCast_surjective N ι), Subgroup.card_top]

/-- **Index of the principal congruence subgroup, closed form:**
`[SL(n, ℤ) : Γₙ(N)] = N ^ (n² - 1) ∏_{p ∣ N} ∏_{i = 2}^{n} (1 - p⁻ⁱ)` for `n ≥ 1`, `N ≥ 1`. -/
theorem index_principalCongruenceSubgroup_eq {n N : ℕ} [NeZero n] (hN : N ≠ 0) :
    ((principalCongruenceSubgroup (Fin n) N).index : ℚ) =
      (N : ℚ) ^ (n * n - 1) *
        ∏ p ∈ N.primeFactors, ∏ i ∈ Finset.Icc 2 n, (1 - ((p : ℚ) ^ i)⁻¹) := by
  rw [index_principalCongruenceSubgroup, card_SL_zmod hN]

/-- Mathlib's principal congruence subgroup `Γ(N)` of `SL(2, ℤ)` is the case `n = 2`. -/
theorem Gamma_eq_principalCongruenceSubgroup (N : ℕ) :
    CongruenceSubgroup.Gamma N = principalCongruenceSubgroup (Fin 2) N :=
  rfl

/-- **The index of `Γ(N)`:** `[SL(2, ℤ) : Γ(N)] = N³ ∏_{p ∣ N} (1 - p⁻²)` for `N ≥ 1`. -/
theorem index_Gamma_eq {N : ℕ} (hN : N ≠ 0) :
    ((CongruenceSubgroup.Gamma N).index : ℚ) =
      (N : ℚ) ^ 3 * ∏ p ∈ N.primeFactors, (1 - ((p : ℚ) ^ 2)⁻¹) := by
  rw [Gamma_eq_principalCongruenceSubgroup, index_principalCongruenceSubgroup,
    card_SL_two_zmod hN]

/-- **The index of `Γ(N)`, cleared of denominators:**
`[SL(2, ℤ) : Γ(N)] ∏_{p ∣ N} p² = N³ ∏_{p ∣ N} (p² - 1)` for `N ≥ 1`. -/
theorem index_Gamma_mul_prod {N : ℕ} (hN : N ≠ 0) :
    (CongruenceSubgroup.Gamma N).index * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rw [Gamma_eq_principalCongruenceSubgroup, index_principalCongruenceSubgroup,
    card_SL_two_zmod_mul_prod hN]

end LeanPool.LinearGroupsZModN
