/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Defs

/-!
# One coordinate of the product Bonami bound

For `a, b : [s] → R` in an `ℝ`-algebra `R` and `U ⊆ [s]`, `v_U = ∏_{j ∈ U} b_j ∏_{j ∉ U} a_j`
(`SoS.ProductBonami.mixProd`). Expanding `(a_j + z b_j)² = z² b_j² + 2 z a_j b_j + a_j²` over the
set `I` of factors taking `z² b_j²` and the set `S ⊆ Iᶜ` of factors taking `2 z a_j b_j`
(`SoS.ProductBonami.prod_add_mul_sq`),
`∏_j (a_j + z b_j)² = ∑_{I, S} 2^{|S|} z^{2|I| + |S|} v_I v_{I ∪ S}`.
Replacing `z^r` by a moment `μ r` gives the one-coordinate expectation
`M[∏_j (a_j + z b_j)²]` (`SoS.ProductBonami.oneExpect`).

The coefficients of the diagonal bound on `M[∏_j (a_j + z b_j)²]`: the weight of the square
`v_{I ∪ T}²` from a pair `(T, T')` splitting `S` (`SoS.ProductBonami.pairWt`), and the total
coefficient of `v_W²` for `|W| = k` (`SoS.ProductBonami.diagCoeff`), with its closed-form parts
`SoS.ProductBonami.evenSum`, `SoS.ProductBonami.oddSumLo`, and `SoS.ProductBonami.oddSumHi`.
-/

@[expose] public section

namespace SoS

namespace ProductBonami

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R] {s : ℕ}

/-- The product `v_U = ∏_{j ∈ U} b_j ∏_{j ∉ U} a_j`. -/
def mixProd (a b : Fin s → R) (U : Finset (Fin s)) : R := ∏ j, if j ∈ U then b j else a j

/-- The **one-coordinate expectation** `M[∏_j (a_j + z b_j)²]` for the moments `M[z^r] = μ r`:
`∑_{I, S ⊆ Iᶜ} 2^{|S|} μ (2|I| + |S|) v_I v_{I ∪ S}`. -/
noncomputable def oneExpect (μ : ℕ → ℝ) (a b : Fin s → R) : R :=
  ∑ I : Finset (Fin s), ∑ S ∈ Iᶜ.powerset,
    (2 ^ #S * μ (2 * #I + #S)) • (mixProd a b I * mixProd a b (I ∪ S))

omit [Algebra ℝ R] in
/-- `v_I v_{I ∪ S} = ∏_{j ∈ I} b_j² ∏_{j ∈ S} a_j b_j ∏_{j ∈ Iᶜ \ S} a_j²` for `S ⊆ Iᶜ`. -/
theorem mixProd_mul_mixProd_union (a b : Fin s → R) {I S : Finset (Fin s)} (hS : S ⊆ Iᶜ) :
    mixProd a b I * mixProd a b (I ∪ S) =
      (∏ j ∈ I, b j ^ 2) * ((∏ j ∈ S, a j * b j) * ∏ j ∈ Iᶜ \ S, a j ^ 2) := by
  rw [mixProd, mixProd, ← prod_mul_distrib, ← prod_ite_ite hS]
  refine prod_congr rfl fun j _ ↦ ?_
  by_cases hI : j ∈ I
  · simp [hI, sq]
  · by_cases hj : j ∈ S <;> simp [hI, hj, sq]

/-- **The expansion of `∏_j (a_j + z b_j)²`**: over the set `I` of factors taking `z² b_j²` and
the set `S ⊆ Iᶜ` of factors taking `2 z a_j b_j`,
`∏_j (a_j + z b_j)² = ∑_{I, S} 2^{|S|} z^{2|I| + |S|} v_I v_{I ∪ S}`. -/
theorem prod_add_mul_sq (a b : Fin s → R) (z : R) :
    ∏ j, (a j + z * b j) ^ 2 = ∑ I : Finset (Fin s), ∑ S ∈ Iᶜ.powerset,
      (2 ^ #S : ℝ) • (z ^ (2 * #I + #S) * (mixProd a b I * mixProd a b (I ∪ S))) := by
  have h1 : ∀ j, (a j + z * b j) ^ 2 = z ^ 2 * b j ^ 2 + (z * (2 * (a j * b j)) + a j ^ 2) :=
    fun j ↦ by ring
  simp_rw [h1, Fintype.prod_add, Finset.prod_add, mul_sum]
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun S hS ↦ ?_
  rw [mixProd_mul_mixProd_union a b (mem_powerset.1 hS), Algebra.smul_def, map_pow, map_ofNat,
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_const,
    pow_add, pow_mul]
  ring

/-- `ℝ`-algebra maps commute with the one-coordinate expectation. -/
theorem map_oneExpect {R' : Type*} [CommRing R'] [Algebra ℝ R'] (f : R →ₐ[ℝ] R') (μ : ℕ → ℝ)
    (a b : Fin s → R) :
    f (oneExpect μ a b) = oneExpect μ (fun j ↦ f (a j)) (fun j ↦ f (b j)) := by
  simp only [oneExpect, mixProd, map_sum, map_smul, map_mul, map_prod, apply_ite]

/-! ### The coefficients of the diagonal bound -/

/-- The weight `4^t Γ(2i + 2t) / (2 C(2t, t))` of each square of a pair `(T, T')` with
`|T| = |T'| = t` splitting `S`, for `|I| = i`. -/
noncomputable def evenWt (Γ : ℕ → ℝ) (i t : ℕ) : ℝ :=
  4 ^ t * Γ (2 * i + 2 * t) / (2 * (2 * t).choose t)

/-- The weight `4^t Γ(2i + 2t + 1) / C(2t + 1, t)` of a pair `(T, T')` with `|T| = t`,
`|T'| = t + 1` splitting `S`, for `|I| = i`, before the factor `η` or `η⁻¹`. -/
noncomputable def oddWt (Γ : ℕ → ℝ) (i t : ℕ) : ℝ :=
  4 ^ t * Γ (2 * i + 2 * t + 1) / (2 * t + 1).choose t

/-- The weight of the square `v_{I ∪ T}²` from a pair `(T, T')` with `|I| = i`, `|T| = t`,
`|T'| = t'`: `evenWt` for `t' = t`, `η oddWt` for `t' = t + 1`, and `0` otherwise. -/
noncomputable def slotWt (Γ : ℕ → ℝ) (η : ℝ) (i t t' : ℕ) : ℝ :=
  if t' = t then evenWt Γ i t else if t' = t + 1 then η * oddWt Γ i t else 0

/-- The total weight of `v_{I ∪ T}²` for `|I| = i`, `|T| = t`, `|S \ T| = t'`: from the pair
`(T, S \ T)` with factor `θ` and from the pair `(S \ T, T)` with factor `θ⁻¹`. -/
noncomputable def pairWt (Γ : ℕ → ℝ) (θ : ℝ) (i t t' : ℕ) : ℝ :=
  slotWt Γ θ i t t' + slotWt Γ θ⁻¹ i t' t

/-- The coefficient of `v_W²` for `|W| = k` in the diagonal bound:
`∑_{t ≤ k, t' ≤ s - k} C(k, t) C(s - k, t') pairWt (k - t) t t'`, counting `T ⊆ W` and
`T' ⊆ Wᶜ`. -/
noncomputable def diagCoeff (s : ℕ) (Γ : ℕ → ℝ) (θ : ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ range (k + 1), ∑ t' ∈ range (s - k + 1),
    ((k.choose t : ℝ) * (s - k).choose t') * pairWt Γ θ (k - t) t t'

/-- The even part `∑_t C(k, t) C(s - k, t) 4^t / C(2t, t)` of `diagCoeff`, equal to
`C(2s, 2k) / C(s, k)`. -/
noncomputable def evenSum (s k : ℕ) : ℝ :=
  ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (s - k).choose t * 4 ^ t / (2 * t).choose t

/-- The odd part `∑_t C(k, t) C(s - k, t + 1) 4^t / C(2t + 1, t)` of `diagCoeff` from the pairs
with `r = 2k + 1`. -/
noncomputable def oddSumLo (s k : ℕ) : ℝ :=
  ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (s - k).choose (t + 1) * 4 ^ t / (2 * t + 1).choose t

/-- The odd part `∑_{t < k} C(k, t + 1) C(s - k, t) 4^t / C(2t + 1, t)` of `diagCoeff` from the
pairs with `r = 2k - 1`. -/
noncomputable def oddSumHi (s k : ℕ) : ℝ :=
  ∑ t ∈ range k, (k.choose (t + 1) : ℝ) * (s - k).choose t * 4 ^ t / (2 * t + 1).choose t

end ProductBonami

end SoS
