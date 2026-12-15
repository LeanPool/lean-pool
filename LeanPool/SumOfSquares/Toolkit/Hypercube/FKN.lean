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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Blocks
public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Cancel
public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Tail
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Influence

/-!
# The FKN theorem

For a function `f` with values `±1` on the hypercube `ι → Bool` (the equalities `f(x)² = 1`,
`SoS.cubeSystem`) with Fourier coefficients `f̂(S)` (`SoS.Cube.coeff`):

* **FKN** (`SoS.Derives.fkn_const`): `f̂(∅)⁴ + ∑ᵢ f̂(i)⁴ ≥ 1 - 4 (1 - f̂(∅)² - ∑ᵢ f̂(i)²)`, the
  classical form, for the weight `W^{≤1} = f̂(∅)² + ∑ᵢ f̂(i)²` of the levels `0` and `1`, in degree
  `4` and size `64 · 8^{n+1}`, `n = |ι|`, from sums of squares and the equalities alone (`q = 0`).
* **Without the constant term** (`SoS.Derives.fkn`): `∑ᵢ f̂(i)⁴ ≥ 1 - 4 (1 - ∑ᵢ f̂(i)²)`, in
  degree `4` and size `64 · 8^n`, with `q = 0`.

The two are equivalent. The first is the second for the function `F(x₀, x) = x₀ f(x₀ x)` on one
more coordinate `x₀`, also with values `±1`, which has `F̂(∅) = 0`, `F̂({x₀}) = f̂(∅)`, and
`F̂({i}) = f̂(i)`: its truth table is a linear substitution of that of `f`, of degree `1` and
`‖·‖₁ = 1` (`SoS.Derives.subst`). The second follows from the first since `f̂(∅)² ≤ 1`.

**Proof** of the second. Write `E` for the average over the cube, `aᵢ = f̂(i)`,
`ℓ(x) = ∑ᵢ aᵢ χᵢ(x)`, `g = f - ℓ`, `s = ∑ᵢ aᵢ²`, `h = E g²`, and `M = E f² = s + h`. The
certificate is

  `∑ᵢ aᵢ⁴ - 1 + 4 (1 - s) = Q + 2 (M - 1)² - E[(ℓ² + 5h + 1)(f² - 1)]`,

with the quartic `Q = 2K + s h + E[ℓ² g²] + 2 E[ℓ³ g] + 3 h²`, `K = ∑_{i<j} aᵢ² aⱼ²`
(`SoS.Cube.FKN.Q`), and a multiplier of degree `2`. The identity is checked with Plancherel:
the Fourier coefficients of `ℓ f` are `∑ᵢ aᵢ f̂(S ∆ i)`, so
`E[ℓ² f²] = E ℓ⁴ + 2 E[ℓ³ g] + E[ℓ² g²]`, and `Q = ∑ᵢ aᵢ⁴ - 5 s M + 3 M² + E[ℓ² f²]`. The quartic
`Q` is a sum of squares for arbitrary Fourier coefficients: Gram blocks indexed by the sets
`S ⊆ ι`, with completed squares, leave a residual quartic in the coefficients of `g`, which is a
sum of squares by Cauchy–Schwarz.

**Optimality.** No degree-`4` proof has a smaller constant: on three coordinates, a degree-`4`
pseudo-expectation over the functions `f = a x₁ + b x₂ + c x₃ + d x₁ x₂ x₃` satisfies the
equalities and violates the inequality for every constant below `4` (not formalized).

## References

* [R.-D. Buhai, D. Mazzali, and W. Wrzos-Kaminska, *Efficient recovery of latent coordinate
  structure from sparse observations of the hypercube*][BMW26]
-/

@[expose] public section

namespace SoS

open Finset MvPolynomial

namespace Cube

namespace FKN

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Counting -/

omit [Fintype ι] in
private theorem card_symmDiff_singleton (S : Finset ι) (i : ι) :
    (symmDiff S {i}).card = if i ∈ S then S.card - 1 else S.card + 1 := by
  split_ifs with hi
  · rw [symmDiff_singleton_of_mem hi, card_erase_of_mem hi]
  · rw [symmDiff_singleton_of_notMem hi, card_insert_of_notMem hi]

/-- **Double counting**: the pairs `(S, k)` with `|S| = m` and `k ∉ S` are the pairs `(T, k)`
with `|T| = m + 1` and `k ∈ T`, by `T = S ∪ {k}`. -/
private theorem sum_sum_insert {β : Type*} [AddCommMonoid β] (m : ℕ) (F : Finset ι → β) :
    ∑ S with S.card = m, ∑ k ∈ Sᶜ, F (insert k S) =
      (m + 1) • ∑ T with T.card = m + 1, F T := by
  rw [univ_filter_card_eq, univ_filter_card_eq, smul_sum]
  simp_rw [compl_eq_univ_sdiff]
  rw [← sum_powersetCard_succ_sum univ m fun T _ ↦ F T]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [sum_const, (mem_powersetCard.1 hT).2]

/-! ### The combinatorics of the quartic -/

omit [DecidableEq ι] in
/-- `h = M - s`, for `M = ∑_S z_S²`. -/
private theorem h_eq (z : Finset ι → MvPolynomial σ ℝ) : h z = ∑ S, z S ^ 2 - s z := by
  have e : ∀ T, b z T ^ 2 = z T ^ 2 - if T.card = 1 then z T ^ 2 else 0 := by
    intro T
    unfold b
    split_ifs <;> ring
  rw [h, Finset.sum_congr rfl fun T _ ↦ e T, Finset.sum_sub_distrib, ← Finset.sum_filter,
    univ_filter_card_eq, sum_powersetCard_one]
  rfl

omit [DecidableEq ι] in
/-- `2K = s² - ∑ᵢ aᵢ⁴`. -/
private theorem two_mul_K (z : Finset ι → MvPolynomial σ ℝ) :
    2 * K z = s z ^ 2 - ∑ i, a z i ^ 4 := by
  classical
  have e1 : ∀ i, ∑ j, a z i ^ 2 * a z j ^ 2 =
      a z i ^ 4 + ∑ j ∈ ({i} : Finset ι)ᶜ, p z (insert j {i}) ^ 2 := by
    intro i
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ∉ ({i} : Finset ι) := Finset.mem_compl.1 hj
      rw [p, Finset.prod_insert hji, Finset.prod_singleton]
      ring
  have e2 : s z ^ 2 - ∑ i, a z i ^ 4 =
      ∑ S with S.card = 1, ∑ j ∈ Sᶜ, p z (insert j S) ^ 2 := by
    rw [univ_filter_card_eq, sum_powersetCard_one, s, sq, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e1]
    ring
  rw [e2, sum_sum_insert 1 fun T ↦ p z T ^ 2, K]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  norm_num

/-- `∑ᵢ X_{∅,i} = 0`. -/
private theorem sum_xm_empty (z : Finset ι → MvPolynomial σ ℝ) : ∑ i, xm z ∅ i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    simp [xm, b, symmDiff_singleton_of_notMem (Finset.notMem_empty i)]

/-- For a pair `S`, `p_S ∑ᵢ X_{S,i} = ∑_{k ∉ S} p_{S ∪ k} b_{S ∪ k}`. -/
private theorem p_mul_sum_xm {z : Finset ι → MvPolynomial σ ℝ} {S : Finset ι}
    (hS : S.card = 2) :
    p z S * ∑ i, xm z S i = ∑ k ∈ Sᶜ, p z (insert k S) * b z (insert k S) := by
  rw [← Finset.sum_add_sum_compl S, mul_add, Finset.mul_sum, Finset.mul_sum]
  have e1 : ∑ i ∈ S, p z S * xm z S i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hc : (S.erase i).card = 1 := by rw [card_erase_of_mem hi, hS]
    simp [xm, b, symmDiff_singleton_of_mem hi, hc]
  rw [e1, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkS : k ∉ S := Finset.mem_compl.1 hk
  rw [xm, symmDiff_singleton_of_notMem hkS, p, p, Finset.prod_insert hkS]
  ring

private theorem sum_p_mul_sum_xm (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ S with S.card = 2, p z S * ∑ i, xm z S i = 3 * E3 z := by
  rw [Finset.sum_congr rfl fun S hS ↦ p_mul_sum_xm (Finset.mem_filter.1 hS).2,
    sum_sum_insert 2 fun T ↦ p z T * b z T, E3]
  simp only [nsmul_eq_mul]
  norm_num

/-- The Fourier coefficients of `ℓ²`: `s` at `∅` and `2 aᵢ aⱼ` at `{i, j}`. -/
private noncomputable def yy (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) :
    MvPolynomial σ ℝ :=
  (if S = ∅ then s z else 0) + if S.card = 2 then 2 * p z S else 0

/-- The terms of `∑ᵢ aᵢ z_{S ∆ i}` at the singletons `S ∆ i` add up to `yy_S`. -/
private theorem sum_a_mul_single (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) :
    ∑ i, a z i * (if (symmDiff S {i}).card = 1 then z (symmDiff S {i}) else 0) = yy z S := by
  unfold yy
  by_cases h0 : S = ∅
  · subst h0
    simp [s, a, sq, symmDiff_singleton_of_notMem (Finset.notMem_empty _)]
  by_cases h2 : S.card = 2
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h2
    rw [← Finset.sum_add_sum_compl {u, v}]
    have e1 : ∑ i ∈ ({u, v} : Finset ι)ᶜ,
        a z i * (if (symmDiff ({u, v} : Finset ι) {i}).card = 1 then
          z (symmDiff ({u, v} : Finset ι) {i}) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi' : i ∉ ({u, v} : Finset ι) := Finset.mem_compl.1 hi
        rw [card_symmDiff_singleton]
        simp [hi', h2]
    have eu : ({u, v} : Finset ι).erase u = {v} := by
      rw [Finset.erase_insert (by simpa using huv)]
    have ev : ({u, v} : Finset ι).erase v = {u} := by
      rw [Finset.erase_insert_of_ne huv, Finset.erase_singleton, insert_empty_eq]
    rw [e1, add_zero, Finset.sum_pair huv,
      symmDiff_singleton_of_mem (by simp : u ∈ ({u, v} : Finset ι)),
      symmDiff_singleton_of_mem (by simp : v ∈ ({u, v} : Finset ι)), eu, ev]
    simp only [Finset.card_singleton, ↓reduceIte, h0, h2, p, Finset.prod_pair huv, a]
    ring
  · simp only [h0, h2, ↓reduceIte, add_zero]
    have hc : S.card ≠ 0 := fun hc ↦ h0 (Finset.card_eq_zero.1 hc)
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [card_symmDiff_singleton]
    split_ifs with h3 h4 h4
    · omega
    · simp
    · omega
    · simp

/-- The Fourier coefficient `∑ᵢ aᵢ z_{S ∆ i}` of `ℓ f` is `yy_S + ∑ᵢ X_{S,i}`. -/
private theorem sum_a_mul (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) :
    ∑ i, a z i * z (symmDiff S {i}) = yy z S + ∑ i, xm z S i := by
  rw [← sum_a_mul_single, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [xm, ← mul_add]
  congr 1
  unfold b
  split_ifs <;> simp

private theorem sum_yy_sq (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ S, yy z S ^ 2 = s z ^ 2 + 4 * K z := by
  have e : ∀ S : Finset ι, yy z S ^ 2 =
      (if S = ∅ then s z ^ 2 else 0) + if S.card = 2 then 4 * p z S ^ 2 else 0 := by
    intro S
    unfold yy
    by_cases h0 : S = ∅
    · subst h0
      simp
    · by_cases h2 : S.card = 2
      · simp only [h0, h2, ↓reduceIte, zero_add]
        ring
      · simp [h0, h2]
  rw [Finset.sum_congr rfl fun S _ ↦ e S, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter, K, Finset.mul_sum]
  simp only [Finset.mem_univ, ↓reduceIte]

private theorem sum_yy_mul (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ S, yy z S * ∑ i, xm z S i = 6 * E3 z := by
  have e : ∀ S : Finset ι, yy z S * ∑ i, xm z S i =
      (if S = ∅ then s z * ∑ i, xm z S i else 0) +
        if S.card = 2 then 2 * (p z S * ∑ i, xm z S i) else 0 := by
    intro S
    unfold yy
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun S _ ↦ e S, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter, ← Finset.mul_sum, sum_p_mul_sum_xm]
  simp only [Finset.mem_univ, ↓reduceIte, sum_xm_empty]
  ring

/-- `∑_S (∑ᵢ aᵢ z_{S ∆ i})² = s² + 4K + 12 E3 + ∑_S (∑ᵢ X_{S,i})²`. -/
private theorem sum_sum_a_mul_sq (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ S, (∑ i, a z i * z (symmDiff S {i})) ^ 2 =
      s z ^ 2 + 4 * K z + 12 * E3 z + ∑ S, (∑ i, xm z S i) ^ 2 := by
  have e : ∀ S : Finset ι, (∑ i, a z i * z (symmDiff S {i})) ^ 2 =
      yy z S ^ 2 + 2 * (yy z S * ∑ i, xm z S i) + (∑ i, xm z S i) ^ 2 := by
    intro S
    rw [sum_a_mul]
    ring
  rw [Finset.sum_congr rfl fun S _ ↦ e S, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_yy_sq, sum_yy_mul]
  ring

/-! ### Fourier identities -/

/-- Orthogonality of characters, as constant polynomials. -/
private theorem sum_C_chi_mul_C_chi (S T : Finset ι) :
    ∑ x : ι → Bool, (C (chi S x) * C (chi T x) : MvPolynomial σ ℝ) =
      if S = T then C (2 ^ Fintype.card ι) else 0 := by
  have e := congrArg (C : ℝ → MvPolynomial σ ℝ) (sum_chi_mul_chi S T)
  rw [map_sum] at e
  simp_rw [C_mul] at e
  rw [e]
  split_ifs <;> simp

/-- **Plancherel** for functions given by their Fourier coefficients. -/
private theorem sum_series_mul_series (w u : Finset ι → MvPolynomial σ ℝ) :
    ∑ x : ι → Bool, (∑ S, w S * C (chi S x)) * (∑ T, u T * C (chi T x)) =
      C (2 ^ Fintype.card ι) * ∑ S, w S * u S := by
  calc _ = ∑ S, ∑ T, w S * u T *
        ∑ x : ι → Bool, (C (chi S x) * C (chi T x) : MvPolynomial σ ℝ) := by
        simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
        simp only [sum_C_chi_mul_C_chi, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- **Multiplying by a linear function** `∑ᵢ cᵢ χᵢ` shifts the Fourier coefficients:
`(∑ᵢ cᵢ χᵢ) (∑_T w_T χ_T) = ∑_S (∑ᵢ cᵢ w_{S ∆ i}) χ_S`. -/
private theorem lin_mul_series (c : ι → MvPolynomial σ ℝ) (w : Finset ι → MvPolynomial σ ℝ)
    (x : ι → Bool) :
    (∑ i, c i * C (chi {i} x)) * (∑ T, w T * C (chi T x)) =
      ∑ S, (∑ i, c i * w (symmDiff S {i})) * C (chi S x) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (Finset ι)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : Finset ι ≃ Finset ι :=
    ⟨fun S ↦ symmDiff S {i}, fun S ↦ symmDiff S {i},
      fun S ↦ symmDiff_symmDiff_cancel_right {i} S,
      fun S ↦ symmDiff_symmDiff_cancel_right {i} S⟩
  refine Fintype.sum_equiv e _ _ fun T ↦ ?_
  simp only [e, Equiv.coe_fn_mk, symmDiff_symmDiff_cancel_right]
  rw [symmDiff_comm, ← chi_mul_chi, C_mul]
  ring

/-- The linear part `ℓ(x) = ∑ᵢ aᵢ χᵢ(x)`. -/
private noncomputable def lin (z : Finset ι → MvPolynomial σ ℝ) (x : ι → Bool) : MvPolynomial σ ℝ :=
  ∑ i, a z i * C (chi {i} x)

omit [DecidableEq ι] in
private theorem lin_eq (z : Finset ι → MvPolynomial σ ℝ) (x : ι → Bool) :
    lin z x = ∑ S, (if S.card = 1 then z S else 0) * C (chi S x) := by
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, univ_filter_card_eq, sum_powersetCard_one]
  rfl

omit [DecidableEq ι] in
private theorem inv_mul_two_pow :
    (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * C (2 ^ Fintype.card ι) : MvPolynomial σ ℝ) = 1 := by
  rw [← C_mul, inv_mul_cancel₀ (by positivity), C_1]

/-- `E[f²] = ∑_S z_S²` (Parseval). -/
private theorem expect_sq (z : Finset ι → MvPolynomial σ ℝ) :
    C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, (∑ S, z S * C (chi S x)) ^ 2 =
      ∑ S, z S ^ 2 := by
  simp_rw [sq, sum_series_mul_series]
  rw [← mul_assoc, inv_mul_two_pow, one_mul]

/-- `E[ℓ²] = s`. -/
private theorem expect_lin_sq (z : Finset ι → MvPolynomial σ ℝ) :
    C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, lin z x ^ 2 = s z := by
  simp_rw [lin_eq, sq, sum_series_mul_series]
  rw [← mul_assoc, inv_mul_two_pow, one_mul]
  have e : ∀ S : Finset ι, (if S.card = 1 then z S else 0) * (if S.card = 1 then z S else 0) =
      if S.card = 1 then z S ^ 2 else 0 := by
    intro S
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun S _ ↦ e S, ← Finset.sum_filter, univ_filter_card_eq,
    sum_powersetCard_one]
  rfl

/-- `E[ℓ² f²] = E[(ℓ f)²] = ∑_S (∑ᵢ aᵢ z_{S ∆ i})²`. -/
private theorem expect_lin_sq_mul_sq (z : Finset ι → MvPolynomial σ ℝ) :
    C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
        ∑ x : ι → Bool, lin z x ^ 2 * (∑ S, z S * C (chi S x)) ^ 2 =
      ∑ S, (∑ i, a z i * z (symmDiff S {i})) ^ 2 := by
  have e : ∀ x : ι → Bool, lin z x ^ 2 * (∑ S, z S * C (chi S x)) ^ 2 =
      (∑ S, (∑ i, a z i * z (symmDiff S {i})) * C (chi S x)) *
        (∑ S, (∑ i, a z i * z (symmDiff S {i})) * C (chi S x)) := by
    intro x
    rw [lin, ← lin_mul_series]
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ e x, sum_series_mul_series, ← mul_assoc, inv_mul_two_pow,
    one_mul]
  simp_rw [sq]

/-! ### The certificate -/

/-- **The certificate**: for a function `F` with Fourier coefficients `z`,
`∑ᵢ aᵢ⁴ - (1 - 4 (1 - s)) = Q + 2 (M - 1)² - E[(ℓ² + 5h + 1)(F² - 1)]`, `M = ∑_S z_S²`. -/
private theorem key_identity (z : Finset ι → MvPolynomial σ ℝ)
    (F : (ι → Bool) → MvPolynomial σ ℝ) (hF : ∀ x, F x = ∑ S, z S * C (chi S x)) :
    ∑ i, z {i} ^ 4 - (1 - C 4 * (1 - ∑ i, z {i} ^ 2)) =
      Q z + C 2 * (∑ S, z S ^ 2 - 1) ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, (lin z x ^ 2 + C 5 * h z + 1) * (F x ^ 2 - 1) := by
  have hI : ∑ x, (lin z x ^ 2 + C 5 * h z + 1) * (F x ^ 2 - 1) =
      ∑ x, lin z x ^ 2 * (∑ S, z S * C (chi S x)) ^ 2 - ∑ x, lin z x ^ 2 +
        (C 5 * h z + 1) * (∑ x, (∑ S, z S * C (chi S x)) ^ 2 - ∑ _x : ι → Bool, 1) := by
    simp only [hF, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h1 : C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ _x : ι → Bool, (1 : MvPolynomial σ ℝ) = 1 := by
    have e : ((2 ^ Fintype.card ι : ℕ) : MvPolynomial σ ℝ) = C (2 ^ Fintype.card ι) := by
      rw [← map_natCast C, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      mul_one, e, inv_mul_two_pow]
  have hs : s z = ∑ i, z {i} ^ 2 := rfl
  have ht : ∑ i, a z i ^ 4 = ∑ i, z {i} ^ 4 := rfl
  have hW := sum_sum_a_mul_sq z
  have hEW := expect_lin_sq_mul_sq z
  have hEs := expect_lin_sq z
  have hEM := expect_sq z
  have hK := two_mul_K z
  have hh := h_eq z
  have h2 : (C 2 : MvPolynomial σ ℝ) = 2 := map_ofNat C 2
  have h4 : (C 4 : MvPolynomial σ ℝ) = 4 := map_ofNat C 4
  have h5 : (C 5 : MvPolynomial σ ℝ) = 5 := map_ofNat C 5
  rw [hI, h2, h4, h5, Q, hh, ← hs, ← ht]
  linear_combination hEW - hEs + (5 * (∑ S, z S ^ 2 - s z) + 1) * hEM -
    (5 * (∑ S, z S ^ 2 - s z) + 1) * h1 + hW + hK

/-! ### Degrees and norms -/

private theorem coeffNorm1_C_mul_le_of_le {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ} {u : ℝ}
    (hp : coeffNorm1 p ≤ u) : coeffNorm1 (C c * p) ≤ c * u := by
  rw [coeffNorm1_C_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hp hc

omit [DecidableEq ι] in
private theorem card_univ_le : ((univ : Finset ι).card : ℝ) ≤ 2 ^ Fintype.card ι := by
  rw [Finset.card_univ]
  exact_mod_cast Nat.lt_two_pow_self.le

omit [DecidableEq ι] in
private theorem card_sets_le (P : Finset ι → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) ≤ 2 ^ Fintype.card ι := by
  have e : ((univ : Finset (Finset ι)).card : ℝ) = 2 ^ Fintype.card ι := by simp
  rw [← e]
  exact_mod_cast Finset.card_filter_le _ _

section Quartic

variable {z : Finset ι → MvPolynomial σ ℝ} (hz : ∀ S, coeffNorm1 (z S) ≤ 1)
  (hd : ∀ S, (z S).totalDegree ≤ 1)

include hz in
omit [Fintype ι] [DecidableEq ι] in
private theorem nm_b (T : Finset ι) : coeffNorm1 (b z T) ≤ 1 := by
  unfold b
  split_ifs
  · simp [coeffNorm1_zero]
  · exact hz T

include hd in
omit [Fintype ι] [DecidableEq ι] in
private theorem deg_b (T : Finset ι) : (b z T).totalDegree ≤ 1 := by
  unfold b
  split_ifs
  · simp
  · exact hd T

include hz in
omit [Fintype ι] [DecidableEq ι] in
private theorem nm_p (S : Finset ι) : coeffNorm1 (p z S) ≤ 1 :=
  (coeffNorm1_prod_le _ _).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ coeffNorm1_nonneg _) fun i _ ↦ hz {i})

include hd in
omit [Fintype ι] [DecidableEq ι] in
private theorem deg_p (S : Finset ι) : (p z S).totalDegree ≤ S.card :=
  (totalDegree_prod_le_of_le S fun i _ ↦ hd {i}).trans_eq (mul_one _)

include hz in
omit [DecidableEq ι] in
private theorem nm_s : coeffNorm1 (s z) ≤ 2 ^ Fintype.card ι :=
  (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun i _ ↦
    (coeffNorm1_pow_le_of_le (hz {i}) 2).trans (by norm_num)).trans (by
    rw [mul_one]
    exact card_univ_le)

include hd in
omit [DecidableEq ι] in
private theorem deg_s : (s z).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun i _ ↦ totalDegree_pow_le_of_le 2 (hd {i})

include hz in
omit [DecidableEq ι] in
private theorem nm_h : coeffNorm1 (h z) ≤ 2 ^ Fintype.card ι :=
  (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun T _ ↦
    (coeffNorm1_pow_le_of_le (nm_b hz T) 2).trans (by norm_num)).trans (by
    rw [mul_one]
    simp)

include hd in
omit [DecidableEq ι] in
private theorem deg_h : (h z).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun T _ ↦ totalDegree_pow_le_of_le 2 (deg_b hd T)

include hz in
omit [DecidableEq ι] in
private theorem nm_K : coeffNorm1 (K z) ≤ 2 ^ Fintype.card ι :=
  (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦
    (coeffNorm1_pow_le_of_le (nm_p hz S) 2).trans (by norm_num)).trans (by
    rw [mul_one]
    exact card_sets_le _)

include hd in
omit [DecidableEq ι] in
private theorem deg_K : (K z).totalDegree ≤ 4 :=
  totalDegree_finsetSum_le fun S hS ↦ by
    have := totalDegree_pow_le_of_le 2 (deg_p hd S)
    rw [(Finset.mem_filter.1 hS).2] at this
    exact this

include hz in
private theorem nm_X (S : Finset ι) :
    coeffNorm1 (∑ i, xm z S i) ≤ 2 ^ Fintype.card ι :=
  (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun i _ ↦
    (coeffNorm1_mul_le_of_le (hz {i}) (nm_b hz _)).trans (by norm_num)).trans (by
    rw [mul_one]
    exact card_univ_le)

include hd in
private theorem deg_X (S : Finset ι) : (∑ i, xm z S i).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun i _ ↦ totalDegree_mul_le_of_le (hd {i}) (deg_b hd _)

include hz in
omit [DecidableEq ι] in
private theorem nm_E3 : coeffNorm1 (E3 z) ≤ 2 ^ Fintype.card ι :=
  (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun T _ ↦
    (coeffNorm1_mul_le_of_le (nm_p hz T) (nm_b hz T)).trans (by norm_num)).trans (by
    rw [mul_one]
    exact card_sets_le _)

include hd in
omit [DecidableEq ι] in
private theorem deg_E3 : (E3 z).totalDegree ≤ 4 :=
  totalDegree_finsetSum_le fun T hT ↦ by
    have := totalDegree_mul_le_of_le (deg_p hd T) (deg_b hd T)
    rw [(Finset.mem_filter.1 hT).2] at this
    exact this

private theorem Q_eq_C (z : Finset ι → MvPolynomial σ ℝ) :
    Q z = C 2 * K z + s z * h z + ∑ S, (∑ i, xm z S i) ^ 2 + C 12 * E3 z + C 3 * h z ^ 2 := by
  simp only [Q, map_ofNat]

include hd in
private theorem deg_Q : (Q z).totalDegree ≤ 4 := by
  rw [Q_eq_C]
  refine (totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le
    (totalDegree_add_le_of_le ((totalDegree_C_mul_le _ _).trans (deg_K hd))
      (totalDegree_mul_le_of_le (deg_s hd) (deg_h hd)))
    (totalDegree_finsetSum_le fun S _ ↦ totalDegree_pow_le_of_le 2 (deg_X hd S)))
    ((totalDegree_C_mul_le _ _).trans (deg_E3 hd)))
    ((totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le 2 (deg_h hd)))).trans ?_
  norm_num

include hz in
/-- `‖Q‖₁ ≤ 19 · 8^n`. -/
private theorem nm_Q : coeffNorm1 (Q z) ≤ 19 * (2 ^ Fintype.card ι) ^ 3 := by
  rw [Q_eq_C]
  have hX : coeffNorm1 (∑ S, (∑ i, xm z S i) ^ 2) ≤
      ((univ : Finset (Finset ι)).card : ℝ) * (2 ^ Fintype.card ι) ^ 2 :=
    coeffNorm1_sum_le_card_mul _ _ fun S _ ↦ coeffNorm1_pow_le_of_le (nm_X hz S) 2
  refine (coeffNorm1_add_le_of_le (coeffNorm1_add_le_of_le (coeffNorm1_add_le_of_le
    (coeffNorm1_add_le_of_le (coeffNorm1_C_mul_le_of_le (by norm_num) (nm_K hz))
      (coeffNorm1_mul_le_of_le (nm_s hz) (nm_h hz))) hX)
    (coeffNorm1_C_mul_le_of_le (by norm_num) (nm_E3 hz)))
    (coeffNorm1_C_mul_le_of_le (by norm_num) (coeffNorm1_pow_le_of_le (nm_h hz) 2))).trans ?_
  have e : ((univ : Finset (Finset ι)).card : ℝ) = 2 ^ Fintype.card ι := by simp
  rw [e]
  have h1 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  set t : ℝ := 2 ^ Fintype.card ι
  have h2 : t ≤ t ^ 3 := le_self_pow₀ h1 (by norm_num)
  have h3 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  linarith

end Quartic

/-! ### The proof -/

/-- The FKN quartic `Q` is a sum of squares, for arbitrary Fourier coefficients:
`Q - R` and `R` are (`SoS.Cube.FKN.isSumSq_Q_sub_R`, `SoS.Cube.FKN.isSumSq_R`). -/
theorem isSumSq_Q (z : Finset ι → MvPolynomial σ ℝ) : IsSumSq (Q z) := by
  have h := (isSumSq_Q_sub_R z).add (isSumSq_R z)
  rwa [sub_add_cancel] at h

/-- The square `2 (M - 1)²`. -/
private theorem d_sq : Derives (cubeSystem (ι → Bool)) 4 0
    (8 * (2 ^ Fintype.card ι) ^ 2) (C 2 * (∑ S, coeff S ^ 2 - 1) ^ 2) := by
  have hM : coeffNorm1 (∑ S : Finset ι, coeff S ^ 2) ≤ 2 ^ Fintype.card ι :=
    (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦
      (coeffNorm1_pow_le_of_le (coeffNorm1_coeff_le S) 2).trans (by norm_num)).trans (by simp)
  refine Derives.of_isSumSq _ (isSumSq_C_mul (by norm_num) (IsSumSq.sq _))
    ((totalDegree_C_mul_le _ _).trans ((totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le
      (totalDegree_finsetSum_le fun S _ ↦ totalDegree_pow_le_of_le 2 (totalDegree_coeff_le S))
      totalDegree_one.le)).trans (by norm_num))) ?_
  refine (coeffNorm1_C_mul_le_of_le (by norm_num)
    (coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le hM coeffNorm1_one.le) 2)).trans ?_
  have h1 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  nlinarith

/-- The multiple `E[(ℓ² + 5h + 1)(f² - 1)]` of the equalities. -/
private theorem d_ideal : DerivesEq (cubeSystem (ι → Bool)) 4
    (14 * (2 ^ Fintype.card ι) ^ 2)
    (C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
      ∑ x, (lin coeff x ^ 2 + C 5 * h coeff + 1) * (X x ^ 2 - 1)) := by
  have h1 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  have hl : ∀ x : ι → Bool, coeffNorm1 (lin (coeff : Finset ι → _) x) ≤ 2 ^ Fintype.card ι :=
    fun x ↦ (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun i _ ↦
      (coeffNorm1_mul_le_of_le (coeffNorm1_coeff_le {i}) (coeffNorm1_C _).le).trans
      (by rw [abs_chi, mul_one])).trans (by rw [mul_one]; exact card_univ_le)
  have hm : ∀ x : ι → Bool,
      coeffNorm1 (lin coeff x ^ 2 + C 5 * h coeff + 1) ≤ 7 * (2 ^ Fintype.card ι) ^ 2 := by
    intro x
    refine (coeffNorm1_add_le_of_le (coeffNorm1_add_le_of_le (coeffNorm1_pow_le_of_le (hl x) 2)
      (coeffNorm1_C_mul_le_of_le (by norm_num) (nm_h coeffNorm1_coeff_le)))
      coeffNorm1_one.le).trans ?_
    nlinarith
  have hdm : ∀ x : ι → Bool, (lin coeff x ^ 2 + C 5 * h coeff + 1).totalDegree ≤ 2 := by
    intro x
    unfold lin
    refine (totalDegree_add_le_of_le (totalDegree_add_le_of_le
      (totalDegree_pow_le_of_le 2 (m := 1) (totalDegree_finsetSum_le fun i _ ↦ ?_))
      ((totalDegree_C_mul_le _ _).trans (deg_h totalDegree_coeff_le))) totalDegree_one.le).trans
      (by norm_num)
    rw [a, mul_comm]
    exact (totalDegree_C_mul_le _ _).trans (totalDegree_coeff_le {i})
  have hx : ∀ x ∈ (univ : Finset (ι → Bool)),
      DerivesEq (cubeSystem (ι → Bool)) 4 (14 * (2 ^ Fintype.card ι) ^ 2)
        ((lin coeff x ^ 2 + C 5 * h coeff + 1) * (X x ^ 2 - 1)) := by
    intro x _
    refine ((DerivesEq.of_mem (X_sq_sub_one_mem_cubeSystem x)
      (totalDegree_X_sq_sub_one_le x)).mul_left _).mono ?_ ?_
    · have := hdm x
      omega
    · have := mul_le_mul (hm x) (coeffNorm1_X_sq_sub_one_le x) (coeffNorm1_nonneg _)
        (by positivity)
      linarith
  refine ((DerivesEq.sum univ hx).C_mul _).mono_size (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    abs_of_pos (by positivity)]
  push_cast
  field_simp


end FKN

end Cube

open Cube Cube.FKN in
/-- **The FKN theorem**: the equalities `f(x)² = 1` prove
`∑ᵢ f̂(i)⁴ ≥ 1 - 4 (1 - ∑ᵢ f̂(i)²)` in degree `4` and size `64 · 8^n`, `n = |ι|`, with no
hypotheses in any term of the proof.

Extends [BMW26, Theorem 2.15] (a degree-`4` SoS proof of the sums over `|S| = 1`, with a constant
`O(1)`): the constant `4`. -/
theorem Derives.fkn {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Derives (cubeSystem (ι → Bool)) 4 0 (64 * 8 ^ Fintype.card ι)
      (∑ i, Cube.coeff {i} ^ 4 - (1 - C 4 * (1 - ∑ i, Cube.coeff {i} ^ 2))) := by
  have dQ : Derives (cubeSystem (ι → Bool)) 4 0 (19 * (2 ^ Fintype.card ι) ^ 3)
      (Q coeff) :=
    Derives.of_isSumSq _ (isSumSq_Q _) (deg_Q totalDegree_coeff_le) (nm_Q coeffNorm1_coeff_le)
  have hk := key_identity (coeff : Finset ι → MvPolynomial (ι → Bool) ℝ) X X_eq_sum_coeff
  refine (((dQ.add d_sq).add (d_ideal.neg.derives (q := 0))).congr
    (hk.trans (sub_eq_add_neg _ _)).symm).mono_size ?_
  have h8 : (8 : ℝ) ^ Fintype.card ι = (2 ^ Fintype.card ι) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h8]
  have h1 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  set t : ℝ := 2 ^ Fintype.card ι
  have h3 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

namespace Cube.FKNConst

variable {ι : Type*}

/-- The points `v` of the cube on `Option ι` as pairs of a bit `b = v none` and a point `y` of the
cube on `ι`, `v (some i) = yᵢ xor b`. -/
private def pt : Bool × (ι → Bool) ≃ (Option ι → Bool) where
  toFun p o := o.elim p.1 fun i ↦ xor (p.2 i) p.1
  invFun v := (v none, fun i ↦ xor (v (some i)) (v none))
  left_inv p := by
    obtain ⟨b, y⟩ := p
    simp
  right_inv v := by
    funext o
    cases o <;> simp

private theorem pt_none (p : Bool × (ι → Bool)) : pt p none = p.1 := rfl

private theorem pt_some (p : Bool × (ι → Bool)) (i : ι) : pt p (some i) = xor (p.2 i) p.1 := rfl

/-- The truth table of `F(x₀, x) = x₀ f(x₀ x)`:
`F(v) = (-1)^{v none} f(i ↦ v (some i) xor v none)`. -/
private noncomputable def F (v : Option ι → Bool) : MvPolynomial (ι → Bool) ℝ :=
  C (sgn (v none)) * X (fun i ↦ xor (v (some i)) (v none))

private theorem totalDegree_F (v : Option ι → Bool) : (F v).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le

private theorem coeffNorm1_F (v : Option ι → Bool) : coeffNorm1 (F v) ≤ 1 := by
  unfold F
  rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one]
  cases v none <;> simp [sgn]

private theorem F_sq (v : Option ι → Bool) :
    F v ^ 2 = X (fun i ↦ xor (v (some i)) (v none)) ^ 2 := by
  rw [F, mul_pow, ← map_pow, sgn_sq, map_one, one_mul]

/-- The substituted equalities are equalities of `f`. -/
private theorem map_cubeSystem_subset :
    (cubeSystem (Option ι → Bool)).map F ⊆ (cubeSystem (ι → Bool)) := by
  refine ⟨by simp [cubeSystem], ?_⟩
  rintro f ⟨g, ⟨v, rfl⟩, rfl⟩
  exact ⟨fun i ↦ xor (v (some i)) (v none), by rw [map_sub, map_pow, aeval_X, map_one, F_sq]⟩

/-- A Fourier coefficient of `F` whose character, times the sign `(-1)^b`, is a character of the
point `y`, is the corresponding Fourier coefficient of `f`. -/
private theorem aeval_coeff [Fintype ι] [DecidableEq ι] (S : Finset (Option ι)) (T : Finset ι)
    (h : ∀ p, chi S (pt p) * sgn p.1 = chi T p.2) : aeval F (coeff S) = coeff T := by
  have hp : ∀ p : Bool × (ι → Bool), C (chi S (pt p)) * F (pt p) = C (chi T p.2) * X p.2 := by
    intro p
    have hx : (fun i ↦ xor (pt p (some i)) (pt p none)) = p.2 := by
      funext i
      simp [pt_some, pt_none]
    rw [F, hx, ← mul_assoc, ← map_mul, pt_none, h]
  unfold coeff
  simp only [map_mul, map_sum, aeval_C, aeval_X, algebraMap_eq]
  rw [← pt.sum_comp]
  simp_rw [hp]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_bool]
  rw [Fintype.card_option, nsmul_eq_mul, Nat.cast_ofNat, ← map_ofNat C 2, ← mul_assoc, ← map_mul]
  congr 2
  rw [pow_succ]
  field_simp

private theorem sgn_xor (a b : Bool) : sgn (xor a b) * sgn b = sgn a := by
  cases a <;> cases b <;> simp [sgn]

private theorem aeval_coeff_none [Fintype ι] [DecidableEq ι] :
    aeval F (coeff {none} : MvPolynomial (Option ι → Bool) ℝ) =
      (coeff ∅ : MvPolynomial (ι → Bool) ℝ) :=
  aeval_coeff _ _ fun p ↦ by rw [chi_singleton, pt_none, ← sq, sgn_sq, chi_empty]

private theorem aeval_coeff_some [Fintype ι] [DecidableEq ι] (i : ι) :
    aeval F (coeff {some i} : MvPolynomial (Option ι → Bool) ℝ) =
      (coeff {i} : MvPolynomial (ι → Bool) ℝ) :=
  aeval_coeff _ _ fun p ↦ by rw [chi_singleton, chi_singleton, pt_some, sgn_xor]

end Cube.FKNConst

/-- **The FKN theorem with the constant term**: the equalities `f(x)² = 1` prove
`f̂(∅)⁴ + ∑ᵢ f̂(i)⁴ ≥ 1 - 4 (1 - f̂(∅)² - ∑ᵢ f̂(i)²)` in degree `4` and size `64 · 8^{n+1}`,
`n = |ι|`, with no hypotheses in any term of the proof.

Extends [BMW26, Theorem 2.15] (a degree-`4` SoS proof of the sums over `|S| = 1`, with a constant
`O(1)`): the constant `4`, and the sums over `|S| ≤ 1`. -/
theorem Derives.fkn_const {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Derives (cubeSystem (ι → Bool)) 4 0 (64 * 8 ^ (Fintype.card ι + 1))
      (Cube.coeff ∅ ^ 4 + ∑ i, Cube.coeff {i} ^ 4 -
        (1 - C 4 * (1 - (Cube.coeff ∅ ^ 2 + ∑ i, Cube.coeff {i} ^ 2)))) := by
  have h := (Derives.fkn (ι := Option ι)).subst Cube.FKNConst.F (e := 1)
    Cube.FKNConst.totalDegree_F le_rfl Cube.FKNConst.coeffNorm1_F
  refine ((h.of_subset Cube.FKNConst.map_cubeSystem_subset).mono (by norm_num)
    (le_of_eq ?_)).congr ?_
  · rw [one_pow, one_mul, Fintype.card_option]
  · simp only [map_sub, map_add, map_sum, map_pow, map_mul, map_one, aeval_C, algebraMap_eq,
      Fintype.sum_option, Cube.FKNConst.aeval_coeff_none, Cube.FKNConst.aeval_coeff_some]

end SoS
