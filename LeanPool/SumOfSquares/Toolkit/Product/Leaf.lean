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

public import LeanPool.SumOfSquares.Toolkit.Product.Encoding
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Hypercontractivity

/-!
# Hypercontractivity at the leaves

For a finite probability space `(Ω, μ)` (`SoS.FinProb`), `S ⊆ ι`, `q = 2s`, and `θ` with
`(q - 1) θ² ≤ 1`, let `g` be the function on the hybrid space `(Ω × (Ω → Bool))^ι` (weights
`μ(x) 2^{-|Ω|}` in each coordinate, `SoS.FinProb.hw`) with the kernel `Lᵢ` on the first
component for `i ∈ S` (`SoS.FinProb.lift`), and the encoding by signs followed by cube noise `θ`
(`SoS.FinProb.kEnc`) for `i ∉ S`.

* **Hypercontractivity at a leaf** (`SoS.FinProb.isSumSq_leaf`): `E_p[g(p)^q] ≤ E_z A_{S,z}^s`, with
  `A_{S,z} = E_y (L_S f)(z_S, y_{S^c})²` (`SoS.FinProb.derivSq`), as a sum of squares.

**Proof.** A hybrid point is a point `x ∈ Ω^ι` with signs `ε ∈ {±1}^{ι × Ω}`, and the hybrid
average is `E_x 2^{-|ι| |Ω|} ∑_ε`; fix `x`. In the coordinate `i`, the kernel is
`∑_{U ⊆ Ω} θ^{|U|} χ_U(εᵢ) cᵢ(U, w)`, with `cᵢ(U, w) = [U = ∅] ([xᵢ = w] - μ(w))` for `i ∈ S`,
and for `i ∉ S`, `cᵢ(∅, w) = μ(w)`, `cᵢ({v}, w) = √μ(v) ([v = w] - μ(w))`, and `cᵢ(U, w) = 0` for
`|U| ≥ 2`. Expanding the product over the coordinates, `g(x, ε) = ∑_T θ^{|T|} χ_T(ε) a(T)` over
`T ⊆ ι × Ω`, with `a(T) = ∑_w ∏ᵢ cᵢ(Tᵢ, wᵢ) f(w)` and `Tᵢ = {v : (i, v) ∈ T}`: the noise `θ` on
the cube `{±1}^{ι × Ω}` applied to the function with the polynomial Fourier coefficients `a(T)`.
Hypercontractivity on the cube (`SoS.Cube.isSumSq_hypercontractive`) bounds
`2^{-|ι| |Ω|} ∑_ε g(x, ε)^q` by `(∑_T a(T)²)^s`. Both `∑_T a(T)²` and `A_{S,x}` are quadratic
forms in the truth table that factor over the coordinates (`SoS.Product.avg_op_mul_op`), and the
factors agree: `∑_U cᵢ(U, w) cᵢ(U, w') = ([xᵢ = w] - μ(w)) ([xᵢ = w'] - μ(w'))` for `i ∈ S`, the
factor of `Lᵢ` at `xᵢ`, and for `i ∉ S`,
`μ(w) μ(w') + ∑_v μ(v) ([v = w] - μ(w)) ([v = w'] - μ(w')) = μ(w) [w = w']`, the second moment of
the identity. Averaging over `x` with the weights `μ` concludes.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-! ### Coefficients in the characters -/

omit [DecidableEq Ω] in
/-- A sum over the subsets of `Ω` of a function vanishing on the sets of size at least `2`. -/
private theorem sum_finset_of_card_le_one {M : Type*} [AddCommMonoid M] (f : Finset Ω → M)
    (hf : ∀ U : Finset Ω, 2 ≤ U.card → f U = 0) : ∑ U, f U = f ∅ + ∑ v, f {v} := by
  classical
  have hsub : insert ∅ (univ.map ⟨singleton, singleton_injective⟩) ⊆
      (univ : Finset (Finset Ω)) := subset_univ _
  rw [← sum_subset hsub, sum_insert, sum_map]
  · rfl
  · simp
  · intro U _ hU
    apply hf
    simp only [mem_insert, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, not_or,
      not_exists] at hU
    by_contra h
    rcases (by omega : U.card = 0 ∨ U.card = 1) with h0 | h1
    · exact hU.1 (card_eq_zero.1 h0)
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      exact hU.2 a rfl

/-- The coefficients of the encoding kernel in the characters of one block of signs: `μ(w)` at
`∅`, `√μ(v) ([v = w] - μ(w))` at `{v}`, and `0` on larger sets. -/
private noncomputable def cEnc (U : Finset Ω) (w : Ω) : ℝ :=
  if U = ∅ then P.μ w else if U.card = 1 then ∑ v ∈ U, Real.sqrt (P.μ v) * P.kL v w else 0

/-- The coefficients of the leaf kernels at the point `x`: `[U = ∅] ([xᵢ = w] - μ(w))` on `S`,
and those of the encoding off `S`. -/
private noncomputable def kc (S : Finset ι) (x : ι → Ω) (i : ι) (U : Finset Ω) (w : Ω) : ℝ :=
  if i ∈ S then (if U = ∅ then P.kL (x i) w else 0) else P.cEnc U w

private theorem cEnc_of_two_le {U : Finset Ω} (hU : 2 ≤ U.card) (w : Ω) : P.cEnc U w = 0 := by
  have h0 : U ≠ ∅ := fun h ↦ by simp [h] at hU
  have h1 : U.card ≠ 1 := by omega
  simp [cEnc, h0, h1]

private theorem cEnc_singleton (v w : Ω) :
    P.cEnc {v} w = Real.sqrt (P.μ v) * P.kL v w := by
  simp [cEnc]

/-- The encoding kernel in the characters of the signs. -/
private theorem kEnc_eq_sum (θ : ℝ) (x : Ω) (ε : Ω → Bool) (w : Ω) :
    P.kEnc θ (x, ε) w = ∑ U : Finset Ω, θ ^ U.card * Cube.chi U ε * P.cEnc U w := by
  rw [sum_finset_of_card_le_one _ fun U hU ↦ by rw [P.cEnc_of_two_le hU, mul_zero]]
  simp only [kEnc, cEnc_singleton, card_empty, pow_zero, Cube.chi_empty, card_singleton,
    pow_one, Cube.chi_singleton, mul_sum]
  simp only [cEnc, ↓reduceIte, one_mul]
  congr 1
  exact sum_congr rfl fun v _ ↦ by ring

omit [Fintype ι] in
/-- The leaf kernels in the characters of the signs. -/
private theorem kernel_eq_sum (S : Finset ι) (θ : ℝ) (x : ι → Ω) (ε : ι → Ω → Bool) (i : ι)
    (w : Ω) : (if i ∈ S then lift P.kL else P.kEnc θ) (x i, ε i) w =
      ∑ U : Finset Ω, θ ^ U.card * Cube.chi U (ε i) * P.kc S x i U w := by
  by_cases hi : i ∈ S
  · simp [hi, kc, lift, Cube.chi_empty]
  · simp only [hi, ↓reduceIte, kc]
    exact P.kEnc_eq_sum θ (x i) (ε i) w

omit [DecidableEq Ω] in
/-- **Expanding the kernels**: if `kᵢ(pᵢ, w) = ∑_b mᵢ(b) lᵢ(b, w)`, then
`op k p = ∑_b (∏ᵢ mᵢ(bᵢ)) op l b`. -/
private theorem op_eq_sum {α β : Type*} [Fintype β] (k : ι → α → Ω → ℝ) (m : ι → β → ℝ)
    (l : ι → β → Ω → ℝ) (p : ι → α) (h : ∀ i w, k i (p i) w = ∑ b, m i b * l i b w) :
    op k p = ∑ b : ι → β, C (∏ i, m i (b i)) * op l b := by
  simp only [op, h, Fintype.prod_sum, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, mul_assoc]

/-! ### Blocks of the cube -/

/-- The subsets of `ι × Ω` as families of subsets of `Ω`. -/
private def blocks : Finset (ι × Ω) ≃ (ι → Finset Ω) where
  toFun T i := univ.filter fun v ↦ (i, v) ∈ T
  invFun U := univ.filter fun q ↦ q.2 ∈ U q.1
  left_inv T := by ext q; simp
  right_inv U := by funext i; ext v; simp

private theorem mem_blocks (T : Finset (ι × Ω)) (i : ι) (v : Ω) :
    v ∈ blocks T i ↔ (i, v) ∈ T := by
  simp [blocks]

private theorem card_eq_sum_blocks (T : Finset (ι × Ω)) : T.card = ∑ i, (blocks T i).card := by
  calc T.card = ∑ q : ι × Ω, if q ∈ T then 1 else 0 := by simp
    _ = ∑ i, ∑ v, if (i, v) ∈ T then 1 else 0 := Fintype.sum_prod_type _
    _ = _ := by simp [blocks]

private theorem chi_eq_prod_blocks (T : Finset (ι × Ω)) (c : ι × Ω → Bool) :
    Cube.chi T c = ∏ i, Cube.chi (blocks T i) (fun v ↦ c (i, v)) := by
  rw [Cube.chi_eq_prod_univ, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Cube.chi_eq_prod_univ]
  simp only [mem_blocks]

/-- **The leaf function on the cube**: for fixed points `x`, a function of the signs
`c : ι × Ω → Bool` with the noise `θ`, `∑_T θ^{|T|} χ_T(c) a(T)`. -/
private theorem op_leaf_eq (S : Finset ι) (θ : ℝ) (x : ι → Ω) (c : ι × Ω → Bool) :
    op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) (fun i ↦ (x i, fun v ↦ c (i, v))) =
      ∑ T : Finset (ι × Ω), C (θ ^ T.card * Cube.chi T c) * op (P.kc S x) (blocks T) := by
  rw [op_eq_sum _ (fun i U ↦ θ ^ U.card * Cube.chi U (fun v ↦ c (i, v))) (P.kc S x) _
    (fun i w ↦ P.kernel_eq_sum S θ x (fun i v ↦ c (i, v)) i w)]
  refine (Fintype.sum_equiv blocks _ _ fun T ↦ ?_).symm
  congr 2
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, card_eq_sum_blocks, chi_eq_prod_blocks]

/-! ### The norm of the coefficients -/

/-- The kernels of `L_S` with the coordinates in `S` fixed to `x`. -/
private def kd (S : Finset ι) (x : ι → Ω) (i : ι) (a w : Ω) : ℝ :=
  if i ∈ S then P.kL (x i) w else kId a w

private theorem deriv_piecewise (S : Finset ι) (x y : ι → Ω) :
    P.deriv S (S.piecewise x y) = op (P.kd S x) y := by
  refine sum_congr rfl fun w _ ↦ ?_
  congr 2
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [kd, hi]

omit [Fintype ι] in
/-- The second moments of the coefficients agree with those of `Lᵢ` at `xᵢ` on `S` and of the
identity off `S`. -/
private theorem sum_kc_mul (S : Finset ι) (x : ι → Ω) (i : ι) (w w' : Ω) :
    ∑ U, 1 * P.kc S x i U w * P.kc S x i U w' =
      ∑ a, P.μ a * P.kd S x i a w * P.kd S x i a w' := by
  by_cases hi : i ∈ S
  · simp [kc, kd, hi, ← sum_mul, P.sum_eq_one]
  · simp only [kc, kd, hi, ↓reduceIte, one_mul]
    rw [sum_finset_of_card_le_one _ fun U hU ↦ by rw [P.cEnc_of_two_le hU, zero_mul]]
    simp only [cEnc_singleton]
    simp only [cEnc, ↓reduceIte]
    have hs : ∀ v, Real.sqrt (P.μ v) * P.kL v w * (Real.sqrt (P.μ v) * P.kL v w') =
        P.μ v * P.kL v w * P.kL v w' := fun v ↦ by
      rw [show Real.sqrt (P.μ v) * P.kL v w * (Real.sqrt (P.μ v) * P.kL v w') =
        (Real.sqrt (P.μ v) * Real.sqrt (P.μ v)) * P.kL v w * P.kL v w' by ring,
        Real.mul_self_sqrt (P.nonneg v)]
    have e1 : ∀ w, ∑ v, P.μ v * kId v w = P.μ w := fun w ↦ by simp [kId]
    have e3 : ∑ v, P.μ v * P.kL v w * P.kL v w' = ∑ v, P.μ v * kId v w * kId v w' -
        P.μ w' * ∑ v, P.μ v * kId v w - P.μ w * ∑ v, P.μ v * kId v w' +
        P.μ w * P.μ w' * ∑ v, P.μ v := by
      simp only [kL, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ ↦ by ring
    rw [sum_congr rfl fun v _ ↦ hs v, e3, e1, e1, P.sum_eq_one]
    have e4 : ∑ v, P.μ v * kId v w * kId v w' = P.μ w * kId w w' := by
      by_cases h : w = w'
      · subst h
        simp [kId]
      · simp [kId, h, Ne.symm h]
    rw [e4]
    ring

/-- **Parseval for the coefficients**: `∑_T a(T)² = A_{S,x}`. -/
private theorem sum_sq_op_kc (S : Finset ι) (x : ι → Ω) :
    ∑ T : Finset (ι × Ω), op (P.kc S x) (blocks T) ^ 2 = P.derivSq S x := by
  refine (blocks.sum_comp (fun U ↦ op (P.kc S x) U ^ 2)).trans ?_
  have h1 : ∑ U : ι → Finset Ω, op (P.kc S x) U ^ 2 =
      avg (fun _ ↦ (1 : ℝ)) (fun U ↦ op (P.kc S x) U * op (P.kc S x) U) := by
    simp [avg, sq]
  rw [h1, avg_op_mul_op, derivSq, expect]
  simp only [P.deriv_piecewise, sq]
  rw [avg_op_mul_op]
  simp only [P.sum_kc_mul]

/-! ### Hypercontractivity -/

/-- Hypercontractivity on the cube of signs, for fixed points `x`. -/
private theorem isSumSq_point (S : Finset ι) {s : ℕ} {θ : ℝ} (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1)
    (x : ι → Ω) :
    IsSumSq (P.derivSq S x ^ s - C (((2 ^ Fintype.card Ω : ℝ)⁻¹) ^ Fintype.card ι) *
      ∑ ε : ι → Ω → Bool, op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ)
        (fun i ↦ (x i, ε i)) ^ (2 * s)) := by
  have H := Cube.isSumSq_hypercontractive (κ := ι → Ω) hθ
    (fun _ T ↦ op (P.kc S x) (blocks T))
  simp only [prod_const, card_univ, Fintype.card_fin, P.sum_sq_op_kc, ← P.op_leaf_eq,
    ← pow_mul] at H
  have e1 : ((2 ^ Fintype.card Ω : ℝ)⁻¹) ^ Fintype.card ι =
      (2 ^ Fintype.card (ι × Ω) : ℝ)⁻¹ := by
    rw [Fintype.card_prod, inv_pow, ← pow_mul, mul_comm]
  have e2 : ∑ ε : ι → Ω → Bool, op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ)
        (fun i ↦ (x i, ε i)) ^ (2 * s) =
      ∑ c : ι × Ω → Bool, op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ)
        (fun i ↦ (x i, fun v ↦ c (i, v))) ^ (2 * s) :=
    (Fintype.sum_equiv (Equiv.curry ι Ω Bool) _ _ fun c ↦ rfl).symm
  rw [e1, e2]
  exact H

/-- **Hypercontractivity at a leaf**: for `S ⊆ ι`, `q = 2s`, and `θ` with `(q - 1) θ² ≤ 1`, on
the hybrid space, the function with `L_S` on the coordinates of `S` and the encoding by signs
followed by cube noise `θ` on the others satisfies `E_p[(op k p)^q] ≤ E_z A_{S,z}^s`, as a sum
of squares. -/
theorem isSumSq_leaf (S : Finset ι) {s : ℕ} {θ : ℝ} (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    IsSumSq (P.expect (fun z ↦ P.derivSq S z ^ s) -
      avg P.hw (fun p : ι → Ω × (Ω → Bool) ↦
        op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p ^ (2 * s))) := by
  rw [P.avg_hw, expect, expect, ← avg_sub]
  exact isSumSq_avg _ P.nonneg fun x ↦ P.isSumSq_point S hθ x

end FinProb

end SoS
