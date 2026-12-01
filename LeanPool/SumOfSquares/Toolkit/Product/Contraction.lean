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

public import LeanPool.SumOfSquares.Toolkit.Product.Noise

/-!
# Noise and derivative norms

For a finite probability space `P`, let `A_{S,z} = E_y (L_S f)(z_S, y_{S^c})²` be the derivative
norms (`SoS.FinProb.derivSq`) and `A_{S,z}(T_η f)` the same with the truth table `f(w)` replaced by
the noise `T_η f(w)` (`SoS.FinProb.noise`).

* `SoS.FinProb.isSumSq_derivSq_noise`: **noise contracts the derivative norms**, for `0 ≤ η ≤ 1`,
  `η^{2|S|} A_{S,z}(f) - A_{S,z}(T_η f)` is a sum of squares.
* `SoS.FinProb.expect_derivSq_noise`: `E_z A_{S,z}(T_η f) = ∑_{E ⊇ S} η^{2|E|} Q_E`, with `Q_E` the
  Efron–Stein norms (`SoS.FinProb.esSq`).

**Proof.** Substitution composes the kernels (`SoS.Product.aeval_op`), and in one coordinate
`T_η = Eᵢ + η Lᵢ` satisfies `Lᵢ T_η = η Lᵢ`, `Eᵢ T_η = Eᵢ`, and `I T_η = T_η`. So
`T_η f^{=E} = η^{|E|} f^{=E}` and `Q_E(T_η f) = η^{2|E|} Q_E`, and the average follows from
`E_z A_{S,z} = ∑_{E ⊇ S} Q_E` (`SoS.FinProb.expect_derivSq`). For the contraction, fix `z`. As a
function of `y`, `(L_S f)(z_S, y_{S^c})` has the kernels `Lᵢ` at `zᵢ` on `S`, constant in `yᵢ`,
and `I = Eᵢ + Lᵢ` off `S`; after the substitution they are `η Lᵢ` at `zᵢ` on `S` and
`T_η = Eᵢ + η Lᵢ` off `S`. Both `A_{S,z}` are quadratic forms in the truth table whose
coefficients factor over the coordinates (`SoS.Product.avg_op_mul_op`). The factor on `S` is the
moment of `Lᵢ` at `zᵢ`, times `1` and `η²`; off `S`, since the mixed moment of `Eᵢ` and `Lᵢ`
vanishes, it is `M_E + M_L` and `M_E + η² M_L`, with `M_E` and `M_L` the moments of `Eᵢ` and `Lᵢ`.
Expanding the products over the sets `E ⊇ S` gives `A_{S,z}(f) = ∑_{E ⊇ S} B_E` and
`A_{S,z}(T_η f) = ∑_{E ⊇ S} η^{2|E|} B_E`, where `B_E = E_y g_E(y)²` and `g_E` has the kernels
`Lᵢ` at `zᵢ` on `S`, `Lᵢ` on `E \ S`, and `Eᵢ` off `E`. So
`η^{2|S|} A_{S,z}(f) - A_{S,z}(T_η f) = ∑_{E ⊇ S} (η^{2|S|} - η^{2|E|}) B_E`, a sum of squares
since `η^{2|E|} ≤ η^{2|S|}`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-! ### Quadratic forms -/

/-- The quadratic form `∑_{w, w'} (∏ᵢ mᵢ(wᵢ, w'ᵢ)) f(w) f(w')` with a product kernel. -/
private noncomputable def quad (m : ι → Ω → Ω → ℝ) : MvPolynomial (ι → Ω) ℝ :=
  ∑ w : ι → Ω, ∑ w' : ι → Ω, C (∏ i, m i (w i) (w' i)) * (X w * X w')

omit [DecidableEq Ω] in
/-- A second moment of an `op` is the quadratic form of the one-coordinate moments. -/
private theorem avg_op_sq {α : Type*} [Fintype α] (ν : α → ℝ) (k : ι → α → Ω → ℝ) :
    avg ν (fun p ↦ op k p ^ 2) = quad (fun i w w' ↦ ∑ a, ν a * k i a w * k i a w') := by
  simp only [sq]
  exact avg_op_mul_op ν k k

omit [DecidableEq Ω] in
/-- Expanding a sum of kernels of a quadratic form over the subsets of `ι`. -/
private theorem quad_add (m m' : ι → Ω → Ω → ℝ) :
    quad (fun i w w' ↦ m i w w' + m' i w w') =
      ∑ E : Finset ι, quad (fun i ↦ if i ∈ E then m i else m' i) := by
  simp only [quad]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w' _ ↦ ?_
  rw [← sum_mul, ← map_sum, prod_add, powerset_univ]
  congr 2
  refine sum_congr rfl fun E _ ↦ ?_
  simp only [ite_apply]
  rw [prod_ite]
  congr 1
  · exact prod_congr (by ext; simp) fun _ _ ↦ rfl
  · exact prod_congr (by ext; simp) fun _ _ ↦ rfl

omit [DecidableEq Ω] in
/-- Constant factors of the kernels of a quadratic form. -/
private theorem quad_smul (c : ι → ℝ) (m : ι → Ω → Ω → ℝ) :
    quad (fun i w w' ↦ c i * m i w w') = C (∏ i, c i) * quad m := by
  simp only [quad, mul_sum, ← mul_assoc, ← map_mul, prod_mul_distrib]

omit [DecidableEq Ω] in
/-- A quadratic form with a zero kernel at some coordinate vanishes. -/
private theorem quad_eq_zero {m : ι → Ω → Ω → ℝ} {j : ι} (hj : ∀ w w', m j w w' = 0) :
    quad m = 0 :=
  sum_eq_zero fun w _ ↦ sum_eq_zero fun w' _ ↦ by
    rw [prod_eq_zero (mem_univ j) (hj _ _), map_zero, zero_mul]

/-! ### Kernel compositions -/

omit [Fintype Ω] in
private theorem sum_kId_mul [Fintype Ω] (a : Ω) (F : Ω → ℝ) : ∑ v, kId a v * F v = F a := by
  simp [kId]

/-- `E T_ρ = E`. -/
private theorem sum_μ_kT (ρ : ℝ) (w : Ω) : ∑ v, P.μ v * P.kT ρ v w = P.μ w := by
  have e : ∀ v, P.μ v * P.kT ρ v w = P.μ v * P.μ w + ρ * (P.μ v * P.kL v w) := fun v ↦ by
    simp only [kT, kAvg]
    ring
  rw [sum_congr rfl fun v _ ↦ e v, sum_add_distrib, ← sum_mul, ← mul_sum, P.sum_eq_one, P.sum_μ_kL,
    one_mul, mul_zero, add_zero]

/-! ### The Efron–Stein norms after noise -/

/-- `T_η` scales `f^{=E}` by `η^{|E|}`. -/
private theorem aeval_esPart (η : ℝ) (E : Finset ι) (x : ι → Ω) :
    aeval (fun w ↦ P.noise η w) (P.esPart E x) = C (η ^ E.card) * P.esPart E x := by
  simp only [noise, esPart]
  rw [aeval_op]
  have h : (fun i a w ↦ ∑ v, (if i ∈ E then P.kL else P.kAvg) a v * P.kT η v w) =
      fun i a w ↦ (if i ∈ E then η else 1) * (if i ∈ E then P.kL else P.kAvg) a w := by
    funext i a w
    by_cases hi : i ∈ E
    · simp only [hi, ↓reduceIte, P.sum_kL_mul_kT]
    · simp only [hi, ↓reduceIte, one_mul, kAvg, P.sum_μ_kT]
  rw [h, op_smul, prod_ite_mem, univ_inter, prod_const]

/-- `Q_E(T_η f) = η^{2|E|} Q_E`. -/
private theorem aeval_esSq (η : ℝ) (E : Finset ι) :
    aeval (fun w ↦ P.noise η w) (P.esSq E) = C (η ^ (2 * E.card)) * P.esSq E := by
  have h : ∀ x, aeval (fun w ↦ P.noise η w) (P.esPart E x ^ 2) =
      C (η ^ (2 * E.card)) * P.esPart E x ^ 2 := fun x ↦ by
    rw [map_pow, P.aeval_esPart, mul_pow, ← map_pow, ← pow_mul, mul_comm E.card]
  rw [esSq, P.aeval_expect]
  simp only [h, expect, avg_mul_left]

/-! ### The derivative norms at a point -/

/-- The kernels of `T_ρ L_S f` restricted to `z` on `S`: `ρ Lᵢ` at `zᵢ` on `S`, `T_ρ` off `S`. -/
private def kS (S : Finset ι) (z : ι → Ω) (ρ : ℝ) (i : ι) (a w : Ω) : ℝ :=
  if i ∈ S then ρ * P.kL (z i) w else P.kT ρ a w

/-- The moment of `Lᵢ` at `zᵢ` on `S`, and of `Lᵢ` off `S`. -/
private noncomputable def mOn (S : Finset ι) (z : ι → Ω) (i : ι) (w w' : Ω) : ℝ :=
  if i ∈ S then P.kL (z i) w * P.kL (z i) w' else ∑ a, P.μ a * P.kL a w * P.kL a w'

/-- The moment of `Eᵢ` off `S`. -/
private def mOff (S : Finset ι) (i : ι) (w w' : Ω) : ℝ :=
  if i ∈ S then 0 else P.μ w * P.μ w'

/-- The moments of the part `E` of the restricted derivative. -/
private noncomputable def mix (S : Finset ι) (z : ι → Ω) (E : Finset ι) (i : ι) : Ω → Ω → ℝ :=
  if i ∈ E then P.mOn S z i else P.mOff S i

private theorem deriv_piecewise (S : Finset ι) (z y : ι → Ω) :
    P.deriv S (S.piecewise z y) = op (P.kS S z 1) y := by
  simp only [deriv, op]
  refine sum_congr rfl fun w _ ↦ ?_
  congr 2
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, piecewise_eq_of_mem, kS, one_mul]
  · simp only [hi, ↓reduceIte, S.piecewise_eq_of_notMem z y hi, kS, kT, one_mul, P.kId_eq]

private theorem aeval_noise_kS (η : ℝ) (S : Finset ι) (z y : ι → Ω) :
    aeval (fun w ↦ P.noise η w) (op (P.kS S z 1) y) = op (P.kS S z η) y := by
  simp only [noise]
  rw [aeval_op]
  congr 1
  funext i a w
  by_cases hi : i ∈ S
  · simp only [kS, hi, ↓reduceIte, one_mul, P.sum_kL_mul_kT]
  · have h : ∀ v, P.kT 1 a v = kId a v := fun v ↦ by rw [kT, one_mul, P.kId_eq]
    simp only [kS, hi, ↓reduceIte, h, sum_kId_mul]

private theorem avg_kS_sq (S : Finset ι) (z : ι → Ω) (ρ : ℝ) :
    avg P.μ (fun y ↦ op (P.kS S z ρ) y ^ 2) =
      quad (fun i w w' ↦ ρ ^ 2 * P.mOn S z i w w' + P.mOff S i w w') := by
  rw [avg_op_sq]
  congr 1
  funext i w w'
  by_cases hi : i ∈ S
  · simp only [kS, mOn, mOff, hi, ↓reduceIte]
    rw [← sum_mul, ← sum_mul, P.sum_eq_one]
    ring
  · simp only [kS, mOn, mOff, hi, ↓reduceIte]
    have e : ∀ a, P.μ a * P.kT ρ a w * P.kT ρ a w' = P.μ w * P.μ w' * P.μ a +
        ρ * P.μ w' * (P.μ a * P.kL a w) + ρ * P.μ w * (P.μ a * P.kL a w') +
        ρ ^ 2 * (P.μ a * P.kL a w * P.kL a w') := fun a ↦ by
      simp only [kT, kAvg]
      ring
    rw [sum_congr rfl fun a _ ↦ e a]
    simp only [sum_add_distrib, ← mul_sum, P.sum_eq_one, P.sum_μ_kL]
    ring

private theorem quad_expand (S : Finset ι) (z : ι → Ω) (ρ : ℝ) :
    quad (fun i w w' ↦ ρ ^ 2 * P.mOn S z i w w' + P.mOff S i w w') =
      ∑ E : Finset ι, C (ρ ^ (2 * E.card)) * quad (P.mix S z E) := by
  rw [quad_add (fun i w w' ↦ ρ ^ 2 * P.mOn S z i w w') (P.mOff S)]
  refine sum_congr rfl fun E _ ↦ ?_
  have h : (fun i ↦ if i ∈ E then (fun w w' ↦ ρ ^ 2 * P.mOn S z i w w') else P.mOff S i) =
      fun i w w' ↦ (if i ∈ E then ρ ^ 2 else 1) * P.mix S z E i w w' := by
    funext i w w'
    by_cases hi : i ∈ E <;> simp [mix, hi]
  rw [h, quad_smul, prod_ite_mem, univ_inter, prod_const, ← pow_mul]

private theorem quad_mix_eq_zero {S E : Finset ι} (z : ι → Ω) (h : ¬ S ⊆ E) :
    quad (P.mix S z E) = 0 := by
  obtain ⟨j, hjS, hjE⟩ := not_subset.1 h
  exact quad_eq_zero (j := j) fun w w' ↦ by simp [mix, mOff, hjS, hjE]

private theorem isSumSq_quad_mix {S E : Finset ι} (z : ι → Ω) (h : S ⊆ E) :
    IsSumSq (quad (P.mix S z E)) := by
  have e : quad (P.mix S z E) = avg P.μ (fun y ↦ op (fun i a w ↦ if i ∈ E then
      (if i ∈ S then P.kL (z i) w else P.kL a w) else P.kAvg a w) y ^ 2) := by
    rw [avg_op_sq]
    congr 1
    funext i w w'
    by_cases hiE : i ∈ E
    · by_cases hiS : i ∈ S
      · simp only [mix, mOn, hiE, hiS, ↓reduceIte]
        rw [← sum_mul, ← sum_mul, P.sum_eq_one, one_mul]
      · simp only [mix, mOn, hiE, hiS, ↓reduceIte]
    · have hiS : i ∉ S := fun hi ↦ hiE (h hi)
      simp only [mix, mOff, hiE, hiS, ↓reduceIte, kAvg]
      rw [← sum_mul, ← sum_mul, P.sum_eq_one, one_mul]
  rw [e]
  exact isSumSq_avg P.μ P.nonneg fun y ↦ IsSumSq.sq _

/-- **Noise contracts the derivative norms**: for `0 ≤ η ≤ 1`,
`A_{S,z}(T_η f) ≤ η^{2|S|} A_{S,z}(f)` is a sum of squares, where `A_{S,z}(T_η f)` is
`A_{S,z}` with the truth table `f(w)` replaced by `T_η f(w)`. -/
theorem isSumSq_derivSq_noise {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (S : Finset ι) (z : ι → Ω) :
    IsSumSq (C (η ^ (2 * S.card)) * P.derivSq S z -
      aeval (fun w ↦ P.noise η w) (P.derivSq S z)) := by
  have hf : P.derivSq S z = ∑ E : Finset ι, C (1 ^ (2 * E.card)) * quad (P.mix S z E) := by
    rw [derivSq, expect]
    simp only [P.deriv_piecewise]
    rw [P.avg_kS_sq, P.quad_expand]
  have hg : aeval (fun w ↦ P.noise η w) (P.derivSq S z) =
      ∑ E : Finset ι, C (η ^ (2 * E.card)) * quad (P.mix S z E) := by
    have e : ∀ y, aeval (fun w ↦ P.noise η w) (P.deriv S (S.piecewise z y) ^ 2) =
        op (P.kS S z η) y ^ 2 := fun y ↦ by
      rw [map_pow, P.deriv_piecewise, P.aeval_noise_kS]
    rw [derivSq, P.aeval_expect]
    simp only [e]
    rw [expect, P.avg_kS_sq, P.quad_expand]
  rw [hg, hf, mul_sum, ← sum_sub_distrib]
  refine IsSumSq.sum fun E _ ↦ ?_
  by_cases hSE : S ⊆ E
  · have e : C (η ^ (2 * S.card)) * (C (1 ^ (2 * E.card)) * quad (P.mix S z E)) -
        C (η ^ (2 * E.card)) * quad (P.mix S z E) =
        C (η ^ (2 * S.card) - η ^ (2 * E.card)) * quad (P.mix S z E) := by
      rw [one_pow, map_one, one_mul, map_sub, sub_mul]
    rw [e]
    exact (isSumSq_C (sub_nonneg.2 (pow_le_pow_of_le_one hη0 hη1
      (Nat.mul_le_mul_left 2 (card_le_card hSE))))).mul (P.isSumSq_quad_mix z hSE)
  · rw [P.quad_mix_eq_zero z hSE, mul_zero, mul_zero, mul_zero, sub_zero]
    exact IsSumSq.zero

/-- **Averaged derivative norms after noise**: `E_z A_{S,z}(T_η f) = ∑_{E ⊇ S} η^{2|E|} Q_E`. -/
theorem expect_derivSq_noise (η : ℝ) (S : Finset ι) :
    P.expect (fun z ↦ aeval (fun w ↦ P.noise η w) (P.derivSq S z)) =
      ∑ E : Finset ι, C (if S ⊆ E then η ^ (2 * E.card) else 0) * P.esSq E := by
  rw [← P.aeval_expect, P.expect_derivSq]
  simp only [map_sum, map_mul, aeval_C, algebraMap_eq, P.aeval_esSq]
  refine sum_congr rfl fun E _ ↦ ?_
  split_ifs <;> simp

end FinProb

end SoS
