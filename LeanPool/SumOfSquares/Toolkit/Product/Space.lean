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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube

/-!
# Finite product spaces

A finite probability space `(Ω, μ)` (`SoS.FinProb`) has nonnegative weights summing to `1`. For a
finite set `ι` of coordinates, the indeterminates are the truth table `f(w) = X w` of a function
on `Ω^ι`.

Every operator below is a product of one-coordinate kernels: for kernels `kᵢ : α → Ω → ℝ` and a
point `p : ι → α`, `op k p = ∑_w (∏ᵢ kᵢ(pᵢ, wᵢ)) f(w)` (`SoS.Product.op`), a linear form in the
truth table. Averages over points `p : ι → α` with weights `ν` are `SoS.Product.avg`.

* `SoS.Product.avg_update`: averaging one coordinate first multiplies an average by `∑_a ν(a)`.
* `SoS.Product.op_split`: `op k p = ∑_v kⱼ(pⱼ, v) · opRest k j p v`, where the second factor does
  not depend on `pⱼ` or on `kⱼ`.
* `SoS.Product.avg_op_mul_op`: second moments factor over the coordinates,
  `E_p[op k p · op k' p] = ∑_{w, w'} ∏ᵢ (∑_a ν(a) kᵢ(a, wᵢ) k'ᵢ(a, w'ᵢ)) f(w) f(w')`.
* `SoS.Product.aeval_op`: substituting `f(w) ↦ op l w` composes the kernels.
* `SoS.Product.op_add`: an `op` with kernels `kᵢ + k'ᵢ` expands over the subsets of `ι`.

For a finite probability space `P` (`SoS.FinProb`), with `E` the average for the weights `μ`:
the noise operator `T_ρ f` (`SoS.FinProb.noise`), `Q = E f²` (`SoS.FinProb.normSq`), the restricted
norms `R_{S,z} = E_y f(z_S, y)²` (`SoS.FinProb.restrSq`), the derivative
`L_S f = ∏_{i ∈ S} (I - Eᵢ) f` (`SoS.FinProb.deriv`) and `A_{S,z} = E_y (L_S f)(z_S, y)²`
(`SoS.FinProb.derivSq`), and the Efron–Stein norms `Q_E = E (f^{=E})²` (`SoS.FinProb.esSq`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

/-- A finite probability space: nonnegative weights `μ` on a finite set `Ω`, summing to `1`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  /-- The weights. -/
  μ : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ μ ω
  sum_eq_one : ∑ ω, μ ω = 1

namespace Product

variable {ι Ω α σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- The linear form `∑_w (∏ᵢ kᵢ(pᵢ, wᵢ)) f(w)` in the truth table `f(w) = X w`, for
one-coordinate kernels `kᵢ : α → Ω → ℝ` and a point `p : ι → α`. -/
noncomputable def op (k : ι → α → Ω → ℝ) (p : ι → α) : MvPolynomial (ι → Ω) ℝ :=
  ∑ w : ι → Ω, C (∏ i, k i (p i) (w i)) * X w

/-- The average `∑_p (∏ᵢ ν(pᵢ)) F(p)` over the points `p : ι → α`, with weights `ν`. -/
noncomputable def avg [Fintype α] (ν : α → ℝ) (F : (ι → α) → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ p : ι → α, C (∏ i, ν (p i)) * F p

/-! ### Averages -/

section Avg

variable [Fintype α] (ν : α → ℝ)

/-- The total weight of the points: `∑_p ∏ᵢ ν(pᵢ) = (∑_a ν(a))^{|ι|}`. -/
theorem sum_prod_eq_pow : ∑ p : ι → α, ∏ i, ν (p i) = (∑ a, ν a) ^ Fintype.card ι := by
  rw [← Fintype.prod_sum (fun (_ : ι) (a : α) ↦ ν a)]
  simp

theorem avg_add (F G : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ F p + G p) = avg ν F + avg ν G := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (F G : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ F p - G p) = avg ν F - avg ν G := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul_left (c : MvPolynomial σ ℝ) (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ c * F p) = c * avg ν F := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun p _ ↦ by ring

theorem avg_sum {β : Type*} (s : Finset β) (F : β → (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ ∑ b ∈ s, F b p) = ∑ b ∈ s, avg ν (F b) := by
  simp only [avg, mul_sum]
  exact sum_comm

/-- An average with nonnegative weights of sums of squares is a sum of squares. -/
theorem isSumSq_avg (hν : ∀ a, 0 ≤ ν a) {F : (ι → α) → MvPolynomial σ ℝ}
    (hF : ∀ p, IsSumSq (F p)) : IsSumSq (avg ν F) :=
  IsSumSq.sum fun p _ ↦ (isSumSq_C (prod_nonneg fun _ _ ↦ hν _)).mul (hF p)

omit [Fintype ι] [Fintype α] in
/-- `update (e⁻¹ (b, r)) j a = e⁻¹ (a, r)` for the split at the coordinate `j`. -/
private theorem update_funSplitAt (j : ι) (a b : α) (r : {i // i ≠ j} → α) :
    Function.update ((Equiv.funSplitAt j α).symm (b, r)) j a =
      (Equiv.funSplitAt j α).symm (a, r) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, h]

omit [Fintype α] in
/-- The weight of a point, split at the coordinate `j`. -/
private theorem prod_funSplitAt (j : ι) (a : α) (r : {i // i ≠ j} → α) :
    ∏ i, ν ((Equiv.funSplitAt j α).symm (a, r) i) = ν a * ∏ i : {i // i ≠ j}, ν (r i) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  congr 1
  · simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · refine Fintype.prod_congr _ _ fun i ↦ ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt, i.property]

/-- An average as a double sum over the coordinate `j` and the others. -/
private theorem avg_funSplitAt (j : ι) (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν F = ∑ a, ∑ r : {i // i ≠ j} → α,
      C (ν a * ∏ i : {i // i ≠ j}, ν (r i)) * F ((Equiv.funSplitAt j α).symm (a, r)) := by
  rw [avg, ← (Equiv.funSplitAt j α).symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun r _ ↦ by rw [prod_funSplitAt]

/-- **Averaging one coordinate first**:
`E_p[∑_a ν(a) F(p[j ↦ a])] = (∑_a ν(a)) E_p[F(p)]`. -/
theorem avg_update (j : ι) (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ ∑ a, C (ν a) * F (Function.update p j a)) = C (∑ a, ν a) * avg ν F := by
  rw [avg_funSplitAt ν j, avg_funSplitAt ν j F]
  simp only [update_funSplitAt]
  calc ∑ a, ∑ r : {i // i ≠ j} → α, C (ν a * ∏ i : {i // i ≠ j}, ν (r i)) *
        ∑ a', C (ν a') * F ((Equiv.funSplitAt j α).symm (a', r))
      = ∑ a, C (ν a) * ∑ r : {i // i ≠ j} → α, ∑ a', C (∏ i : {i // i ≠ j}, ν (r i)) *
          (C (ν a') * F ((Equiv.funSplitAt j α).symm (a', r))) := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun a' _ ↦ ?_
        simp only [map_mul]
        ring
    _ = C (∑ a, ν a) * ∑ r : {i // i ≠ j} → α, ∑ a', C (∏ i : {i // i ≠ j}, ν (r i)) *
          (C (ν a') * F ((Equiv.funSplitAt j α).symm (a', r))) := by
        rw [← sum_mul, ← map_sum]
    _ = _ := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun a' _ ↦ sum_congr rfl fun r _ ↦ ?_
        simp only [map_mul]
        ring

end Avg

/-! ### Kernel operators -/

/-- The part of `op k p` from the points `w` with `wⱼ = v`, without the factor `kⱼ(pⱼ, v)`. -/
noncomputable def opRest [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (p : ι → α) (v : Ω) :
    MvPolynomial (ι → Ω) ℝ :=
  ∑ w : ι → Ω, C ((if w j = v then 1 else 0) * ∏ i ∈ univ.erase j, k i (p i) (w i)) * X w

/-- **Splitting at a coordinate**: `op k p = ∑_v kⱼ(pⱼ, v) · opRest k j p v`. -/
theorem op_split [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (p : ι → α) :
    op k p = ∑ v, C (k j (p j) v) * opRest k j p v := by
  simp only [op, opRest, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← mul_prod_erase univ (fun i ↦ k i (p i) (w i)) (mem_univ j)]
  have e : ∀ v, C (k j (p j) v) * (C ((if w j = v then 1 else 0) *
      ∏ i ∈ univ.erase j, k i (p i) (w i)) * X w) =
      if w j = v then C (k j (p j) (w j) * ∏ i ∈ univ.erase j, k i (p i) (w i)) * X w else 0 :=
    fun v ↦ by
      split_ifs with h
      · subst h
        simp only [one_mul, map_mul]
        ring
      · simp
  rw [sum_congr rfl fun v _ ↦ e v, sum_ite_eq]
  simp

/-- `opRest k j p v` does not depend on `pⱼ`. -/
theorem opRest_update [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (p : ι → α) (a : α) (v : Ω) :
    opRest k j (Function.update p j a) v = opRest k j p v := by
  refine sum_congr rfl fun w _ ↦ ?_
  congr 3
  exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- `opRest k j p v` does not depend on `kⱼ`. -/
theorem opRest_update_kernel [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (kj : α → Ω → ℝ)
    (p : ι → α) (v : Ω) : opRest (Function.update k j kj) j p v = opRest k j p v := by
  refine sum_congr rfl fun w _ ↦ ?_
  congr 3
  exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- Splitting `op` with the kernel `kⱼ` replaced by `kj`. -/
theorem op_update_kernel [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (kj : α → Ω → ℝ)
    (p : ι → α) :
    op (Function.update k j kj) p = ∑ v, C (kj (p j) v) * opRest k j p v := by
  rw [op_split _ j]
  simp only [Function.update_self, opRest_update_kernel]

/-- **Substitution composes kernels**: replacing `f(w)` by `op l w` in `op k p` gives `op` with
the kernels `(kᵢ ⋆ lᵢ)(a, w) = ∑_v kᵢ(a, v) lᵢ(v, w)`. -/
theorem aeval_op (k : ι → α → Ω → ℝ) (l : ι → Ω → Ω → ℝ) (p : ι → α) :
    aeval (fun w ↦ op l w) (op k p) = op (fun i a w ↦ ∑ v, k i a v * l i v w) p := by
  simp only [op, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w' _ ↦ ?_
  simp only [← mul_assoc, ← map_mul]
  rw [← sum_mul, ← map_sum]
  congr 2
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ ↦ by rw [prod_mul_distrib]

/-- **Expanding a sum of kernels**: `op (k + k') p = ∑_E op (k on E, k' off E) p`. -/
theorem op_add (k k' : ι → α → Ω → ℝ) (p : ι → α) :
    op (fun i a w ↦ k i a w + k' i a w) p =
      ∑ E : Finset ι, op (fun i ↦ if i ∈ E then k i else k' i) p := by
  simp only [op]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← sum_mul, ← map_sum, prod_add, powerset_univ]
  congr 2
  refine sum_congr rfl fun E _ ↦ ?_
  simp only [ite_apply]
  rw [prod_ite]
  congr 1
  · exact prod_congr (by ext; simp) fun _ _ ↦ rfl
  · exact prod_congr (by ext; simp) fun _ _ ↦ rfl

/-- **Constant factors**: `op (cᵢ kᵢ) p = (∏ᵢ cᵢ) op k p`. -/
theorem op_smul (c : ι → ℝ) (k : ι → α → Ω → ℝ) (p : ι → α) :
    op (fun i a w ↦ c i * k i a w) p = C (∏ i, c i) * op k p := by
  simp only [op, mul_sum, ← mul_assoc, ← map_mul, prod_mul_distrib]

/-- An `op` with a zero kernel at some coordinate vanishes. -/
theorem op_eq_zero {k : ι → α → Ω → ℝ} {j : ι} (hj : ∀ a w, k j a w = 0) (p : ι → α) :
    op k p = 0 :=
  sum_eq_zero fun w _ ↦ by rw [prod_eq_zero (mem_univ j) (hj _ _), map_zero, zero_mul]

/-- **Second moments factor over the coordinates**. -/
theorem avg_op_mul_op [Fintype α] (ν : α → ℝ) (k k' : ι → α → Ω → ℝ) :
    avg ν (fun p ↦ op k p * op k' p) =
      ∑ w : ι → Ω, ∑ w' : ι → Ω,
        C (∏ i, ∑ a, ν a * k i a (w i) * k' i a (w' i)) * (X w * X w') := by
  calc avg ν (fun p ↦ op k p * op k' p)
      = ∑ p : ι → α, ∑ w : ι → Ω, ∑ w' : ι → Ω, C ((∏ i, ν (p i)) * (∏ i, k i (p i) (w i)) *
          ∏ i, k' i (p i) (w' i)) * (X w * X w') := by
        simp only [avg, op]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun w _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun w' _ ↦ ?_
        simp only [map_mul]
        ring
    _ = ∑ w : ι → Ω, ∑ w' : ι → Ω, ∑ p : ι → α, C ((∏ i, ν (p i)) * (∏ i, k i (p i) (w i)) *
          ∏ i, k' i (p i) (w' i)) * (X w * X w') := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun w _ ↦ sum_congr rfl fun w' _ ↦ ?_
        rw [← sum_mul, ← map_sum]
        congr 2
        rw [Fintype.prod_sum]
        exact sum_congr rfl fun p _ ↦ by rw [prod_mul_distrib, prod_mul_distrib]

/-! ### Exchanging coordinates -/

omit [Fintype ι] in
/-- `(z, y) ↦ (z_S y_{S^c}, y_S z_{S^c})` is an involution of pairs of points. -/
private theorem piecewise_piecewise (S : Finset ι) (z y : ι → α) :
    (S.piecewise (S.piecewise z y) (S.piecewise y z), S.piecewise (S.piecewise y z)
      (S.piecewise z y)) = (z, y) := by
  ext i <;> by_cases hi : i ∈ S <;> simp [hi]

/-- **Restricting and averaging**: `E_z E_y F(z_S, y_{S^c}) = (∑ ν)^n E_x F(x)`. -/
theorem avg_avg_piecewise [Fintype α] (ν : α → ℝ) (S : Finset ι)
    (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun z ↦ avg ν (fun y ↦ F (S.piecewise z y))) =
      C ((∑ a, ν a) ^ Fintype.card ι) * avg ν F := by
  set e : (ι → α) × (ι → α) ≃ (ι → α) × (ι → α) :=
    { toFun := fun zy ↦ (S.piecewise zy.1 zy.2, S.piecewise zy.2 zy.1)
      invFun := fun zy ↦ (S.piecewise zy.1 zy.2, S.piecewise zy.2 zy.1)
      left_inv := fun zy ↦ piecewise_piecewise S zy.1 zy.2
      right_inv := fun zy ↦ piecewise_piecewise S zy.1 zy.2 }
  have hw : ∀ z y : ι → α, (∏ i, ν (z i)) * ∏ i, ν (y i) =
      (∏ i, ν (S.piecewise z y i)) * ∏ i, ν (S.piecewise y z i) := fun z y ↦ by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi, mul_comm]
  calc avg ν (fun z ↦ avg ν (fun y ↦ F (S.piecewise z y)))
      = ∑ zy : (ι → α) × (ι → α), C ((∏ i, ν (zy.1 i)) * ∏ i, ν (zy.2 i)) *
          F (S.piecewise zy.1 zy.2) := by
        simp only [avg, mul_sum, Fintype.sum_prod_type]
        exact sum_congr rfl fun z _ ↦ sum_congr rfl fun y _ ↦ by simp only [map_mul]; ring
    _ = ∑ zy : (ι → α) × (ι → α), C ((∏ i, ν ((e zy).1 i)) * ∏ i, ν ((e zy).2 i)) *
          F (e zy).1 := sum_congr rfl fun zy _ ↦ by rw [hw zy.1 zy.2]; rfl
    _ = ∑ zy : (ι → α) × (ι → α), C ((∏ i, ν (zy.1 i)) * ∏ i, ν (zy.2 i)) * F zy.1 :=
        e.sum_comp (fun zy ↦ C ((∏ i, ν (zy.1 i)) * ∏ i, ν (zy.2 i)) * F zy.1)
    _ = C ((∑ a, ν a) ^ Fintype.card ι) * avg ν F := by
        rw [Fintype.sum_prod_type, avg, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_prod_eq_pow, map_sum, sum_mul]
        refine sum_congr rfl fun y _ ↦ ?_
        simp only [map_mul]
        ring

end Product

namespace FinProb

open Product

variable {Ω ι σ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

omit [DecidableEq Ω] in
/-- The weights of the points sum to `1`. -/
theorem sum_prod_μ : ∑ y : ι → Ω, ∏ i, P.μ (y i) = 1 := by
  rw [sum_prod_eq_pow, P.sum_eq_one, one_pow]

/-! ### One-coordinate kernels -/

/-- The identity kernel `[a = w]`. -/
def kId (a w : Ω) : ℝ := if a = w then 1 else 0

/-- The averaging kernel `μ(w)`, for `Eᵢ`. -/
def kAvg (_a w : Ω) : ℝ := P.μ w

/-- The kernel `[a = w] - μ(w)` of `Lᵢ = I - Eᵢ`. -/
def kL (a w : Ω) : ℝ := kId a w - P.μ w

/-- The noise kernel `ρ [a = w] + (1 - ρ) μ(w)` of `T_ρ = Eᵢ + ρ Lᵢ`. -/
def kT (ρ : ℝ) (a w : Ω) : ℝ := P.kAvg a w + ρ * P.kL a w

/-! ### Functions on the product space -/

/-- The average `E_x F(x)` for the product measure `μ^ι`. -/
noncomputable def expect (F : (ι → Ω) → MvPolynomial σ ℝ) : MvPolynomial σ ℝ := avg P.μ F

/-- The noise operator `T_ρ f(x)`, for the truth table `f(w) = X w`. -/
noncomputable def noise (ρ : ℝ) (x : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  op (fun _ ↦ P.kT ρ) x

/-- `Q = ‖f‖₂² = E_x f(x)²`. -/
noncomputable def normSq : MvPolynomial (ι → Ω) ℝ := P.expect fun x : ι → Ω ↦ X x ^ 2

/-- The restricted norm `R_{S,z} = ‖f_{S→z}‖₂² = E_y f(z_S, y_{S^c})²`. -/
noncomputable def restrSq (S : Finset ι) (z : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  P.expect fun y ↦ X (S.piecewise z y) ^ 2

/-- The derivative `L_S f(x) = ∏_{i ∈ S} (I - Eᵢ) f(x)`. -/
noncomputable def deriv (S : Finset ι) (x : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  op (fun i ↦ if i ∈ S then P.kL else kId) x

/-- `A_{S,z} = ‖(L_S f)_{S→z}‖₂² = E_y (L_S f)(z_S, y_{S^c})²`. -/
noncomputable def derivSq (S : Finset ι) (z : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  P.expect fun y ↦ P.deriv S (S.piecewise z y) ^ 2

/-- The Efron–Stein part `f^{=E}(x) = ∏_{i ∈ E} Lᵢ ∏_{i ∉ E} Eᵢ f(x)`. -/
noncomputable def esPart (E : Finset ι) (x : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  op (fun i ↦ if i ∈ E then P.kL else P.kAvg) x

/-- The Efron–Stein norm `Q_E = ‖f^{=E}‖₂²`. -/
noncomputable def esSq (E : Finset ι) : MvPolynomial (ι → Ω) ℝ :=
  P.expect fun x ↦ P.esPart E x ^ 2

/-! ### Basic identities -/

omit [Fintype Ω] in
theorem op_kId (x : ι → Ω) [Fintype Ω] : op (fun _ ↦ kId) x = X x := by
  simp only [op, kId, prod_boole]
  rw [sum_eq_single x]
  · simp
  · intro w _ hw
    have h : ¬ ∀ i ∈ univ, x i = w i := fun h ↦ hw (funext fun i ↦ (h i (mem_univ i)).symm)
    simp only [h, ↓reduceIte, map_zero, zero_mul]
  · simp

theorem kId_eq (a w : Ω) : kId a w = P.kAvg a w + P.kL a w := by
  simp only [kAvg, kL]
  ring

/-- `f = ∑_E f^{=E}`. -/
theorem X_eq_sum (x : ι → Ω) : (X x : MvPolynomial (ι → Ω) ℝ) = ∑ E : Finset ι, P.esPart E x := by
  rw [← op_kId x, show (fun _ : ι ↦ (kId : Ω → Ω → ℝ)) = fun _ a w ↦ P.kL a w + P.kAvg a w from
    by funext _ a w; rw [P.kId_eq]; ring, op_add]
  rfl

/-! ### Efron–Stein decomposition -/

/-- `Lᵢ` kills constants: `∑_a μ(a) (I - E)(a, w) = 0`. -/
theorem sum_μ_kL (w : Ω) : ∑ a, P.μ a * P.kL a w = 0 := by
  simp only [kL, kId, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte, ← sum_mul, P.sum_eq_one, one_mul, sub_self]

/-- The mixed moment of `Lᵢ` and `Eᵢ` vanishes. -/
theorem sum_μ_kL_kAvg (w w' : Ω) : ∑ a, P.μ a * P.kL a w * P.kAvg a w' = 0 := by
  simp only [kAvg, ← sum_mul, P.sum_μ_kL, zero_mul]

/-- **Orthogonality** of the Efron–Stein parts: `E[f^{=E} f^{=E'}] = 0` for `E ≠ E'`. -/
theorem expect_esPart_mul {E E' : Finset ι} (h : E ≠ E') :
    P.expect (fun x ↦ P.esPart E x * P.esPart E' x) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (i ∈ E ∧ i ∉ E') ∨ (i ∉ E ∧ i ∈ E') := by
    by_contra hc
    simp only [not_exists, not_or, not_and, not_not] at hc
    exact h (ext fun i ↦ ⟨fun hE ↦ (hc i).1 hE, fun hE' ↦ by_contra fun hE ↦ (hc i).2 hE hE'⟩)
  simp only [expect, esPart]
  rw [avg_op_mul_op]
  refine sum_eq_zero fun w _ ↦ sum_eq_zero fun w' _ ↦ ?_
  rw [prod_eq_zero (mem_univ i), map_zero, zero_mul]
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2, ↓reduceIte]
    exact P.sum_μ_kL_kAvg _ _
  · simp only [h1, h2, ↓reduceIte]
    rw [← P.sum_μ_kL_kAvg (w' i) (w i)]
    exact sum_congr rfl fun a _ ↦ by simp only [kAvg]; ring

/-- `E[(∑_E c_E f^{=E})²] = ∑_E c_E² Q_E`. -/
theorem expect_sum_esPart_sq (c : Finset ι → ℝ) :
    P.expect (fun x ↦ (∑ E : Finset ι, C (c E) * P.esPart E x) ^ 2) =
      ∑ E : Finset ι, C (c E ^ 2) * P.esSq E := by
  have e : ∀ x : ι → Ω, (∑ E : Finset ι, C (c E) * P.esPart E x) ^ 2 =
      ∑ E : Finset ι, ∑ E' : Finset ι, C (c E * c E') * (P.esPart E x * P.esPart E' x) :=
    fun x ↦ by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun E _ ↦ sum_congr rfl fun E' _ ↦ by simp only [map_mul]; ring
  simp only [expect] at *
  simp only [e, avg_sum, avg_mul_left]
  refine sum_congr rfl fun E _ ↦ ?_
  rw [sum_eq_single E]
  · simp only [esSq, expect, sq]
  · intro E' _ hE'
    have := P.expect_esPart_mul (Ne.symm hE')
    rw [expect] at this
    rw [this, mul_zero]
  · simp

/-- **Parseval**: `Q = ∑_E Q_E`. -/
theorem normSq_eq_sum : P.normSq = ∑ E : Finset ι, P.esSq E := by
  have h := P.expect_sum_esPart_sq (ι := ι) (fun _ ↦ 1)
  simp only [map_one, one_mul, one_pow] at h
  rw [normSq, ← h]
  simp only [← P.X_eq_sum]

/-- `L_S f = ∑_{E ⊇ S} f^{=E}`. -/
theorem deriv_eq_sum (S : Finset ι) (x : ι → Ω) :
    P.deriv S x = ∑ E : Finset ι, C (if S ⊆ E then 1 else 0) * P.esPart E x := by
  rw [deriv, show (fun i ↦ if i ∈ S then P.kL else kId) =
      fun i a w ↦ P.kL a w + (if i ∈ S then 0 else P.kAvg a w) from by
    funext i a w
    split_ifs <;> simp [P.kId_eq, add_comm], op_add]
  refine sum_congr rfl fun E _ ↦ ?_
  by_cases hSE : S ⊆ E
  · simp only [hSE, ↓reduceIte, map_one, one_mul, esPart]
    congr 1
    funext i a w
    by_cases hi : i ∈ E
    · simp [hi]
    · simp [hi, show i ∉ S from fun h ↦ hi (hSE h)]
  · obtain ⟨j, hjS, hjE⟩ := not_subset.1 hSE
    simp only [hSE, ↓reduceIte, map_zero, zero_mul]
    exact op_eq_zero (j := j) (fun a w ↦ by simp [hjS, hjE]) x

/-- `E_z A_{S,z} = ‖L_S f‖₂² = ∑_{E ⊇ S} Q_E`. -/
theorem expect_derivSq (S : Finset ι) :
    P.expect (fun z ↦ P.derivSq S z) =
      ∑ E : Finset ι, C (if S ⊆ E then 1 else 0) * P.esSq E := by
  have h := avg_avg_piecewise P.μ S (fun x ↦ P.deriv S x ^ 2)
  rw [P.sum_eq_one, one_pow, map_one, one_mul] at h
  simp only [expect, derivSq] at *
  rw [h]
  have h2 := P.expect_sum_esPart_sq (fun E ↦ if S ⊆ E then 1 else 0)
  simp only [expect] at h2
  simp only [P.deriv_eq_sum, h2]
  refine sum_congr rfl fun E _ ↦ ?_
  split_ifs <;> simp

end FinProb

end SoS
