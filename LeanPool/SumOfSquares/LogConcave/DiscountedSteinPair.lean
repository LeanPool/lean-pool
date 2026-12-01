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

public import LeanPool.SumOfSquares.LogConcave.Poincare
public import LeanPool.SumOfSquares.LogConcave.StronglyLogConcaveSteinPair

/-!
# The discounted Stein pair of a log-concave law with a Poincaré constant

Let `μ` be a smooth log-concave law on `ℝ^ι` (`ProbabilityTheory.IsSmoothLogConcave μ V κ Λ`; the
curvature `κ ≥ 0` is not used, so `κ = 0` is allowed). A **discounted Stein solution** with
discount `s` and error `ξ` (`ProbabilityTheory.LogConcave.IsDiscountedSteinSolution μ V s ξ u`) is
a centered `u` of polynomial growth through order three with `‖Du‖ ≤ s⁻¹` whose equation error
`e = s u - 𝓛_V u - x` (`ProbabilityTheory.LogConcave.equationError`) has `E ‖e‖⁴ ≤ ξ⁴`.

* **Existence** (`ProbabilityTheory.IsSmoothLogConcave.exists_isDiscountedSteinSolution`): for
  `E X = 0` and `s, ξ > 0`, the centered discounted sum `u₀ - E u₀`,
  `u₀ = h ρ ∑_{j<n} ρ^j P_h^j id` for the mollified drift `b_a` and `ρ = 1/(1 + s h)`, is one, for
  some `a, h > 0` with `2Λh ≤ 1` and `n`.
* **The discounted Stein pair**
  (`ProbabilityTheory.IsSmoothLogConcave.exists_stein_pair_of_hasPoincareConst`): for isotropic
  `μ` with Poincaré constant `P ≥ 1` (`ProbabilityTheory.HasPoincareConst`) and `0 < η ≤ 1/2`,
  there is `u` of polynomial growth through order three with `‖Du‖ ≤ P/η`, whose residual
  `r = x + 𝓛_V u` (`ProbabilityTheory.LogConcave.residual`) has `E ⟨r, c⟩² ≤ η² ‖c‖²`, and with
  `Var Tr (B Du) ≤ 8 (P/η) ζ^{1/2}` for `B ≥ 0`, `Tr B ≤ 1`, and `B ≤ ζ I`; take `s = η/P` and
  `ξ = η²/4`.

For `u_c = ⟨c, u⟩`, `z = x - s u`, and `F = Tr (B Du)`:

* **The energy identity**
  (`ProbabilityTheory.IsSmoothLogConcave.integral_inner_add_equationError_sq`), for every `u`:
  `E ⟨c, x + e⟩² = s² E u_c² + 2s E ‖∇u_c‖² + E (𝓛_V u_c)²`.
* **The trace identity** (`ProbabilityTheory.IsSmoothLogConcave.variance_trace_eq`), for every `u`
  and symmetric `B`: `Var F = E (zᵀ B x)(F - E F) + E (eᵀ B x)(F - E F) - E ⟨Duᵀ B x, ∇F⟩`.

For a discounted Stein solution `u` and isotropic `μ`
(`ProbabilityTheory.LogConcave.IsDiscountedSteinSolution.*`):

* `E u_c² ≤ (P (1 + ξ)/(1 + s P))² ‖c‖²` for a Poincaré constant `P > 0` and `ξ ≥ 0`
  (`integral_inner_sq_le`), hence `E ⟨r, c⟩² ≤ (s P (1 + ξ)/(1 + s P) + ξ)² ‖c‖²`
  (`integral_inner_residual_sq_le`);
* **the Hessian energy** `E ‖D²u_c‖_F² ≤ (1 + ξ)² ‖c‖²` (`integral_hessNormSq_le`);
* `E ⟨c, z⟩² ≤ (1 + ξ²) ‖c‖²` (`integral_inner_sub_smul_sq_le`);
* **the trace variance** `Var Tr (B Du) ≤ 8 (P/η) ζ^{1/2}` for `s = η/P`, `ξ = η²/4`, `P ≥ 1`, and
  `0 < η ≤ 1/2` (`variance_trace_le`).

**Proof sketch.** Existence: `‖Du₀‖ ≤ 1/(s + κ) ≤ s⁻¹`
(`ProbabilityTheory.LogConcave.IsSmoothDrift.hasBoundedDerivs_discountedSum`), the centered
equation error is small
(`ProbabilityTheory.IsSmoothLogConcave.exists_integral_norm_equationError_le`), and centering
shifts `e` by the constant `s E u₀ = E e`. Energy: `⟨c, x + e⟩ = s u_c - 𝓛_V u_c`;
square it, resp. multiply it by `u_c`, and integrate by parts, `E u_c (-𝓛_V u_c) = E ‖∇u_c‖²`. With
the Poincaré inequality for the centered `u_c`,
`(s + 1/P) E u_c² ≤ E (⟨c, X⟩ + e_c) u_c ≤ (1 + ξ) ‖c‖ ‖u_c‖₂`; and `r = s u - e`. Hessian:
`E ‖D²w‖_F² ≤ E (𝓛_V w)²` (`ProbabilityTheory.IsSmoothLogConcave.integral_hessNormSq_le`) and the
energy identity. `z`: `E z_c² = ‖c‖² - s² E u_c² - 2s E ‖∇u_c‖² + 2s E e_c u_c ≤ ‖c‖² + E e_c²`.
Trace identity: integrate `φ = xⱼ (F - E F)` by parts against `-𝓛_V uᵢ = zᵢ + eᵢ` and contract
with `B`. Trace variance: write `B = ∑ₖ cₖ cₖᵀ`, so `zᵀ B x = ⟨B x, z⟩`,
`F = ∑ₖ ⟨cₖ, ∇u_{cₖ}⟩`, `‖B‖_F² ≤ min(ζ, 1) ≤ √ζ`, and `‖B‖_F Tr B ≤ √ζ`. With `y² = Var F`, the
Poincaré inequality for `g = zᵀ B x` (`‖∇g‖ ≤ ‖B z‖ + 2 ‖B x‖`, so
`‖∇g‖₂ ≤ (√(1 + ξ²) + 2) ‖B‖_F`), `E (eᵀ B X)² ≤ (E ‖B X‖⁴)^{1/2} ξ² ≤ √(1 + 4P) ξ² ‖B‖_F²`,
`‖∇F‖₂ ≤ ∑ₖ ‖cₖ‖ ‖D²u_{cₖ}‖_{F,2} ≤ (1 + ξ) Tr B`, and `‖Du‖ ≤ P/η` turn the trace identity into
`y² ≤ (13/4) √P ‖B‖_F y + (17/16) (P/η) ‖B‖_F Tr B`, so
`y² ≤ (169/16) P ‖B‖_F² + (17/8) (P/η) ‖B‖_F Tr B ≤ 8 (P/η) √ζ`, as `P ≤ (P/η)/2`, with the
Gram factorization of `SumOfSquares.LogConcave.StronglyLogConcaveSteinPair` and
`E ⟨a, X⟩⁴ ≤ (1 + 4P) ‖a‖⁴` (`ProbabilityTheory.HasPoincareConst.integral_inner_pow_four_le`).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

variable {ι : Type*} [Fintype ι]

/-- A **discounted Stein solution** with discount `s` and error `ξ`: `u` has polynomial growth
through order three, `‖Du‖ ≤ s⁻¹`, `E u = 0`, and the equation error `e = s u - 𝓛_V u - x` has
`E ‖e‖⁴ ≤ ξ⁴`. -/
structure IsDiscountedSteinSolution (μ : Measure (EuclideanSpace ℝ ι))
    (V : EuclideanSpace ℝ ι → ℝ) (s ξ : ℝ) (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    Prop where
  /-- `u` has polynomial growth through order three. -/
  hasPolyGrowth : HasPolyGrowth 3 u
  /-- `‖Du‖ ≤ s⁻¹`. -/
  norm_fderiv_le : ∀ x, ‖fderiv ℝ u x‖ ≤ s⁻¹
  /-- `E u = 0`. -/
  integral_eq_zero : ∫ x, u x ∂μ = 0
  /-- `E ‖e‖⁴ ≤ ξ⁴`. -/
  integral_norm_equationError_pow_le : ∫ x, ‖equationError V s u id x‖ ^ 4 ∂μ ≤ ξ ^ 4

end LogConcave

open LogConcave

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ P : ℝ}

/-- The equation error of `u` of polynomial growth through order two grows polynomially. -/
private theorem hasPolyGrowth_equationError (hV : IsConvexPotential V κ Λ) (s : ℝ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 2 u) :
    HasPolyGrowth 0 (equationError V s u id) :=
  hV.hasPolyGrowth_equationError s hu hasPolyGrowth_id

/-- Coordinates of a function of polynomial growth have polynomial growth. -/
private theorem hasPolyGrowth_apply {k : ℕ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : HasPolyGrowth k f) (i : ι) : HasPolyGrowth k (fun x ↦ f x i) := by
  simpa using hf.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- From `s y² + G ≤ M y` and `y² ≤ P G`: `y² ≤ (P M/(1 + s P))²`. -/
private theorem sq_le_of_energy {s P M G y : ℝ} (hs : 0 ≤ s) (hP : 0 < P) (hM : 0 ≤ M)
    (hy : 0 ≤ y) (h1 : s * y ^ 2 + G ≤ M * y) (h2 : y ^ 2 ≤ P * G) :
    y ^ 2 ≤ (P * M / (1 + s * P)) ^ 2 := by
  have hsP : 0 < 1 + s * P := by nlinarith
  have h3 : (1 + s * P) * y ^ 2 ≤ P * M * y := by nlinarith
  have h4 : (1 + s * P) * y ≤ P * M := by
    rcases hy.eq_or_lt with h | h
    · rw [← h, mul_zero]; positivity
    · exact le_of_mul_le_mul_left (by nlinarith) h
  have h5 : y ≤ P * M / (1 + s * P) := by rw [le_div_iff₀ hsP]; linarith
  exact pow_le_pow_left₀ hy h5 2

namespace IsSmoothLogConcave

/-- `⟪c, x + e⟫ = s ⟪c, u⟫ - 𝓛 ⟪c, u⟫` for the equation error `e = s u - 𝓛 u - x`. -/
private theorem inner_add_equationError {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ContDiff ℝ 2 u) (s : ℝ) (c x : EuclideanSpace ℝ ι) :
    ⟪c, x + equationError V s u id x⟫ =
      s * ⟪c, u x⟫ - generator (gradient V) (fun y ↦ ⟪c, u y⟫) x := by
  rw [(inner_generator hu _ c x).symm]
  simp only [equationError, id, inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

/-- `E ⟪c, x + e⟫ ⟪c, u⟫ = s E ⟪c, u⟫² + E ‖∇⟪c, u⟫‖²`. -/
private theorem integral_inner_add_equationError_mul (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 2 u) (s : ℝ)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, x + equationError V s u id x⟫ * ⟪c, u x⟫ ∂μ =
      s * ∫ x, ⟪c, u x⟫ ^ 2 ∂μ + ∫ x, ‖gradient (fun y ↦ ⟪c, u y⟫) x‖ ^ 2 ∂μ := by
  have hw : HasPolyGrowth 2 (fun y ↦ ⟪c, u y⟫) := hu.continuousLinearMap_comp (innerSL ℝ c)
  have hw0 := hw.mono (Nat.zero_le _)
  have hL : HasPolyGrowth 0 (generator (gradient V) (fun y ↦ ⟪c, u y⟫)) :=
    hμ.toIsConvexPotential.hasPolyGrowth_generator (Nat.zero_le 1) hw
  have hibp := hμ.integral_mul_neg_generator (hw.mono (by norm_num)) hw
  have e : ∀ x, ⟪c, x + equationError V s u id x⟫ * ⟪c, u x⟫ =
      s * ⟪c, u x⟫ ^ 2 + ⟪c, u x⟫ * -generator (gradient V) (fun y ↦ ⟪c, u y⟫) x := fun x => by
    rw [inner_add_equationError hu.1 s c x]; ring
  simp_rw [e]
  rw [integral_add ((hμ.integrable_of_hasPolyGrowth (hw0.pow 2)).const_mul _)
    (hμ.integrable_of_hasPolyGrowth (hw0.mul (hL.neg))), integral_const_mul, hibp]
  simp_rw [real_inner_self_eq_norm_sq]

/-- **Existence of discounted Stein solutions**: for `E X = 0` and `s, ξ > 0` there are
`a, h > 0` with `2Λh ≤ 1` and `n` such that the centered discounted sum `u₀ - E u₀`,
`u₀ = h ρ ∑_{j<n} ρ^j P_h^j id` for the mollified drift `b_a` and `ρ = 1/(1 + s h)`, is a
discounted Stein solution. -/
theorem exists_isDiscountedSteinSolution (hμ : IsSmoothLogConcave μ V κ Λ)
    (hmean : ∫ x, x ∂μ = 0) {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    ∃ a h : ℝ, ∃ n : ℕ, 0 < a ∧ 0 < h ∧ 2 * Λ * h ≤ 1 ∧
      IsDiscountedSteinSolution μ V s ξ (fun x ↦ discountedSum (mollifiedDrift V a) s h n id x -
        ∫ y, discountedSum (mollifiedDrift V a) s h n id y ∂μ) := by
  have := hμ.isProbabilityMeasure
  have hsκ : 0 < s + κ := by linarith [hμ.curv_nonneg]
  obtain ⟨a, h, n, ha, hh, hΛh, he⟩ :=
    hμ.exists_integral_norm_equationError_le hasBoundedDerivs_id hs.le hsκ hξ
  refine ⟨a, h, n, ha, hh, hΛh, ?_⟩
  have hd := (hμ.toIsConvexPotential.isSmoothDrift_mollifiedDrift ha).hasBoundedDerivs_discountedSum
    hs.le hsκ hh hΛh hasBoundedDerivs_id n
  set u₀ := discountedSum (mollifiedDrift V a) s h n (id : EuclideanSpace ℝ ι → _)
  set m := ∫ y, u₀ y ∂μ
  have hpg : HasPolyGrowth 3 u₀ := hd.hasPolyGrowth
  have hint := hμ.integrable_of_hasPolyGrowth (hpg.mono (Nat.zero_le _))
  refine ⟨hpg.sub (hasPolyGrowth_const _), fun x => ?_, ?_, ?_⟩
  · rw [fderiv_sub_const]
    refine (hd.norm_fderiv_le x).trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le hs (by linarith [hμ.curv_nonneg])
  · rw [integral_sub hint (integrable_const _)]
    simp [m]
  · have hE : ∫ y, equationError V s u₀ id y ∂μ = s • m := by
      rw [hμ.integral_equationError s (hpg.mono (by norm_num))
        (hμ.integrable_of_hasPolyGrowth (hasPolyGrowth_id))]
      simp only [id, hmean, sub_zero, m]
    rw [hE] at he
    refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) he
    have hg := generator_sub_const (gradient V) m (hpg.1.contDiffAt.of_le (by norm_num) :
      ContDiffAt ℝ 2 u₀ x)
    simp only [equationError, hg, smul_sub]
    congr 2
    abel

/-- **The energy identity** `E ⟨c, x + e⟩² = s² E u_c² + 2s E ‖∇u_c‖² + E (𝓛_V u_c)²` for the
equation error `e = s u - 𝓛_V u - x`, `u_c = ⟨c, u⟩`, and `u` of polynomial growth through order
two. -/
theorem integral_inner_add_equationError_sq (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 2 u) (s : ℝ)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, x + equationError V s u id x⟫ ^ 2 ∂μ =
      s ^ 2 * ∫ x, ⟪c, u x⟫ ^ 2 ∂μ + 2 * s * ∫ x, ‖gradient (fun y ↦ ⟪c, u y⟫) x‖ ^ 2 ∂μ +
        ∫ x, generator (gradient V) (fun y ↦ ⟪c, u y⟫) x ^ 2 ∂μ := by
  have hw : HasPolyGrowth 2 (fun y ↦ ⟪c, u y⟫) := hu.continuousLinearMap_comp (innerSL ℝ c)
  have hw0 := hw.mono (Nat.zero_le _)
  have hL : HasPolyGrowth 0 (generator (gradient V) (fun y ↦ ⟪c, u y⟫)) :=
    hμ.toIsConvexPotential.hasPolyGrowth_generator (Nat.zero_le 1) hw
  have hibp := hμ.integral_mul_neg_generator (hw.mono (by norm_num)) hw
  have e : ∀ x, ⟪c, x + equationError V s u id x⟫ ^ 2 = s ^ 2 * ⟪c, u x⟫ ^ 2 +
      2 * s * (⟪c, u x⟫ * -generator (gradient V) (fun y ↦ ⟪c, u y⟫) x) +
        generator (gradient V) (fun y ↦ ⟪c, u y⟫) x ^ 2 := fun x => by
    rw [inner_add_equationError hu.1 s c x]; ring
  simp_rw [e]
  have i1 : Integrable (fun x ↦ s ^ 2 * ⟪c, u x⟫ ^ 2) μ :=
    (hμ.integrable_of_hasPolyGrowth (hw0.pow 2)).const_mul _
  have i2 : Integrable (fun x ↦ 2 * s *
      (⟪c, u x⟫ * -generator (gradient V) (fun y ↦ ⟪c, u y⟫) x)) μ :=
    (hμ.integrable_of_hasPolyGrowth (hw0.mul (hL.neg))).const_mul _
  rw [integral_add (i1.fun_add i2) (hμ.integrable_of_hasPolyGrowth (hL.pow 2)),
    integral_add i1 i2, integral_const_mul, integral_const_mul, hibp]
  simp_rw [real_inner_self_eq_norm_sq]

/-! ### The trace identity -/

/-- `(Du v)ᵢ = ∑ₖ Hᵢₖ vₖ`. -/
private theorem fderiv_apply_eq_sum [DecidableEq ι] (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x v : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ u x v i = ∑ k, jacobian u x i k * v k := by
  conv_lhs => rw [eq_sum_single v]
  simp [map_sum, jacobian, mul_comm]

/-- The entries of the Jacobian of `u` of polynomial growth through order three grow
polynomially. -/
private theorem hasPolyGrowth_jacobian [DecidableEq ι] {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : HasPolyGrowth 3 u) (i k : ι) : HasPolyGrowth 2 (fun x ↦ jacobian u x i k) := by
  simpa [jacobian, dirDeriv] using
    hasPolyGrowth_apply (hu.dirDeriv (k := 2) (EuclideanSpace.single k 1)) i

/-- `x ↦ Tr (B Du(x))` has polynomial growth through order two. -/
private theorem hasPolyGrowth_trace_jacobian [DecidableEq ι] (B : Matrix ι ι ℝ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 3 u) :
    HasPolyGrowth 2 (fun x ↦ (B * jacobian u x).trace) := by
  have e : (fun x ↦ (B * jacobian u x).trace) = fun x ↦ ∑ i, ∑ j, B i j * jacobian u x j i := by
    funext x
    simp [Matrix.trace, Matrix.mul_apply]
  rw [e]
  exact HasPolyGrowth.sum _ fun i _ ↦ HasPolyGrowth.sum _ fun j _ ↦
    (hasPolyGrowth_const _).mul (hasPolyGrowth_jacobian hu j i)

/-- `∫ ∑ᵢⱼ Bᵢⱼ fᵢⱼ = ∑ᵢⱼ Bᵢⱼ ∫ fᵢⱼ`. -/
private theorem integral_sum_sum_mul (B : Matrix ι ι ℝ)
    {f : ι → ι → EuclideanSpace ℝ ι → ℝ} (hf : ∀ i j, Integrable (f i j) μ) :
    ∫ x, ∑ i, ∑ j, B i j * f i j x ∂μ = ∑ i, ∑ j, B i j * ∫ x, f i j x ∂μ := by
  have h : ∀ i ∈ Finset.univ, Integrable (fun x ↦ ∑ j, B i j * f i j x) μ := fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hf i j).const_mul _
  rw [integral_finsetSum _ h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h' : ∀ j ∈ Finset.univ, Integrable (fun x ↦ B i j * f i j x) μ := fun j _ ↦
    (hf i j).const_mul _
  rw [integral_finsetSum _ h']
  simp_rw [integral_const_mul]

/-- **The coordinate Stein identity** `E (zᵢ + eᵢ) xⱼ g = E (g Hᵢⱼ + xⱼ (Du ∇g)ᵢ)`, from
`-𝓛 uᵢ = zᵢ + eᵢ` for `z = x - s u`. -/
private theorem integral_coord_mul [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 3 u) (s : ℝ)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : HasPolyGrowth 2 g) (i j : ι) :
    ∫ x, (x i - s * u x i + equationError V s u id x i) * (x j * g x) ∂μ =
      ∫ x, (g x * jacobian u x i j + x j * fderiv ℝ u x (gradient g x) i) ∂μ := by
  set a : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  set b : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have hu2 := hu.mono (show 2 ≤ 3 by norm_num)
  have hw : HasPolyGrowth 2 (fun y ↦ ⟪a, u y⟫) := hu2.continuousLinearMap_comp (innerSL ℝ a)
  have hlin : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ ι ↦ ⟪b, y⟫) :=
    (hasPolyGrowth_const b).inner (hasPolyGrowth_id (k := 3))
  have hφ : HasPolyGrowth 1 (fun y ↦ ⟪b, y⟫ * g y) :=
    (hlin.mono (by norm_num)).mul (hg.mono (by norm_num))
  have h := hμ.integral_mul_neg_generator hφ hw
  have hL : ∀ x, (x i - s * u x i + equationError V s u id x i) * (x j * g x) =
      (⟪b, x⟫ * g x) * -generator (gradient V) (fun y ↦ ⟪a, u y⟫) x := by
    intro x
    rw [(inner_generator hu2.1 _ a x).symm]
    simp only [a, b, EuclideanSpace.inner_single_left, equationError, id, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, map_one, one_mul]
    ring
  have hR : ∀ x, g x * jacobian u x i j + x j * fderiv ℝ u x (gradient g x) i =
      ⟪gradient (fun y ↦ ⟪b, y⟫ * g y) x, gradient (fun y ↦ ⟪a, u y⟫) x⟫ := by
    intro x
    rw [real_inner_comm, inner_gradient_inner (hu.1.differentiable (by norm_num) x),
      gradient_mul' (hlin.1.differentiable (by norm_num) x) (hg.1.differentiable (by norm_num) x),
      gradient_inner_const, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    simp only [a, b, EuclideanSpace.inner_single_left, jacobian, Matrix.of_apply, map_one,
      one_mul]
    ring
  simp_rw [hL, hR]
  exact h

/-- `(zᵀ B x) g + (eᵀ B x) g = ∑ᵢⱼ Bᵢⱼ (zᵢ + eᵢ) xⱼ g` for `z = x - s u`. -/
private theorem sum_mul_add_sum_mul_eq (B : Matrix ι ι ℝ) (s : ℝ)
    (u e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (∑ i, ∑ j, B i j * (x i - s * u x i) * x j) * g x + (∑ i, ∑ j, B i j * e x i * x j) * g x =
      ∑ i, ∑ j, B i j * ((x i - s * u x i + e x i) * (x j * g x)) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `(F - m) F + ∑ᵢⱼₖ Bᵢⱼ xⱼ Hᵢₖ ∂ₖF = ∑ᵢⱼ Bᵢⱼ ((F - m) Hᵢⱼ + xⱼ (Du ∇(F - m))ᵢ)` for
`F = ∑ᵢⱼ Bᵢⱼ Hᵢⱼ`. -/
private theorem mul_add_sum_eq [DecidableEq ι] (B : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {F : EuclideanSpace ℝ ι → ℝ}
    (htr : ∀ x, F x = ∑ i, ∑ j, B i j * jacobian u x i j) (m : ℝ) (x : EuclideanSpace ℝ ι) :
    (F x - m) * F x + ∑ i, ∑ j, ∑ k, B i j * x j * jacobian u x i k * gradient F x k =
      ∑ i, ∑ j, B i j * ((F x - m) * jacobian u x i j +
        x j * fderiv ℝ u x (gradient (fun y ↦ F y - m) x) i) := by
  have e1 : (F x - m) * F x = ∑ i, ∑ j, B i j * ((F x - m) * jacobian u x i j) := by
    calc (F x - m) * F x = (F x - m) * ∑ i, ∑ j, B i j * jacobian u x i j := by rw [← htr x]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  have e2 : ∑ i, ∑ j, ∑ k, B i j * x j * jacobian u x i k * gradient F x k =
      ∑ i, ∑ j, B i j * (x j * fderiv ℝ u x (gradient F x) i) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [gradient_sub_const, e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The trace identity**: for symmetric `B`, `F = Tr (B Du)`, `z = x - s u`, and the equation
error `e = s u - 𝓛_V u - x`, `Var F = E (zᵀ B x)(F - E F) + E (eᵀ B x)(F - E F) - E ⟨Duᵀ B x, ∇F⟩`,
for `u` of polynomial growth through order three. -/
theorem variance_trace_eq [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 3 u) (s : ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    variance (fun x ↦ (B * jacobian u x).trace) μ =
      ∫ x, (∑ i, ∑ j, B i j * (x i - s * u x i) * x j) *
          ((B * jacobian u x).trace - ∫ y, (B * jacobian u y).trace ∂μ) ∂μ +
        ∫ x, (∑ i, ∑ j, B i j * equationError V s u id x i * x j) *
          ((B * jacobian u x).trace - ∫ y, (B * jacobian u y).trace ∂μ) ∂μ -
        ∫ x, ∑ i, ∑ j, ∑ k, B i j * x j * jacobian u x i k *
          gradient (fun y ↦ (B * jacobian u y).trace) x k ∂μ := by
  have := hμ.isProbabilityMeasure
  have hu2 := hu.mono (show 2 ≤ 3 by norm_num)
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanSpace ℝ ι → ℝ,
      F = fun x ↦ (B * jacobian u x).trace := ⟨_, rfl⟩
  have hF : HasPolyGrowth 2 F := hFdef ▸ hasPolyGrowth_trace_jacobian B hu
  have hFx : ∀ x, (B * jacobian u x).trace = F x := fun x ↦ by rw [hFdef]
  simp_rw [hFx]
  set m := ∫ y, F y ∂μ
  have hF0 := hF.mono (Nat.zero_le 2)
  have hg : HasPolyGrowth 2 (fun x ↦ F x - m) := hF.sub (hasPolyGrowth_const _)
  have hg0 := hg.mono (Nat.zero_le 2)
  have hvar : variance F μ = ∫ x, (F x - m) * F x ∂μ := by
    rw [variance_eq_integral (hF.continuous).aemeasurable]
    have e : ∀ x, (F x - m) * F x = (F x - m) ^ 2 + m * (F x - m) := fun x ↦ by ring
    simp_rw [e]
    rw [integral_add (hμ.integrable_of_hasPolyGrowth (hg0.pow 2))
      ((hμ.integrable_of_hasPolyGrowth hg0).const_mul _), integral_const_mul,
      integral_sub (hμ.integrable_of_hasPolyGrowth hF0) (integrable_const _)]
    simp [m]
  have htr : ∀ x, F x = ∑ i, ∑ j, B i j * jacobian u x i j := fun x ↦ by
    rw [← hFx]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hB.apply i j]
  -- polynomial growth of the integrands
  have hx : ∀ i, HasPolyGrowth 0 (fun x : EuclideanSpace ℝ ι ↦ x i) := fun i ↦
    hasPolyGrowth_apply (hasPolyGrowth_id) i
  have hui : ∀ i, HasPolyGrowth 0 (fun x ↦ u x i) := fun i ↦
    hasPolyGrowth_apply (hu.mono (Nat.zero_le _)) i
  have hei : ∀ i, HasPolyGrowth 0 (fun x ↦ equationError V s u id x i) := fun i ↦
    hasPolyGrowth_apply (hasPolyGrowth_equationError hμ.toIsConvexPotential s hu2) i
  have hJ : ∀ i k, HasPolyGrowth 0 (fun x ↦ jacobian u x i k) := fun i k ↦
    (hasPolyGrowth_jacobian hu i k).mono (Nat.zero_le _)
  have hDu : HasPolyGrowth 0 (fderiv ℝ u) := (hu.fderiv (k := 2)).mono (Nat.zero_le _)
  have hG : HasPolyGrowth 0 (gradient (fun y ↦ F y - m)) :=
    (hg.gradient (k := 1)).mono (Nat.zero_le _)
  have hGF : ∀ k, HasPolyGrowth 0 (fun x ↦ gradient F x k) := fun k ↦
    hasPolyGrowth_apply ((hF.gradient (k := 1)).mono (Nat.zero_le _)) k
  have hQz : HasPolyGrowth 0 (fun x ↦ ∑ i, ∑ j, B i j * (x i - s * u x i) * x j) :=
    HasPolyGrowth.sum _ fun i _ ↦ HasPolyGrowth.sum _ fun j _ ↦ ((hasPolyGrowth_const _).mul
      ((hx i).sub ((hasPolyGrowth_const _).mul (hui i)))).mul (hx j)
  have hQe : HasPolyGrowth 0 (fun x ↦ ∑ i, ∑ j, B i j * equationError V s u id x i * x j) :=
    HasPolyGrowth.sum _ fun i _ ↦ HasPolyGrowth.sum _ fun j _ ↦
      ((hasPolyGrowth_const _).mul (hei i)).mul (hx j)
  have hT : HasPolyGrowth 0 (fun x ↦ ∑ i, ∑ j, ∑ k, B i j * x j * jacobian u x i k *
      gradient F x k) :=
    HasPolyGrowth.sum _ fun i _ ↦ HasPolyGrowth.sum _ fun j _ ↦ HasPolyGrowth.sum _ fun k _ ↦
      (((hasPolyGrowth_const _).mul (hx j)).mul (hJ i k)).mul (hGF k)
  have iL : ∀ i j, Integrable (fun x ↦ (x i - s * u x i + equationError V s u id x i) *
      (x j * (F x - m))) μ := fun i j ↦ hμ.integrable_of_hasPolyGrowth
    ((((hx i).sub ((hasPolyGrowth_const _).mul (hui i))).add (hei i)).mul
      ((hx j).mul hg0))
  have iR : ∀ i j, Integrable (fun x ↦ (F x - m) * jacobian u x i j +
      x j * fderiv ℝ u x (gradient (fun y ↦ F y - m) x) i) μ := fun i j ↦
    hμ.integrable_of_hasPolyGrowth ((hg0.mul (hJ i j)).add ((hx j).mul
      (hasPolyGrowth_apply (HasPolyGrowth.bilinear (ContinuousLinearMap.apply ℝ _) hG hDu) i)))
  have h1 := sum_mul_add_sum_mul_eq B s u (equationError V s u id) (fun x ↦ F x - m)
  have h2 := mul_add_sum_eq B u htr m
  have key : ∫ x, (∑ i, ∑ j, B i j * (x i - s * u x i) * x j) * (F x - m) ∂μ +
      ∫ x, (∑ i, ∑ j, B i j * equationError V s u id x i * x j) * (F x - m) ∂μ =
      ∫ x, (F x - m) * F x ∂μ +
        ∫ x, ∑ i, ∑ j, ∑ k, B i j * x j * jacobian u x i k * gradient F x k ∂μ := by
    rw [← integral_add (hμ.integrable_of_hasPolyGrowth (hQz.mul hg0))
      (hμ.integrable_of_hasPolyGrowth (hQe.mul hg0)),
      ← integral_add (hμ.integrable_of_hasPolyGrowth (hg0.mul hF0))
      (hμ.integrable_of_hasPolyGrowth hT)]
    simp_rw [h1, h2]
    rw [integral_sum_sum_mul B iL, integral_sum_sum_mul B iR]
    simp_rw [integral_coord_mul hμ hu s hg]
  rw [hvar]
  linarith

end IsSmoothLogConcave

namespace LogConcave.IsDiscountedSteinSolution

variable {s ξ : ℝ} {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- `E ‖e‖² ≤ ξ²`. -/
private theorem integral_norm_equationError_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hu : IsDiscountedSteinSolution μ V s ξ u) :
    ∫ x, ‖equationError V s u id x‖ ^ 2 ∂μ ≤ ξ ^ 2 := by
  have := hμ.isProbabilityMeasure
  have he := hasPolyGrowth_equationError hμ.toIsConvexPotential s
    (hu.hasPolyGrowth.mono (by norm_num))
  refine (integral_le_sqrt (hμ.memLp_two_of_hasPolyGrowth (he.norm_pow 2))).trans ?_
  have h4 : ∫ x, (‖equationError V s u id x‖ ^ 2) ^ 2 ∂μ ≤ (ξ ^ 2) ^ 2 := by
    simpa [← pow_mul] using hu.integral_norm_equationError_pow_le
  simpa [Real.sqrt_sq (sq_nonneg ξ)] using Real.sqrt_le_sqrt h4

/-- `E ⟪c, e⟫² ≤ ξ² ‖c‖²`. -/
private theorem integral_inner_equationError_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hu : IsDiscountedSteinSolution μ V s ξ u) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, equationError V s u id x⟫ ^ 2 ∂μ ≤ ξ ^ 2 * ‖c‖ ^ 2 := by
  have he := hasPolyGrowth_equationError hμ.toIsConvexPotential s
    (hu.hasPolyGrowth.mono (by norm_num))
  calc ∫ x, ⟪c, equationError V s u id x⟫ ^ 2 ∂μ
      ≤ ∫ x, ‖c‖ ^ 2 * ‖equationError V s u id x‖ ^ 2 ∂μ :=
        integral_mono (hμ.integrable_of_hasPolyGrowth (((hasPolyGrowth_const c).inner he).pow 2))
          ((hμ.integrable_of_hasPolyGrowth (he.norm_pow 2)).const_mul _)
          fun x => inner_sq_le _ _
    _ = ‖c‖ ^ 2 * ∫ x, ‖equationError V s u id x‖ ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ ‖c‖ ^ 2 * ξ ^ 2 := by gcongr; exact integral_norm_equationError_sq_le hμ hu
    _ = _ := mul_comm _ _

/-- `E ⟪c, x + e⟫² ≤ ((1 + ξ) ‖c‖)²` for isotropic `μ`. -/
private theorem integral_inner_add_equationError_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsDiscountedSteinSolution μ V s ξ u) (hξ : 0 ≤ ξ)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, x + equationError V s u id x⟫ ^ 2 ∂μ ≤ ((1 + ξ) * ‖c‖) ^ 2 := by
  have he := hasPolyGrowth_equationError hμ.toIsConvexPotential s
    (hu.hasPolyGrowth.mono (by norm_num))
  have hX : MemLp (fun x : EuclideanSpace ℝ ι ↦ ⟪c, x⟫) 2 μ :=
    hμ.memLp_two_of_hasPolyGrowth (hasPolyGrowth_inner_const c)
  simp_rw [inner_add_right]
  refine (integral_add_sq_le hX (hμ.memLp_two_of_hasPolyGrowth ((hasPolyGrowth_const c).inner he))
    (norm_nonneg c) (mul_nonneg hξ (norm_nonneg c)) (hiso.integral_inner_sq c).le ?_).trans_eq
    (by ring)
  rw [mul_pow]
  exact integral_inner_equationError_sq_le hμ hu c

/-- The discount of a discounted Stein solution is nonnegative. -/
theorem discount_nonneg (hu : IsDiscountedSteinSolution μ V s ξ u) : 0 ≤ s :=
  inv_nonneg.1 ((norm_nonneg _).trans (hu.norm_fderiv_le 0))

/-- `E ⟨c, u⟩² ≤ (P (1 + ξ)/(1 + s P))² ‖c‖²` for isotropic `μ` with Poincaré constant `P > 0`
and `ξ ≥ 0`. -/
theorem integral_inner_sq_le (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    (hu : IsDiscountedSteinSolution μ V s ξ u) (hP : HasPoincareConst μ P) (hP0 : 0 < P)
    (hξ : 0 ≤ ξ) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, u x⟫ ^ 2 ∂μ ≤ (P * (1 + ξ) / (1 + s * P)) ^ 2 * ‖c‖ ^ 2 := by
  have := hμ.isProbabilityMeasure
  have hu2 := hu.hasPolyGrowth.mono (show 2 ≤ 3 by norm_num)
  have hw : HasPolyGrowth 2 (fun y ↦ ⟪c, u y⟫) := hu2.continuousLinearMap_comp (innerSL ℝ c)
  have hw0 := hw.mono (Nat.zero_le _)
  have he := hasPolyGrowth_equationError hμ.toIsConvexPotential s hu2
  have hcent : ∫ x, ⟪c, u x⟫ ∂μ = 0 := by
    rw [integral_inner (hμ.integrable_of_hasPolyGrowth (hu2.mono (Nat.zero_le _))) c,
      hu.integral_eq_zero, inner_zero_right]
  have hpoin : ∫ x, ⟪c, u x⟫ ^ 2 ∂μ ≤ P * ∫ x, ‖gradient (fun y ↦ ⟪c, u y⟫) x‖ ^ 2 ∂μ := by
    have h := hP.variance_le_of_hasPolyGrowth (hμ.integrable_norm_pow 2)
      (hw.mono (by norm_num))
    rw [variance_eq_sub (hμ.memLp_two_of_hasPolyGrowth hw0)] at h
    simpa [hcent] using h
  have hF : MemLp (fun x ↦ ⟪c, x + equationError V s u id x⟫) 2 μ :=
    hμ.memLp_two_of_hasPolyGrowth ((hasPolyGrowth_const c).inner ((hasPolyGrowth_id).add he))
  have hcs := integral_mul_le_sqrt hF (hμ.memLp_two_of_hasPolyGrowth hw0)
  rw [IsSmoothLogConcave.integral_inner_add_equationError_mul hμ hu2 s c] at hcs
  have hM : √(∫ x, ⟪c, x + equationError V s u id x⟫ ^ 2 ∂μ) ≤ (1 + ξ) * ‖c‖ :=
    (Real.sqrt_le_sqrt (integral_inner_add_equationError_sq_le hμ hiso hu hξ c)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hy0 := Real.sqrt_nonneg (∫ x, ⟪c, u x⟫ ^ 2 ∂μ)
  have hy2 := Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg ⟪c, u x⟫ : 0 ≤ ∫ x, ⟪c, u x⟫ ^ 2 ∂μ)
  have h1 : s * √(∫ x, ⟪c, u x⟫ ^ 2 ∂μ) ^ 2 + ∫ x, ‖gradient (fun y ↦ ⟪c, u y⟫) x‖ ^ 2 ∂μ ≤
      (1 + ξ) * ‖c‖ * √(∫ x, ⟪c, u x⟫ ^ 2 ∂μ) := by
    rw [hy2]; exact hcs.trans (mul_le_mul_of_nonneg_right hM hy0)
  have h := sq_le_of_energy hu.discount_nonneg hP0 (by positivity) hy0 h1 (by rw [hy2]; exact hpoin)
  rw [hy2] at h
  exact h.trans_eq (by ring)

/-- `E ⟨r, c⟩² ≤ (s P (1 + ξ)/(1 + s P) + ξ)² ‖c‖²` for the residual `r = x + 𝓛_V u`, isotropic
`μ` with Poincaré constant `P > 0`, and `ξ ≥ 0`. -/
theorem integral_inner_residual_sq_le (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    (hu : IsDiscountedSteinSolution μ V s ξ u) (hP : HasPoincareConst μ P) (hP0 : 0 < P)
    (hξ : 0 ≤ ξ) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪residual V u x, c⟫ ^ 2 ∂μ ≤ (s * P * (1 + ξ) / (1 + s * P) + ξ) ^ 2 * ‖c‖ ^ 2 := by
  have hs := hu.discount_nonneg
  have hu2 := hu.hasPolyGrowth.mono (show 2 ≤ 3 by norm_num)
  have hw0 : HasPolyGrowth 0 (fun y ↦ ⟪c, u y⟫) :=
    (hu2.continuousLinearMap_comp (innerSL ℝ c)).mono (Nat.zero_le _)
  have he := hasPolyGrowth_equationError hμ.toIsConvexPotential s hu2
  have hr : ∀ x, ⟪residual V u x, c⟫ = s * ⟪c, u x⟫ - ⟪c, equationError V s u id x⟫ := by
    intro x
    rw [real_inner_comm]
    simp only [residual, equationError, id, inner_add_right, inner_sub_right,
      real_inner_smul_right]
    ring
  simp_rw [hr]
  have hq : 0 ≤ P * (1 + ξ) / (1 + s * P) :=
    div_nonneg (mul_nonneg hP0.le (by linarith)) (by nlinarith [mul_nonneg hs hP0.le])
  refine (integral_sub_sq_le (hμ.memLp_two_of_hasPolyGrowth ((hasPolyGrowth_const s).mul hw0))
    (hμ.memLp_two_of_hasPolyGrowth ((hasPolyGrowth_const c).inner he))
    (a := s * (P * (1 + ξ) / (1 + s * P)) * ‖c‖) (b := ξ * ‖c‖)
    (by positivity) (by positivity) ?_ ?_).trans_eq (by ring)
  · calc ∫ x, (s * ⟪c, u x⟫) ^ 2 ∂μ = s ^ 2 * ∫ x, ⟪c, u x⟫ ^ 2 ∂μ := by
          simp_rw [mul_pow]; exact integral_const_mul _ _
      _ ≤ s ^ 2 * ((P * (1 + ξ) / (1 + s * P)) ^ 2 * ‖c‖ ^ 2) := by
          gcongr; exact integral_inner_sq_le hμ hiso hu hP hP0 hξ c
      _ = _ := by ring
  · rw [mul_pow]
    exact integral_inner_equationError_sq_le hμ hu c

/-- **The Hessian energy** `E ‖D²⟨c, u⟩‖_F² ≤ (1 + ξ)² ‖c‖²` for isotropic `μ` and `ξ ≥ 0`. -/
theorem integral_hessNormSq_le [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsDiscountedSteinSolution μ V s ξ u) (hξ : 0 ≤ ξ)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, hessNormSq (fun y ↦ ⟪c, u y⟫) x ∂μ ≤ (1 + ξ) ^ 2 * ‖c‖ ^ 2 := by
  have hs := hu.discount_nonneg
  have hw : HasPolyGrowth 3 (fun y ↦ ⟪c, u y⟫) :=
    hu.hasPolyGrowth.continuousLinearMap_comp (innerSL ℝ c)
  refine (hμ.integral_hessNormSq_le hw).trans ?_
  have hE := hμ.integral_inner_add_equationError_sq (hu.hasPolyGrowth.mono (by norm_num)) s c
  have h1 : 0 ≤ ∫ x, ⟪c, u x⟫ ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x, ‖gradient (fun y ↦ ⟪c, u y⟫) x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  have h3 := integral_inner_add_equationError_sq_le hμ hiso hu hξ c
  rw [mul_pow] at h3
  nlinarith [mul_nonneg hs h2, mul_nonneg (sq_nonneg s) h1]

/-- `E ⟨c, x - s u⟩² ≤ (1 + ξ²) ‖c‖²` for isotropic `μ`. -/
theorem integral_inner_sub_smul_sq_le (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    (hu : IsDiscountedSteinSolution μ V s ξ u) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, x - s • u x⟫ ^ 2 ∂μ ≤ (1 + ξ ^ 2) * ‖c‖ ^ 2 := by
  have hs := hu.discount_nonneg
  have hu2 := hu.hasPolyGrowth.mono (show 2 ≤ 3 by norm_num)
  have hw0 : HasPolyGrowth 0 (fun y ↦ ⟪c, u y⟫) :=
    (hu2.continuousLinearMap_comp (innerSL ℝ c)).mono (Nat.zero_le _)
  have he := hasPolyGrowth_equationError hμ.toIsConvexPotential s hu2
  have hX : HasPolyGrowth 0 (fun x : EuclideanSpace ℝ ι ↦ ⟪c, x⟫) :=
    ((hasPolyGrowth_const c).inner (hasPolyGrowth_id (k := 3))).mono (Nat.zero_le _)
  have hE : HasPolyGrowth 0 (fun x ↦ ⟪c, equationError V s u id x⟫) :=
    (hasPolyGrowth_const c).inner he
  have hXE : HasPolyGrowth 0 (fun x ↦ ⟪c, x + equationError V s u id x⟫) :=
    (hasPolyGrowth_const c).inner ((hasPolyGrowth_id).add he)
  have hpt : ∀ x, ⟪c, x - s • u x⟫ ^ 2 ≤ ⟪c, x⟫ ^ 2 + ⟪c, equationError V s u id x⟫ ^ 2 +
      2 * s ^ 2 * ⟪c, u x⟫ ^ 2 - 2 * s * (⟪c, x + equationError V s u id x⟫ * ⟪c, u x⟫) := by
    intro x
    rw [inner_sub_right, real_inner_smul_right, inner_add_right]
    nlinarith [sq_nonneg (s * ⟪c, u x⟫ - ⟪c, equationError V s u id x⟫)]
  have i1 := hμ.integrable_of_hasPolyGrowth (hX.pow 2)
  have i2 := hμ.integrable_of_hasPolyGrowth (hE.pow 2)
  have i3 := (hμ.integrable_of_hasPolyGrowth (hw0.pow 2)).const_mul (2 * s ^ 2)
  have i4 := (hμ.integrable_of_hasPolyGrowth (hXE.mul hw0)).const_mul (2 * s)
  have i0 : Integrable (fun x ↦ ⟪c, x - s • u x⟫ ^ 2) μ :=
    hμ.integrable_of_hasPolyGrowth (((hasPolyGrowth_const c).inner
      ((hasPolyGrowth_id).sub ((hu2.mono (Nat.zero_le _)).const_smul s))).pow 2)
  have i5 : Integrable (fun x ↦ ⟪c, x⟫ ^ 2 + ⟪c, equationError V s u id x⟫ ^ 2 +
      2 * s ^ 2 * ⟪c, u x⟫ ^ 2 - 2 * s * (⟪c, x + equationError V s u id x⟫ * ⟪c, u x⟫)) μ :=
    ((i1.fun_add i2).fun_add i3).sub i4
  have hint := integral_mono i0 i5 hpt
  rw [integral_sub ((i1.fun_add i2).fun_add i3) i4, integral_add (i1.fun_add i2) i3,
    integral_add i1 i2, integral_const_mul, integral_const_mul,
    IsSmoothLogConcave.integral_inner_add_equationError_mul hμ hu2 s c,
    hiso.integral_inner_sq] at hint
  have h1 := integral_inner_equationError_sq_le hμ hu c
  have h2 : 0 ≤ ∫ x, ‖gradient (fun y ↦ ⟪c, u y⟫) x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  nlinarith [mul_nonneg hs h2]

/-! ### The trace variance -/

/-- `‖D(x - s u) v‖ ≤ 2 ‖v‖`. -/
private theorem norm_fderiv_sub_smul_apply_le (hu : IsDiscountedSteinSolution μ V s ξ u)
    (x v : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fun y ↦ y - s • u y) x v‖ ≤ 2 * ‖v‖ := by
  have hs := hu.discount_nonneg
  have hd : DifferentiableAt ℝ u x := hu.hasPolyGrowth.1.differentiable (by norm_num) x
  have e : fderiv ℝ (fun y ↦ y - s • u y) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - s • fderiv ℝ u x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).fun_sub (hd.hasFDerivAt.fun_const_smul s)).fderiv
  have hDu : ‖fderiv ℝ u x v‖ ≤ s⁻¹ * ‖v‖ :=
    ((fderiv ℝ u x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hu.norm_fderiv_le x)
      (norm_nonneg v))
  rw [e]
  calc ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - s • fderiv ℝ u x) v‖
      ≤ ‖v‖ + s * ‖fderiv ℝ u x v‖ := by
        simpa [norm_smul, Real.norm_of_nonneg hs] using norm_sub_le v (s • fderiv ℝ u x v)
    _ ≤ ‖v‖ + s * (s⁻¹ * ‖v‖) := by gcongr
    _ ≤ 2 * ‖v‖ := by
        rcases hs.eq_or_lt with h | h
        · rw [← h, zero_mul]; linarith [norm_nonneg v]
        · rw [← mul_assoc, mul_inv_cancel₀ h.ne']; linarith

/-- `‖∇ ⟪B x, x - s u⟫‖ ≤ ‖B (x - s u)‖ + 2 ‖B x‖`. -/
private theorem norm_gradient_quad_le (hu : IsDiscountedSteinSolution μ V s ξ u) {m : ℕ}
    (c : Fin m → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ‖gradient (fun y ↦ ⟪gramVec c y, y - s • u y⟫) x‖ ≤
      ‖gramVec c (x - s • u x)‖ + 2 * ‖gramVec c x‖ := by
  have hz : DifferentiableAt ℝ (fun y ↦ y - s • u y) x := differentiableAt_id.fun_sub
    ((hu.hasPolyGrowth.1.differentiable (by norm_num) x).fun_const_smul s)
  rw [norm_gradient_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_inner_apply ℝ (gramVec c).differentiableAt hz, ContinuousLinearMap.fderiv,
    Real.norm_eq_abs, inner_gramVec_comm v]
  calc |⟪gramVec c x, fderiv ℝ (fun y ↦ y - s • u y) x v⟫ + ⟪v, gramVec c (x - s • u x)⟫|
      ≤ ‖gramVec c x‖ * (2 * ‖v‖) + ‖v‖ * ‖gramVec c (x - s • u x)‖ :=
        (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_fderiv_sub_smul_apply_le hu x v) (norm_nonneg _)))
          (abs_real_inner_le_norm _ _))
    _ = _ := by ring

/-- `E ‖B (X - s u)‖² ≤ (1 + ξ²) ‖B‖_F²` for isotropic `μ`. -/
private theorem integral_norm_gramVec_sub_smul_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsDiscountedSteinSolution μ V s ξ u) {m : ℕ}
    {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι} (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    ∫ x, ‖gramVec c (x - s • u x)‖ ^ 2 ∂μ ≤ (1 + ξ ^ 2) * ∑ i, ∑ j, B i j ^ 2 := by
  have hz : HasPolyGrowth 0 (fun y ↦ y - s • u y) :=
    (hasPolyGrowth_id).sub
      ((hu.hasPolyGrowth.mono (Nat.zero_le _)).const_smul s)
  simp_rw [norm_gramVec_sq hc]
  rw [integral_finsetSum _ fun i _ ↦ hμ.integrable_of_hasPolyGrowth ((HasPolyGrowth.sum _
    fun j _ ↦ (hasPolyGrowth_const _).mul (hasPolyGrowth_apply hz j)).pow 2)]
  calc ∑ i, ∫ x, (∑ j, B j i * (x - s • u x) j) ^ 2 ∂μ ≤ ∑ i, (1 + ξ ^ 2) * ∑ j, B j i ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := integral_inner_sub_smul_sq_le hμ hiso hu (WithLp.toLp 2 (fun j ↦ B j i))
        rw [EuclideanSpace.real_norm_sq_eq] at h
        simpa [inner_eq_sum] using h
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- `E ‖∇ ⟪B x, x - s u⟫‖² ≤ ((√(1 + ξ²) + 2) ‖B‖_F)²` for isotropic `μ`. -/
private theorem integral_norm_gradient_quad_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsDiscountedSteinSolution μ V s ξ u) {m : ℕ}
    {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι} (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    ∫ x, ‖gradient (fun y ↦ ⟪gramVec c y, y - s • u y⟫) x‖ ^ 2 ∂μ ≤
      ((√(1 + ξ ^ 2) + 2) * √(∑ i, ∑ j, B i j ^ 2)) ^ 2 := by
  have hz : HasPolyGrowth 3 (fun y ↦ y - s • u y) :=
    hasPolyGrowth_id.sub (hu.hasPolyGrowth.const_smul s)
  have hG : HasPolyGrowth 3 (gramVec c) := ContinuousLinearMap.hasPolyGrowth (gramVec c)
  have hGz : HasPolyGrowth 0 (fun x ↦ ‖gramVec c (x - s • u x)‖) := by
    simpa using ((hz.continuousLinearMap_comp (gramVec c)).mono (Nat.zero_le _)).norm_pow 1
  have hGx : HasPolyGrowth 0 (fun x ↦ 2 * ‖gramVec c x‖) :=
    (hasPolyGrowth_const _).mul (by simpa using (hG.mono (Nat.zero_le _)).norm_pow 1)
  have hQ : HasPolyGrowth 1 (fun y ↦ ⟪gramVec c y, y - s • u y⟫) :=
    (hG.inner hz).mono (by norm_num)
  have hS0 : 0 ≤ ∑ i, ∑ j, B i j ^ 2 := by positivity
  calc ∫ x, ‖gradient (fun y ↦ ⟪gramVec c y, y - s • u y⟫) x‖ ^ 2 ∂μ
      ≤ ∫ x, (‖gramVec c (x - s • u x)‖ + 2 * ‖gramVec c x‖) ^ 2 ∂μ :=
        integral_mono (hμ.integrable_of_hasPolyGrowth ((hQ.gradient (k := 0)).norm_pow 2))
          (hμ.integrable_of_hasPolyGrowth ((hGz.add hGx).pow 2))
          fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_quad_le hu c x) 2
    _ ≤ (√(1 + ξ ^ 2) * √(∑ i, ∑ j, B i j ^ 2) + 2 * √(∑ i, ∑ j, B i j ^ 2)) ^ 2 := by
        refine integral_add_sq_le (hμ.memLp_two_of_hasPolyGrowth hGz)
          (hμ.memLp_two_of_hasPolyGrowth hGx)
          (by positivity) (by positivity) ?_ ?_
        · rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hS0]
          exact integral_norm_gramVec_sub_smul_sq_le hμ hiso hu hc
        · simp_rw [mul_pow]
          rw [integral_const_mul, integral_norm_gramVec_sq hμ hiso hc, Real.sq_sqrt hS0]
    _ = _ := by ring

/-- `E ⟪B X, X - s u⟫ g ≤ √P (√(1 + ξ²) + 2) ‖B‖_F (E g²)^{1/2}` for centered `g`, by the
Poincaré inequality for `⟪B x, x - s u⟫`. -/
private theorem integral_quad_mul_le (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    (hu : IsDiscountedSteinSolution μ V s ξ u) (hP : HasPoincareConst μ P) (hP0 : 0 ≤ P)
    {m : ℕ} {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι}
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : HasPolyGrowth 0 g) (hgi : ∫ x, g x ∂μ = 0) :
    ∫ x, ⟪gramVec c x, x - s • u x⟫ * g x ∂μ ≤
      √P * ((√(1 + ξ ^ 2) + 2) * √(∑ i, ∑ j, B i j ^ 2)) * √(∫ x, g x ^ 2 ∂μ) := by
  have := hμ.isProbabilityMeasure
  obtain ⟨Q, hQd⟩ : ∃ Q : EuclideanSpace ℝ ι → ℝ, Q = fun y ↦ ⟪gramVec c y, y - s • u y⟫ :=
    ⟨_, rfl⟩
  have hQ : HasPolyGrowth 1 Q := hQd ▸ ((ContinuousLinearMap.hasPolyGrowth (gramVec c)).inner
    ((hasPolyGrowth_id (k := 3)).sub (hu.hasPolyGrowth.const_smul s))).mono (by norm_num)
  have hQ0 := hQ.mono (Nat.zero_le _)
  have hQx : ∀ x, ⟪gramVec c x, x - s • u x⟫ = Q x := fun x ↦ by rw [hQd]
  simp_rw [hQx]
  set EQ := ∫ y, Q y ∂μ
  have e : ∫ x, Q x * g x ∂μ = ∫ x, (Q x - EQ) * g x ∂μ := by
    rw [show (fun x ↦ (Q x - EQ) * g x) = fun x ↦ Q x * g x - EQ * g x from
      funext fun x ↦ by ring, integral_sub (hμ.integrable_of_hasPolyGrowth (hQ0.mul hg))
      ((hμ.integrable_of_hasPolyGrowth hg).const_mul _), integral_const_mul, hgi, mul_zero,
      sub_zero]
  rw [e]
  refine (integral_mul_le_sqrt (hμ.memLp_two_of_hasPolyGrowth (hQ0.sub (hasPolyGrowth_const _)))
    (hμ.memLp_two_of_hasPolyGrowth hg)).trans ?_
  gcongr
  rw [← variance_eq_integral (hQ.continuous).aemeasurable]
  calc √(variance Q μ) ≤ √(P * ∫ x, ‖gradient Q x‖ ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt (hP.variance_le_of_hasPolyGrowth (hμ.integrable_norm_pow 2) hQ)
    _ ≤ √(P * ((√(1 + ξ ^ 2) + 2) * √(∑ i, ∑ j, B i j ^ 2)) ^ 2) := by
        gcongr
        rw [hQd]
        exact integral_norm_gradient_quad_sq_le hμ hiso hu hc
    _ = _ := by rw [Real.sqrt_mul hP0, Real.sqrt_sq (by positivity)]

/-- `E ⟪B X, e⟫² ≤ ((3/16) √P ‖B‖_F)²` for `P ≥ 1` and `0 ≤ ξ ≤ 1/16`. -/
private theorem integral_inner_gramVec_equationError_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsDiscountedSteinSolution μ V s ξ u) (hP : HasPoincareConst μ P)
    (hP1 : 1 ≤ P) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 16) {m : ℕ} {B : Matrix ι ι ℝ}
    {c : Fin m → EuclideanSpace ℝ ι} (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    ∫ x, ⟪gramVec c x, equationError V s u id x⟫ ^ 2 ∂μ ≤
      (3 / 16 * √P * √(∑ i, ∑ j, B i j ^ 2)) ^ 2 := by
  have hS0 : 0 ≤ ∑ i, ∑ j, B i j ^ 2 := by positivity
  have h5 : √(1 + 4 * P) ≤ 5 * P :=
    (Real.sqrt_le_sqrt (by nlinarith : 1 + 4 * P ≤ (5 * P) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  calc ∫ x, ⟪gramVec c x, equationError V s u id x⟫ ^ 2 ∂μ
      ≤ √(1 + 4 * P) * (∑ i, ∑ j, B i j ^ 2) * ξ ^ 2 :=
        integral_inner_gramVec_sq_le hμ hc (by linarith)
          (have := hμ.isProbabilityMeasure; hP.integral_inner_pow_four_le hiso)
          (hasPolyGrowth_equationError hμ.toIsConvexPotential s
            (hu.hasPolyGrowth.mono (by norm_num)))
          hu.integral_norm_equationError_pow_le
    _ ≤ (5 * P * ∑ i, ∑ j, B i j ^ 2) * (1 / 16) ^ 2 := by
        gcongr
    _ ≤ _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hS0]
        nlinarith

/-- `∑ᵢⱼ Bᵢⱼ vᵢ xⱼ = ⟪B x, v⟫`. -/
private theorem sum_mul_mul_eq_inner {m : ℕ} {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι}
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) (v x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, B i j * v i * x j = ⟪gramVec c x, v⟫ := by
  rw [sum_mul_mul_eq hc, inner_gramVec]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `∑ᵢⱼ Bᵢⱼ (xᵢ - s uᵢ) xⱼ = ⟪B x, x - s u⟫`. -/
private theorem sum_mul_sub_smul_mul_eq {m : ℕ} {B : Matrix ι ι ℝ}
    {c : Fin m → EuclideanSpace ℝ ι} (hc : ∀ i j, B i j = ∑ k, c k i * c k j) (s : ℝ)
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, B i j * (x i - s * u x i) * x j = ⟪gramVec c x, x - s • u x⟫ := by
  have h := sum_mul_mul_eq_inner hc (x - s • u x) x
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
  exact h

/-- `∑ᵢⱼₖ Bᵢⱼ xⱼ Hᵢₖ vₖ = ⟪B x, Du v⟫`. -/
private theorem sum_mul_jacobian_mul_eq [DecidableEq ι] {m : ℕ} {B : Matrix ι ι ℝ}
    {c : Fin m → EuclideanSpace ℝ ι} (hc : ∀ i j, B i j = ∑ k, c k i * c k j)
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, ∑ k, B i j * x j * jacobian u x i k * v k = ⟪gramVec c x, fderiv ℝ u x v⟫ := by
  rw [← sum_mul_mul_eq_inner hc]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [IsSmoothLogConcave.fderiv_apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- From `Y ≤ a √Y + d`: `Y ≤ a² + 2 d`. -/
private theorem le_sq_add_of_le_mul_sqrt {Y a d : ℝ} (hY : 0 ≤ Y) (h : Y ≤ a * √Y + d) :
    Y ≤ a ^ 2 + 2 * d := by
  have := Real.sq_sqrt hY
  nlinarith [sq_nonneg (√Y - a)]

/-- **The trace variance** `Var Tr (B Du) ≤ 8 (P/η) ζ^{1/2}` for `B ≥ 0` with `Tr B ≤ 1` and
`B ≤ ζ I`, for isotropic `μ` with Poincaré constant `P ≥ 1`, `0 < η ≤ 1/2`, and a discounted Stein
solution with discount `η/P` and error `η²/4`. -/
theorem variance_trace_le [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) {η : ℝ} (hu : IsDiscountedSteinSolution μ V (η / P) (η ^ 2 / 4) u)
    (hP : HasPoincareConst μ P) (hP1 : 1 ≤ P) (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    {B : Matrix ι ι ℝ} {ζ : ℝ} (hB : B.PosSemidef) (htr : B.trace ≤ 1) (hζ : 0 ≤ ζ)
    (hBζ : (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef) :
    variance (fun x ↦ (B * jacobian u x).trace) μ ≤ 8 * (P / η) * ζ ^ (1 / 2 : ℝ) := by
  have := hμ.isProbabilityMeasure
  have hP0 : 0 < P := by linarith
  have hK : 2 * P ≤ P / η := by rw [le_div_iff₀ hη]; nlinarith
  have hξ0 : (0 : ℝ) ≤ η ^ 2 / 4 := by positivity
  have hξ1 : η ^ 2 / 4 ≤ 1 / 16 := by nlinarith
  obtain ⟨m, c, hc⟩ := exists_gram hB
  obtain ⟨hS1, hS2⟩ := sum_sq_le_sqrt hc hBζ htr hζ
  have hb : 0 ≤ B.trace := by rw [trace_eq hc]; positivity
  have hud : Differentiable ℝ u := hu.hasPolyGrowth.1.differentiable (by norm_num)
  have hid := IsSmoothLogConcave.variance_trace_eq hμ hu.hasPolyGrowth (η / P)
    hB.isHermitian.isSymm
  obtain ⟨F, hF⟩ : ∃ F : EuclideanSpace ℝ ι → ℝ,
      F = fun y ↦ ∑ k, ⟪c k, gradient (fun z ↦ ⟪c k, u z⟫) y⟫ := ⟨_, rfl⟩
  have hFx : ∀ x, (B * jacobian u x).trace = F x := fun x ↦ by
    rw [hF]; exact trace_mul_jacobian_eq hc hud x
  simp_rw [hFx] at hid ⊢
  have hFpg : HasPolyGrowth 2 F := hF ▸ HasPolyGrowth.sum _ fun k _ ↦
    (hasPolyGrowth_const (c k)).inner
      ((hu.hasPolyGrowth.continuousLinearMap_comp (innerSL ℝ (c k))).gradient)
  set mF := ∫ y, F y ∂μ
  simp_rw [sum_mul_sub_smul_mul_eq hc, sum_mul_mul_eq_inner hc,
    sum_mul_jacobian_mul_eq hc] at hid
  have hg : HasPolyGrowth 0 (fun x ↦ F x - mF) :=
    (hFpg.sub (hasPolyGrowth_const _)).mono (Nat.zero_le _)
  have hgi : ∫ x, (F x - mF) ∂μ = 0 := by
    rw [integral_sub (hμ.integrable_of_hasPolyGrowth (hFpg.mono (Nat.zero_le _)))
      (integrable_const _)]
    simp [mF]
  have hvar : variance (fun x ↦ F x) μ = ∫ x, (F x - mF) ^ 2 ∂μ :=
    variance_eq_integral (hFpg.continuous).aemeasurable
  have hY0 : 0 ≤ ∫ x, (F x - mF) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hT1 := integral_quad_mul_le hμ hiso hu hP hP0.le hc hg hgi
  have hT2 : ∫ x, ⟪gramVec c x, equationError V (η / P) u id x⟫ * (F x - mF) ∂μ ≤
      3 / 16 * √P * √(∑ i, ∑ j, B i j ^ 2) * √(∫ x, (F x - mF) ^ 2 ∂μ) := by
    refine (integral_mul_le_sqrt (hμ.memLp_two_of_hasPolyGrowth
      ((gramVec c).hasPolyGrowth.inner (hasPolyGrowth_equationError hμ.toIsConvexPotential (η / P)
        (hu.hasPolyGrowth.mono (by norm_num))))) (hμ.memLp_two_of_hasPolyGrowth hg)).trans ?_
    gcongr
    exact (Real.sqrt_le_sqrt (integral_inner_gramVec_equationError_sq_le hμ hiso hu hP hP1
      hξ0 hξ1 hc)).trans_eq (Real.sqrt_sq (by positivity))
  have hT3 := neg_integral_inner_gramVec_le hμ hiso hc hu.hasPolyGrowth hu.norm_fderiv_le hξ0
    (integral_hessNormSq_le hμ hiso hu hξ0)
  rw [← hF, inv_div] at hT3
  have hYe := hvar.symm.trans hid
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = ∫ x, (F x - mF) ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = √(∑ i, ∑ j, B i j ^ 2) := ⟨_, rfl⟩
  rw [← hYd, ← hSd] at hT1 hT2
  rw [← hSd] at hT3 hS2
  rw [← hYd] at hvar hY0 hYe
  have hsq : √(1 + (η ^ 2 / 4) ^ 2) ≤ 17 / 16 := by
    have : (η ^ 2 / 4) ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hξ0 hξ1 2
    exact (Real.sqrt_le_sqrt (by nlinarith : 1 + (η ^ 2 / 4) ^ 2 ≤ (17 / 16) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hS0 : 0 ≤ S := hSd ▸ Real.sqrt_nonneg _
  have hPSY : 0 ≤ √P * S * √Y := by positivity
  have hSb : 0 ≤ S * B.trace := mul_nonneg hS0 hb
  have h1 : √P * ((√(1 + (η ^ 2 / 4) ^ 2) + 2) * S) * √Y ≤ (17 / 16 + 2) * (√P * S * √Y) := by
    rw [show √P * ((√(1 + (η ^ 2 / 4) ^ 2) + 2) * S) * √Y =
      (√(1 + (η ^ 2 / 4) ^ 2) + 2) * (√P * S * √Y) by ring]
    gcongr
  have h2 : P / η * ((1 + η ^ 2 / 4) * S * B.trace) ≤ P / η * (17 / 16 * (S * B.trace)) := by
    rw [show (1 + η ^ 2 / 4) * S * B.trace = (1 + η ^ 2 / 4) * (S * B.trace) by ring]
    gcongr
    linarith
  have hY : Y ≤ 13 / 4 * √P * S * √Y + P / η * (17 / 16 * (S * B.trace)) := by linarith
  have hfin := le_sq_add_of_le_mul_sqrt hY0 hY
  rw [hvar, ← Real.sqrt_eq_rpow]
  have hPS : (13 / 4 * √P * S) ^ 2 = 169 / 16 * P * ∑ i, ∑ j, B i j ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le, hSd, Real.sq_sqrt (by positivity)]; ring
  rw [hPS] at hfin
  have hz := Real.sqrt_nonneg ζ
  have hK0 : 0 ≤ P / η := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hS1 hP0.le, mul_le_mul_of_nonneg_left hS2 hK0,
    mul_le_mul_of_nonneg_right hK hz]

end LogConcave.IsDiscountedSteinSolution

namespace IsSmoothLogConcave

/-- **The discounted Stein pair**: for isotropic `μ` with Poincaré constant `P ≥ 1` and
`0 < η ≤ 1/2` there is `u` of polynomial growth through order three with `‖Du‖ ≤ P/η`, whose
residual `r = x + 𝓛_V u` has `E ⟨r, c⟩² ≤ η² ‖c‖²`, and with `Var Tr (B Du) ≤ 8 (P/η) ζ^{1/2}` for
`B ≥ 0` with `Tr B ≤ 1` and `B ≤ ζ I`. -/
theorem exists_stein_pair_of_hasPoincareConst [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hP : HasPoincareConst μ P) (hP1 : 1 ≤ P) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) :
    ∃ u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, HasPolyGrowth 3 u ∧
      (∀ x, ‖fderiv ℝ u x‖ ≤ P / η) ∧
      (∀ c, ∫ x, ⟪residual V u x, c⟫ ^ 2 ∂μ ≤ η ^ 2 * ‖c‖ ^ 2) ∧
      ∀ (B : Matrix ι ι ℝ) (ζ : ℝ), B.PosSemidef → B.trace ≤ 1 → 0 ≤ ζ →
        (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef →
          variance (fun x ↦ (B * jacobian u x).trace) μ ≤ 8 * (P / η) * ζ ^ (1 / 2 : ℝ) := by
  have hP0 : 0 < P := by linarith
  have hξ : 0 < η ^ 2 / 4 := by positivity
  obtain ⟨a, h, n, -, -, -, hu⟩ :=
    hμ.exists_isDiscountedSteinSolution hiso.integral_id (div_pos hη hP0) hξ
  refine ⟨_, hu.hasPolyGrowth, fun x ↦ (hu.norm_fderiv_le x).trans_eq (inv_div η P),
    fun c ↦ ?_, fun B ζ hB htr hζ hBζ ↦
      LogConcave.IsDiscountedSteinSolution.variance_trace_le hμ hiso hu hP hP1 hη hη1 hB htr hζ
        hBζ⟩
  refine (LogConcave.IsDiscountedSteinSolution.integral_inner_residual_sq_le hμ hiso hu hP hP0
    hξ.le c).trans ?_
  rw [div_mul_cancel₀ η hP0.ne']
  have h1 : η * (1 + η ^ 2 / 4) / (1 + η) ≤ η - η ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg η) (by linarith : (0 : ℝ) ≤ 3 / 2 - η)]
  have h0 : 0 ≤ η * (1 + η ^ 2 / 4) / (1 + η) + η ^ 2 / 4 := by positivity
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (by linarith) 2) (by positivity)

end IsSmoothLogConcave

end ProbabilityTheory
