/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingProjectionL2

/-!
# Discrete Malliavin calculus on `L²`: gradient, divergence, number operator, Clark formula

Let `ι` be finite, `Ω_i` arbitrary measurable spaces, `μ_i` probability measures and
`P = ⨂_i μ_i` (`Measure.pi`). On `Lp ℝ 2 P` we bundle, as continuous linear maps,

* the gradient `D_a = id - E_{{a}}` (`gradL2`), where `E_{{a}} = condOnL2 μ {a}` integrates out
  the coordinate `a`, i.e. `D_a F = F - E[F | X_b, b ≠ a]`;
* the gradient of `F` as a process `(D_a F)_a : ι → L²` (`gradVecL2`);
* the divergence of a process `u : ι → L²`, `δ u = ∑_a D_a u_a` (`divL2`);
* the number operator `L = ∑_a D_a` (`numberOpL2`), the nonnegative operator `δD` (the number
  operator of Malliavin calculus is often defined as `-δD`, with the opposite sign).

The Hoeffding components are those of W. Hoeffding, *A class of statistics with asymptotically
normal distribution*, Ann. Math. Statist. 19 (1948) 293–325, doi:10.1214/aoms/1177730196. For
the discrete gradient and the Clark formula on Bernoulli sequences, see N. Privault, *Stochastic
analysis of Bernoulli processes*, Probab. Surveys 5 (2008) 435–483, doi:10.1214/08-PS139, and
*Stochastic Analysis in Discrete and Continuous Settings*, Lecture Notes in Math. 1982 (2009),
doi:10.1007/978-3-642-02380-4. The Clark formula for Brownian functionals is J. M. C. Clark,
*The representation of functionals of Brownian motion by stochastic integrals*, Ann. Math.
Statist. 41 (1970) 1282–1295, doi:10.1214/aoms/1177696903. The variance bound is B. Efron,
C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981) 586–596,
doi:10.1214/aos/1176345462.

## Main results

* `isStarProjection_gradL2`: `D_a` is an orthogonal projection.
* `sum_inner_gradL2`, `sum_integral_gradL2_mul`: **integration by parts**,
  `∑_a E[D_a F · u_a] = E[F · δ u]`.
* `divL2_comp_gradVecL2`: `δ D = L`.
* `gradL2_hoeffdingL2`, `numberOpL2_hoeffdingL2`, `numberOpL2_eq_sum`: `D_a π_S = 1_{a ∈ S} π_S`,
  `L π_S = |S| π_S` and `L = ∑_S |S| π_S`.
* `clark_formula`, `clark_formula'`: for `ι = Fin n`, **the Clark formula**
  `F = E[F] + ∑_a E[D_a F | X_b, b ≤ a] = E[F] + ∑_a D_a E[F | X_b, b ≤ a]` in `L²`.
* `norm_sq_eq_clark`, `norm_sq_sub_sq_integral_le`: the terms are orthogonal, so
  `‖F‖² = E[F]² + ∑_a ‖E[D_a F | X_b, b ≤ a]‖²`, and Efron–Stein `Var F ≤ ∑_a ‖D_a F‖²`.
* `clark_formula_condExp`: the Clark formula for `F ∈ L²` as functions, a.e., with Mathlib's
  `condExp` and `Filtration.piLE`.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory.ProductMalliavin

namespace ProbabilityTheory.ProductMalliavin

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [Fintype ι]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- The gradient `D_a = id - E_{{a}}` on `L²`. -/
noncomputable def gradL2 (a : ι) : Lp ℝ 2 (Measure.pi μ) →L[ℝ] Lp ℝ 2 (Measure.pi μ) :=
  ContinuousLinearMap.id ℝ _ - condOnL2 μ {a}

/-- The number operator `L = ∑_a D_a` on `L²`. -/
noncomputable def numberOpL2 : Lp ℝ 2 (Measure.pi μ) →L[ℝ] Lp ℝ 2 (Measure.pi μ) :=
  ∑ a, gradL2 μ a

/-- The gradient `F ↦ (D_a F)_a` as a map into the processes `ι → L²`. -/
noncomputable def gradVecL2 : Lp ℝ 2 (Measure.pi μ) →L[ℝ] (ι → Lp ℝ 2 (Measure.pi μ)) :=
  ContinuousLinearMap.pi (gradL2 μ)

/-- The divergence `δ u = ∑_a D_a u_a` of a process `u : ι → L²`. -/
noncomputable def divL2 : (ι → Lp ℝ 2 (Measure.pi μ)) →L[ℝ] Lp ℝ 2 (Measure.pi μ) :=
  ∑ a, gradL2 μ a ∘L ContinuousLinearMap.proj a

variable {μ}

/-- `gradL2` is `grad` almost everywhere. -/
theorem gradL2_ae_eq [DecidableEq ι] (a : ι) (F : Lp ℝ 2 (Measure.pi μ)) :
    gradL2 μ a F =ᵐ[Measure.pi μ] grad μ a F := by
  filter_upwards [Lp.coeFn_sub (ContinuousLinearMap.id ℝ _ F) (condOnL2 μ {a} F),
    condOnL2_ae_eq {a} F] with x h1 h2
  simp only [gradL2, _root_.sub_apply, ContinuousLinearMap.id_apply] at h1 ⊢
  rw [h1, Pi.sub_apply, h2, grad, Pi.sub_apply]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `⟪D_a F, G⟫ = ⟪F, D_a G⟫`. -/
theorem inner_gradL2_left (a : ι) (F G : Lp ℝ 2 (Measure.pi μ)) :
    inner ℝ (gradL2 μ a F) G = inner ℝ F (gradL2 μ a G) := by
  simp only [gradL2, _root_.sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    inner_sub_right, inner_condOnL2_left]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `D_a` is self-adjoint. -/
theorem isSelfAdjoint_gradL2 (a : ι) : IsSelfAdjoint (gradL2 μ a) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun F G => by
    simpa only [ContinuousLinearMap.coe_coe] using inner_gradL2_left a F G

/-- `D_a D_a = D_a`. -/
theorem gradL2_comp_gradL2 (a : ι) : gradL2 μ a ∘L gradL2 μ a = gradL2 μ a := by
  classical
  ext1 F
  have h := congrArg (fun A => A F) (condOnL2_comp_condOnL2 (μ := μ) {a} {a})
  simp only [ContinuousLinearMap.comp_apply, union_self] at h
  simp only [gradL2, ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, map_sub, h, sub_self, sub_zero]

/-- `D_a` is an orthogonal projection. -/
theorem isStarProjection_gradL2 (a : ι) : IsStarProjection (gradL2 μ a) :=
  ⟨gradL2_comp_gradL2 a, isSelfAdjoint_gradL2 a⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Integration by parts**: `∑_a ⟪D_a F, u_a⟫ = ⟪F, δ u⟫`. -/
theorem sum_inner_gradL2 (F : Lp ℝ 2 (Measure.pi μ)) (u : ι → Lp ℝ 2 (Measure.pi μ)) :
    ∑ a, inner ℝ (gradL2 μ a F) (u a) = inner ℝ F (divL2 μ u) := by
  simp only [divL2, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, inner_sum, inner_gradL2_left]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Integration by parts**, with integrals: `∑_a E[D_a F · u_a] = E[F · δ u]`. -/
theorem sum_integral_gradL2_mul (F : Lp ℝ 2 (Measure.pi μ)) (u : ι → Lp ℝ 2 (Measure.pi μ)) :
    ∑ a, ∫ x, gradL2 μ a F x * u a x ∂Measure.pi μ =
      ∫ x, F x * divL2 μ u x ∂Measure.pi μ := by
  have h := sum_inner_gradL2 F u
  simp only [L2.inner_def, Real.inner_apply] at h
  simpa only [mul_comm] using h

/-- `δ D = L`. -/
theorem divL2_comp_gradVecL2 : divL2 μ ∘L gradVecL2 μ = numberOpL2 μ := by
  ext1 F
  simp only [divL2, numberOpL2, gradVecL2, ContinuousLinearMap.comp_apply,
    _root_.sum_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [← ContinuousLinearMap.comp_apply, gradL2_comp_gradL2]


/-- `E_∅ = id`. -/
theorem condOnL2_empty : condOnL2 μ ∅ = ContinuousLinearMap.id ℝ (Lp ℝ 2 (Measure.pi μ)) := by
  classical
  ext1 F
  refine Lp.ext ?_
  filter_upwards [condOnL2_ae_eq ∅ F] with x hx
  rw [hx, condOn_empty, ContinuousLinearMap.id_apply]

/-- `E_ι F = E[F]`, the constant function. -/
theorem condOnL2_univ (F : Lp ℝ 2 (Measure.pi μ)) :
    condOnL2 μ univ F = Lp.const 2 (Measure.pi μ) (∫ x, F x ∂Measure.pi μ) := by
  classical
  refine Lp.ext ?_
  filter_upwards [condOnL2_ae_eq univ F, Lp.coeFn_const 2 (Measure.pi μ)
    (∫ x, F x ∂Measure.pi μ)] with x hx h2
  rw [hx, condOn_univ, h2, Function.const_apply]

/-- `E_S` and `E_T` commute. -/
theorem condOnL2_comp_condOnL2_comm (S T : Finset ι) :
    condOnL2 μ S ∘L condOnL2 μ T = condOnL2 μ T ∘L condOnL2 μ S := by
  classical
  rw [condOnL2_comp_condOnL2, condOnL2_comp_condOnL2, union_comm]

/-- `D_a` commutes with `E_T`. -/
theorem gradL2_comp_condOnL2 (a : ι) (T : Finset ι) :
    gradL2 μ a ∘L condOnL2 μ T = condOnL2 μ T ∘L gradL2 μ a := by
  rw [gradL2, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    condOnL2_comp_condOnL2_comm, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- `D_a π_S = π_S` if `a ∈ S`, and `0` otherwise. -/
theorem gradL2_hoeffdingL2 [DecidableEq ι] (a : ι) (S : Finset ι) (F : Lp ℝ 2 (Measure.pi μ)) :
    gradL2 μ a (hoeffdingL2 μ S F) = if a ∈ S then hoeffdingL2 μ S F else 0 := by
  have hF := (Lp.memLp F).integrable one_le_two
  have h1 : grad μ a (hoeffdingL2 μ S F) =ᵐ[Measure.pi μ] grad μ a (hoeffding μ S F) := by
    filter_upwards [hoeffdingL2_ae_eq S F,
      condOn_congr_ae (hoeffdingL2_ae_eq S F) {a}] with x h h'
    simp only [grad, Pi.sub_apply, h, h']
  refine Lp.ext ?_
  have h2 := (gradL2_ae_eq a (hoeffdingL2 μ S F)).trans (h1.trans (grad_hoeffding_ae hF a S))
  split_ifs at h2 ⊢ with ha
  · exact h2.trans (hoeffdingL2_ae_eq S F).symm
  · exact h2.trans (Lp.coeFn_zero ℝ 2 (Measure.pi μ)).symm

/-- **The chaos of the number operator**: `L π_S = |S| π_S`. -/
theorem numberOpL2_hoeffdingL2 [DecidableEq ι] (S : Finset ι) (F : Lp ℝ 2 (Measure.pi μ)) :
    numberOpL2 μ (hoeffdingL2 μ S F) = (#S : ℝ) • hoeffdingL2 μ S F := by
  simp only [numberOpL2, _root_.sum_apply, gradL2_hoeffdingL2]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Nat.cast_smul_eq_nsmul]

/-- `condOnL2 μ S F` is Mathlib's conditional expectation given `X_j, j ∉ S`. -/
theorem condOnL2_ae_eq_condExp (S : Finset ι) (F : Lp ℝ 2 (Measure.pi μ)) :
    condOnL2 μ S F =ᵐ[Measure.pi μ] (Measure.pi μ)[F | sigmaOutside Ω S] := by
  classical
  exact (condOnL2_ae_eq S F).trans (condOn_ae_eq_condExp ((Lp.memLp F).integrable one_le_two) S)

omit [Fintype ι] [∀ i, IsProbabilityMeasure (μ i)] in
/-- The σ-algebra generated by the coordinates `j` with `p j` only depends on the predicate. -/
theorem comap_restrict_congr {p q : ι → Prop} (h : ∀ j, p j ↔ q j) :
    MeasurableSpace.comap (fun (x : ∀ i, Ω i) (j : Subtype p) => x j) MeasurableSpace.pi =
      MeasurableSpace.comap (fun (x : ∀ i, Ω i) (j : Subtype q) => x j) MeasurableSpace.pi := by
  have key : ∀ {p q : ι → Prop}, (∀ j, p j → q j) →
      MeasurableSpace.comap (fun (x : ∀ i, Ω i) (j : Subtype p) => x j) MeasurableSpace.pi ≤
        MeasurableSpace.comap (fun (x : ∀ i, Ω i) (j : Subtype q) => x j) MeasurableSpace.pi := by
    intro p q h
    have he : Measurable
        (fun (y : ∀ j : Subtype q, Ω j) (j : Subtype p) => y ⟨j, h j j.property⟩) :=
      Measurable.of_eval fun j => measurable_pi_apply _
    rw [show (fun (x : ∀ i, Ω i) (j : Subtype p) => x j) =
        (fun (y : ∀ j : Subtype q, Ω j) (j : Subtype p) => y ⟨j, h j j.property⟩) ∘
          (fun (x : ∀ i, Ω i) (j : Subtype q) => x j) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono he.comap_le
  exact le_antisymm (key fun j => (h j).1) (key fun j => (h j).2)

/-- **Spectral decomposition of the number operator**: `L = ∑_S |S| π_S`. -/
theorem numberOpL2_eq_sum [DecidableEq ι] : numberOpL2 μ = ∑ S, (#S : ℝ) • hoeffdingL2 μ S := by
  ext1 F
  conv_lhs => rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) F, ← sum_hoeffdingL2 (μ := μ)]
  simp only [_root_.sum_apply, map_sum, numberOpL2_hoeffdingL2, _root_.smul_apply]


section Clark

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- The coordinates from `k` on. -/
private def finFrom (n k : ℕ) : Finset (Fin n) := univ.filter fun i => k ≤ (i : ℕ)

private theorem Ioi_eq_finFrom (a : Fin n) : Ioi a = finFrom n (a + 1) := by
  ext i
  simp only [mem_Ioi, finFrom, mem_filter, mem_univ, true_and, Fin.lt_def]
  omega

private theorem Ioi_union_eq_finFrom (a : Fin n) : Ioi a ∪ {a} = finFrom n a := by
  ext i
  simp only [mem_union, mem_Ioi, mem_singleton, finFrom, mem_filter, mem_univ, true_and,
    Fin.lt_def, Fin.ext_iff]
  omega

/-- **The Clark formula**, for `n` independent coordinates in `L²`:
`F = E[F] + ∑_a E[D_a F | X_b, b ≤ a]`. Here `E[· | X_b, b ≤ a] = E_{(a, n)}` integrates out
the coordinates after `a`. -/
theorem clark_formula (F : Lp ℝ 2 (Measure.pi μ)) :
    F = Lp.const 2 (Measure.pi μ) (∫ x, F x ∂Measure.pi μ) +
      ∑ a, condOnL2 μ (Ioi a) (gradL2 μ a F) := by
  have key : ∀ a : Fin n, condOnL2 μ (Ioi a) (gradL2 μ a F) =
      condOnL2 μ (finFrom n (a + 1)) F - condOnL2 μ (finFrom n a) F := by
    intro a
    have h := congrArg (fun A => A F) (condOnL2_comp_condOnL2 (μ := μ) (Ioi a) {a})
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [gradL2, _root_.sub_apply, ContinuousLinearMap.id_apply, map_sub, h,
      Ioi_union_eq_finFrom, Ioi_eq_finFrom]
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun k => condOnL2 μ (finFrom n (k + 1)) F -
    condOnL2 μ (finFrom n k) F), sum_range_sub (fun k => condOnL2 μ (finFrom n k) F)]
  have h0 : finFrom n 0 = univ := by ext i; simp [finFrom]
  have hn : finFrom n n = ∅ := by ext i; simp [finFrom, i.isLt]
  rw [h0, hn, condOnL2_empty, condOnL2_univ, ContinuousLinearMap.id_apply, add_sub_cancel]

/-- **The Clark formula**, second form: `F = E[F] + ∑_a D_a E[F | X_b, b ≤ a]`. -/
theorem clark_formula' (F : Lp ℝ 2 (Measure.pi μ)) :
    F = Lp.const 2 (Measure.pi μ) (∫ x, F x ∂Measure.pi μ) +
      ∑ a, gradL2 μ a (condOnL2 μ (Ioi a) F) := by
  simp only [← ContinuousLinearMap.comp_apply, gradL2_comp_condOnL2]
  exact clark_formula F


/-- `D_b E_T = 0` if `b ∈ T`. -/
theorem gradL2_comp_condOnL2_of_mem {b : Fin n} {T : Finset (Fin n)} (hb : b ∈ T) :
    gradL2 μ b ∘L condOnL2 μ T = 0 := by
  rw [gradL2, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, condOnL2_comp_condOnL2,
    singleton_union, insert_eq_of_mem hb, sub_self]

/-- The terms of the Clark formula are orthogonal. -/
theorem inner_clark_of_lt (F : Lp ℝ 2 (Measure.pi μ)) {a b : Fin n} (hab : a < b) :
    inner ℝ (condOnL2 μ (Ioi a) (gradL2 μ a F)) (condOnL2 μ (Ioi b) (gradL2 μ b F)) = 0 := by
  have h0 : gradL2 μ b (condOnL2 μ (Ioi a) (gradL2 μ a F)) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, gradL2_comp_condOnL2_of_mem (mem_Ioi.2 hab),
      _root_.zero_apply]
  have h1 : condOnL2 μ (Ioi b) (condOnL2 μ (Ioi a) (gradL2 μ a F)) =
      condOnL2 μ (Ioi a) (gradL2 μ a F) := by
    rw [← ContinuousLinearMap.comp_apply, condOnL2_comp_condOnL2,
      union_eq_right.2 (Ioi_subset_Ioi hab.le)]
  rw [← inner_condOnL2_left, h1, ← inner_gradL2_left, h0, inner_zero_left]

/-- The terms of the Clark formula are orthogonal to the constants. -/
theorem inner_const_clark (F : Lp ℝ 2 (Measure.pi μ)) (a : Fin n) :
    inner ℝ (condOnL2 μ univ F) (condOnL2 μ (Ioi a) (gradL2 μ a F)) = 0 := by
  rw [inner_condOnL2_left, ← ContinuousLinearMap.comp_apply, condOnL2_comp_condOnL2,
    union_eq_left.2 (subset_univ _), ← ContinuousLinearMap.comp_apply,
    ← gradL2_comp_condOnL2, gradL2_comp_condOnL2_of_mem (mem_univ a), _root_.zero_apply,
    inner_zero_right]

/-- **Isometry of the Clark formula**: `‖F‖² = E[F]² + ∑_a ‖E[D_a F | X_b, b ≤ a]‖²`. -/
theorem norm_sq_eq_clark (F : Lp ℝ 2 (Measure.pi μ)) :
    ‖F‖ ^ 2 = (∫ x, F x ∂Measure.pi μ) ^ 2 +
      ∑ a, ‖condOnL2 μ (Ioi a) (gradL2 μ a F)‖ ^ 2 := by
  set G : Fin n → Lp ℝ 2 (Measure.pi μ) := fun a => condOnL2 μ (Ioi a) (gradL2 μ a F)
  have hG : ∀ a b, a ≠ b → inner ℝ (G a) (G b) = 0 := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact inner_clark_of_lt F h
    · rw [real_inner_comm]; exact inner_clark_of_lt F h
  have hc : ‖Lp.const 2 (Measure.pi μ) (∫ x, F x ∂Measure.pi μ)‖ ^ 2 =
      (∫ x, F x ∂Measure.pi μ) ^ 2 := by
    rw [Lp.norm_const _ _ _ two_ne_zero, probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs,
      sq_abs]
  have hsum : ‖∑ a, G a‖ ^ 2 = ∑ a, ‖G a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum, sum_eq_single a (fun b _ hb => hG a b (Ne.symm hb))
      (fun h => absurd (mem_univ a) h), real_inner_self_eq_norm_sq]
  have hcross : inner ℝ (Lp.const 2 (Measure.pi μ) (∫ x, F x ∂Measure.pi μ)) (∑ a, G a) = 0 := by
    rw [← condOnL2_univ, inner_sum]
    exact sum_eq_zero fun a _ => inner_const_clark F a
  conv_lhs => rw [clark_formula F]
  rw [norm_add_sq_real, hcross, hc, hsum, mul_zero, add_zero]

/-- **Efron–Stein**, as a corollary: `‖F‖² - E[F]² ≤ ∑_a ‖D_a F‖²`. -/
theorem norm_sq_sub_sq_integral_le (F : Lp ℝ 2 (Measure.pi μ)) :
    ‖F‖ ^ 2 - (∫ x, F x ∂Measure.pi μ) ^ 2 ≤ ∑ a, ‖gradL2 μ a F‖ ^ 2 := by
  rw [norm_sq_eq_clark, add_sub_cancel_left]
  refine sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((condOnL2 μ (Ioi a)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((isStarProjection_condOnL2 (Ioi a)).norm_le))


omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `σ(X_j, j ∉ (a, n)) = σ(X_j, j ≤ a)`, Mathlib's `Filtration.piLE`. -/
theorem sigmaOutside_Ioi (a : Fin n) : sigmaOutside Ω (Ioi a) = Filtration.piLE (X := Ω) a :=
  comap_restrict_congr fun j => by simp [Set.mem_Iic]

/-- **The Clark formula for functions**, with Mathlib's conditional expectations:
`F = E[F] + ∑_a E[F - E[F | X_j, j ≠ a] | X_b, b ≤ a]` a.e., for `F ∈ L²`. -/
theorem clark_formula_condExp {F : (∀ i, Ω i) → ℝ} (hF : MemLp F 2 (Measure.pi μ)) :
    F =ᵐ[Measure.pi μ] fun x => (∫ y, F y ∂Measure.pi μ) + ∑ a : Fin n,
      (Measure.pi μ)[F - (Measure.pi μ)[F | MeasurableSpace.comap
        (fun (x : ∀ i, Ω i) (j : {j // j ≠ a}) => x j) MeasurableSpace.pi] |
        Filtration.piLE a] x := by
  set G := hF.toLp F
  have hG : (G : (∀ i, Ω i) → ℝ) =ᵐ[Measure.pi μ] F := hF.coeFn_toLp
  have hGi : Integrable (G : (∀ i, Ω i) → ℝ) (Measure.pi μ) := (Lp.memLp G).integrable one_le_two
  have hsig : ∀ a : Fin n, sigmaOutside Ω {a} = MeasurableSpace.comap
      (fun (x : ∀ i, Ω i) (j : {j // j ≠ a}) => x j) MeasurableSpace.pi :=
    fun a => comap_restrict_congr fun j => by simp
  -- each term of the `L²` Clark formula is the corresponding conditional expectation
  have hterm : ∀ a : Fin n, condOnL2 μ (Ioi a) (gradL2 μ a G) =ᵐ[Measure.pi μ]
      (Measure.pi μ)[F - (Measure.pi μ)[F | MeasurableSpace.comap
        (fun (x : ∀ i, Ω i) (j : {j // j ≠ a}) => x j) MeasurableSpace.pi] |
        Filtration.piLE a] := by
    intro a
    have h1 : (gradL2 μ a G : (∀ i, Ω i) → ℝ) =ᵐ[Measure.pi μ] F - (Measure.pi μ)[F |
        MeasurableSpace.comap (fun (x : ∀ i, Ω i) (j : {j // j ≠ a}) => x j)
          MeasurableSpace.pi] := by
      filter_upwards [gradL2_ae_eq a G, condOn_ae_eq_condExp hGi {a},
        condExp_congr_ae (m := sigmaOutside Ω {a}) hG, hG] with x h1 h2 h3 h4
      rw [h1, grad, Pi.sub_apply, h2, h3, h4, ← hsig a, Pi.sub_apply]
    have h2 := condOnL2_ae_eq_condExp (Ioi a) (gradL2 μ a G)
    rw [sigmaOutside_Ioi] at h2
    exact h2.trans (condExp_congr_ae h1)
  have hc := Lp.coeFn_const 2 (Measure.pi μ) (∫ x, G x ∂Measure.pi μ)
  have hsum := Lp.coeFn_fun_finsetSum univ fun a => condOnL2 μ (Ioi a) (gradL2 μ a G)
  have hadd := Lp.coeFn_add (Lp.const 2 (Measure.pi μ) (∫ x, G x ∂Measure.pi μ))
    (∑ a, condOnL2 μ (Ioi a) (gradL2 μ a G))
  have hcl := congrArg (fun H : Lp ℝ 2 (Measure.pi μ) => (H : (∀ i, Ω i) → ℝ)) (clark_formula G)
  have hint : ∫ x, G x ∂Measure.pi μ = ∫ x, F x ∂Measure.pi μ := integral_congr_ae hG
  filter_upwards [hG, hc, hsum, hadd, ae_all_iff.2 hterm] with x h1 h3 h4 h5 h6
  rw [← h1, congrFun hcl x, h5, Pi.add_apply, h3, h4, Function.const_apply, hint]
  exact congrArg _ (sum_congr rfl fun a _ => h6 a)

end Clark

end ProbabilityTheory.ProductMalliavin
