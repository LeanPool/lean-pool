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
public import LeanPool.SumOfSquares.MeasurePi
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Tensorization of the Poincaré inequality

Let `νᵢ` (`i ∈ ι`, finite) be probability measures on `ℝ`, each with Poincaré constant `P`
(`ProbabilityTheory.HasPoincareConst`), and `∏ᵢ νᵢ` their product.

* **Coordinate form** (`ProbabilityTheory.variance_pi_le_of_hasPoincareConst`):
  `Var g ≤ P ∑ᵢ E (∂ᵢ g)²` under `∏ᵢ νᵢ` for every compactly supported `C¹` function `g` on
  `ι → ℝ`, with `∂ᵢ g(x) = Dg(x) eᵢ`.
* **Tensorization** (`ProbabilityTheory.hasPoincareConst_pi`): the product `∏ᵢ νᵢ`, as a measure
  on `ℝ^ι`, has Poincaré constant `P`.

**Proof sketch.** Induction on a set `s` of coordinates, for bounded `C¹` functions `g` with
bounded derivative that depend only on the coordinates in `s` and vanish once one of these leaves
a fixed compact `K ⊆ ℝ`. For `i ∉ s`, let `h(x) = E_y g(update x i y)` with `y ∼ νᵢ`.
* Fubini in the coordinate `i` (`MeasureTheory.integral_pi_eq_integral_update`) gives
  `Var g = E_x Var_y g(update x i y) + Var h`.
* The slice `y ↦ g(update x i y)` is a compactly supported `C¹` function on `ℝ` with derivative
  `∂ᵢ g(update x i y)`, so the first term is at most `P E (∂ᵢ g)²`.
* By differentiation under the integral, `h` is a test function for `s` with
  `∂ⱼ h(x) = E_y ∂ⱼ g(update x i y)` for `j ∈ s`. The induction hypothesis and Jensen
  `(E_y ∂ⱼ g)² ≤ E_y (∂ⱼ g)²` bound `Var h` by `P ∑_{j ∈ s} E (∂ⱼ g)²`, as `P ≥ 0`: otherwise
  the test `x χ(x)`, for a bump `χ` equal to `1` on a ball `B` with `νᵢ(B) > 0`, would have
  `0 ≤ Var ≤ P νᵢ(B) < 0`.
* For `f` on `ℝ^ι` and `g = f ∘ toLp`, `∂ᵢ g(x) = (∇f)ᵢ(toLp x)`, so `∑ᵢ (∂ᵢ g)² = ‖∇f‖²`.
-/

@[expose] public section

open MeasureTheory Filter Topology Function
open scoped RealInnerProductSpace

namespace ProbabilityTheory

open LogConcave

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {P : ℝ}

/-! ### One-dimensional facts -/

/-- A Poincaré constant of a probability measure on `ℝ` is nonnegative. -/
private lemma HasPoincareConst.nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : HasPoincareConst μ P) : 0 ≤ P := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ (Metric.ball 0 n) ≠ 0 := by
    by_contra! h0
    have := measure_iUnion_null h0
    rw [Metric.iUnion_ball_nat] at this
    simp at this
  let φ : ContDiffBump (0 : ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  set f : ℝ → ℝ := fun x ↦ φ x * x
  have hf : ContDiff ℝ 1 f := φ.contDiff.mul contDiff_id
  have hfc : HasCompactSupport f := φ.hasCompactSupport.mul_right
  have h1 : ∀ x ∈ Metric.ball (0 : ℝ) n, ‖gradient f x‖ ^ 2 = 1 := fun x hx ↦ by
    have he : f =ᶠ[𝓝 x] id := eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz ↦ by
      have hz' : z ∈ Metric.closedBall (0 : ℝ) φ.rIn :=
        Metric.closedBall_subset_closedBall (by simp [φ]) (Metric.ball_subset_closedBall hz)
      simp [f, φ.one_of_mem_closedBall hz']
    rw [gradient_eq_deriv', he.deriv_eq, deriv_id]
    simp
  obtain ⟨L, hL⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hint : Integrable (fun x ↦ ‖gradient f x‖ ^ 2) μ :=
    Integrable.of_bound ((continuous_gradient hf).norm.pow 2).aestronglyMeasurable (L ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [norm_pow, norm_norm, norm_gradient_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2)
  have hpos : 0 < μ.real (Metric.ball 0 n) := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hle : μ.real (Metric.ball 0 n) ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂μ :=
    calc μ.real (Metric.ball 0 n) = ∫ x in Metric.ball 0 n, ‖gradient f x‖ ^ 2 ∂μ := by
          rw [setIntegral_congr_fun measurableSet_ball h1, setIntegral_const, smul_eq_mul,
            mul_one]
      _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  have := (variance_nonneg f μ).trans (h f hf hfc)
  by_contra! hP
  nlinarith

/-! ### Calculus in one coordinate -/

/-- The test functions of the induction: bounded `C¹` functions with bounded derivative,
depending only on the coordinates in `s`, and vanishing once one of these leaves `K`. -/
private structure IsTest (s : Finset ι) (K : Set ℝ) (g : (ι → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 g
  bdd : ∃ M, ∀ x, ‖g x‖ ≤ M
  bdd_fderiv : ∃ L, ∀ x, ‖fderiv ℝ g x‖ ≤ L
  eq_of_forall_eq : ∀ x y, (∀ j ∈ s, x j = y j) → g x = g y
  eq_zero : ∀ x, ∀ j ∈ s, x j ∉ K → g x = 0

section Coordinates

variable [DecidableEq ι]

/-- The linear part `x ↦ update x i 0` of `x ↦ update x i y`. -/
private noncomputable def eraseL (i : ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  .id ℝ _ - (ContinuousLinearMap.single ℝ (fun _ ↦ ℝ) i).comp (.proj i)

omit [Fintype ι] in
/-- `update x i y = (x ↦ update x i 0) x + yeᵢ`. -/
private lemma update_eq (x : ι → ℝ) (i : ι) (y : ℝ) :
    update x i y = eraseL i x + Pi.single i y := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [eraseL]
  · simp [eraseL, hj]

omit [Fintype ι] in
/-- The linear part of `x ↦ update x i y` fixes `eⱼ` for `j ≠ i`. -/
private lemma eraseL_single {i j : ι} (hij : j ≠ i) : eraseL i (Pi.single j 1) = Pi.single j 1 := by
  simp [eraseL, hij.symm]

omit [Fintype ι] in
/-- The derivative of `x ↦ g(update x i y)`. -/
private lemma hasFDerivAt_update_left [Finite ι] {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (i : ι) (y : ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun x ↦ g (update x i y)) ((fderiv ℝ g (update x i y)).comp (eraseL i)) x := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun x ↦ update x i y) (eraseL i) x := by
    simp_rw [update_eq _ i y]
    exact (eraseL i).hasFDerivAt.add_const _
  exact (hg _).hasFDerivAt.comp x h

omit [Fintype ι] in
/-- The derivative of the slice `y ↦ g(update x i y)` is `∂ᵢ g(update x i y)`. -/
private lemma hasDerivAt_update_right [Finite ι] {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (x : ι → ℝ) (i : ι) (y : ℝ) :
    HasDerivAt (fun y ↦ g (update x i y)) (fderiv ℝ g (update x i y) (Pi.single i 1)) y := by
  have := Fintype.ofFinite ι
  have h := ((hg _).hasFDerivAt.comp y (hasFDerivAt_update (i := i) x y)).hasDerivAt
  have e : (ContinuousLinearMap.pi (Pi.single i (.id ℝ ℝ)) : ℝ →L[ℝ] (ι → ℝ)) 1 =
      Pi.single i 1 := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [ContinuousLinearMap.comp_apply, e] at h
  exact h

omit [Fintype ι] in
/-- `y ↦ update x i y` is continuous. -/
private lemma continuous_update_right (x : ι → ℝ) (i : ι) :
    Continuous fun y : ℝ ↦ update x i y :=
  continuous_const.update i continuous_id

omit [Fintype ι] in
/-- `x ↦ update x i y` is continuous. -/
private lemma continuous_update_left (i : ι) (y : ℝ) : Continuous fun x : ι → ℝ ↦ update x i y :=
  continuous_id.update i continuous_const

/-! ### Averaging over one coordinate -/

/-- `‖u‖ ≤ M` gives `‖u²‖ ≤ M²`. -/
private lemma norm_sq_le {α : Type*} {u : α → ℝ} {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) (x : α) :
    ‖u x ^ 2‖ ≤ M ^ 2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2

omit [Fintype ι] in
/-- The average over the coordinate `i` of a bounded continuous function is continuous. -/
private lemma continuous_integral_update [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : (ι → ℝ) → E} (hu : Continuous u) {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) (i : ι) :
    Continuous fun x ↦ ∫ y, u (update x i y) ∂ν i :=
  continuous_of_dominated (fun x ↦ (hu.comp (continuous_update_right x i)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ hM _) (integrable_const M)
    (ae_of_all _ fun y ↦ hu.comp (continuous_update_left i y))

omit [Fintype ι] in
/-- The average over the coordinate `i` of a function bounded by `M` is bounded by `M`. -/
private lemma norm_integral_update_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : (ι → ℝ) → E} {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) (i : ι) (x : ι → ℝ) :
    ‖∫ y, u (update x i y) ∂ν i‖ ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν i) (ae_of_all _ fun y ↦ hM (update x i y))

/-- Fubini in the coordinate `i` for a bounded continuous function. -/
private lemma integral_integral_update {u : (ι → ℝ) → ℝ} (hu : Continuous u) {M : ℝ}
    (hM : ∀ x, ‖u x‖ ≤ M) (i : ι) :
    ∫ x, ∫ y, u (update x i y) ∂ν i ∂Measure.pi ν = ∫ x, u x ∂Measure.pi ν :=
  (integral_pi_eq_integral_update
    (Integrable.of_bound hu.aestronglyMeasurable M (ae_of_all _ hM)) i).symm

/-- **Variance decomposition** in the coordinate `i`:
`Var g = E_x Var_y g(update x i y) + Var_x E_y g(update x i y)`. -/
private lemma variance_eq_integral_variance_add {g : (ι → ℝ) → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (i : ι) :
    variance g (Measure.pi ν) = ∫ x, variance (fun y ↦ g (update x i y)) (ν i) ∂Measure.pi ν +
      variance (fun x ↦ ∫ y, g (update x i y) ∂ν i) (Measure.pi ν) := by
  have hc := continuous_integral_update (ν := ν) hg hM i
  have hc2 := continuous_integral_update (ν := ν) (u := fun x ↦ g x ^ 2) (hg.pow 2)
    (norm_sq_le hM) i
  have hb := norm_integral_update_le (ν := ν) hM i
  have e : ∀ x, variance (fun y ↦ g (update x i y)) (ν i) =
      ∫ y, g (update x i y) ^ 2 ∂ν i - (∫ y, g (update x i y) ∂ν i) ^ 2 := fun x ↦
    variance_eq_sub (MemLp.of_bound
      (hg.comp (continuous_update_right x i)).aestronglyMeasurable M (ae_of_all _ fun y ↦ hM _))
  have h1 : ∫ x, ∫ y, g (update x i y) ^ 2 ∂ν i ∂Measure.pi ν = ∫ x, g x ^ 2 ∂Measure.pi ν :=
    integral_integral_update (hg.pow 2) (norm_sq_le hM) i
  have h2 : ∫ x, ∫ y, g (update x i y) ∂ν i ∂Measure.pi ν = ∫ x, g x ∂Measure.pi ν :=
    integral_integral_update hg hM i
  have i1 : Integrable (fun x ↦ ∫ y, g (update x i y) ^ 2 ∂ν i) (Measure.pi ν) :=
    Integrable.of_bound hc2.aestronglyMeasurable (M ^ 2)
      (ae_of_all _ (norm_integral_update_le (u := fun x ↦ g x ^ 2) (norm_sq_le hM) i))
  have i2 : Integrable (fun x ↦ (∫ y, g (update x i y) ∂ν i) ^ 2) (Measure.pi ν) :=
    Integrable.of_bound (hc.pow 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ (norm_sq_le hb))
  simp_rw [e]
  rw [variance_eq_sub (MemLp.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)),
    variance_eq_sub (MemLp.of_bound hc.aestronglyMeasurable M (ae_of_all _ hb))]
  simp only [Pi.pow_apply]
  rw [integral_sub i1 i2, h1, h2]
  ring

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- The Poincaré inequality for the slice `y ↦ g(update x i y)`. -/
private lemma variance_slice_le {i : ι} (hP : HasPoincareConst (ν i) P) {g : (ι → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) {K : Set ℝ} (hK : IsCompact K) (hz : ∀ x, x i ∉ K → g x = 0)
    (x : ι → ℝ) :
    variance (fun y ↦ g (update x i y)) (ν i) ≤
      P * ∫ y, fderiv ℝ g (update x i y) (Pi.single i 1) ^ 2 ∂ν i := by
  have hd := hasDerivAt_update_right (hg.differentiable (by simp)) x i
  refine (hP (fun y ↦ g (update x i y)) (hg.comp (contDiff_update 1 x i))
    (HasCompactSupport.intro hK fun y hy ↦ hz _ (by simpa using hy))).trans_eq ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [gradient_eq_deriv', (hd y).deriv, Real.norm_eq_abs, sq_abs]

/-- The derivative of the average `x ↦ E_y g(update x i y)`. -/
private lemma hasFDerivAt_integral_update {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) {M L : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (i : ι) (x : ι → ℝ) :
    HasFDerivAt (fun x ↦ ∫ y, g (update x i y) ∂ν i)
      (∫ y, (fderiv ℝ g (update x i y)).comp (eraseL i) ∂ν i) x := by
  have hdc := hg.continuous_fderiv one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ L * ‖eraseL i‖)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun x ↦
      (hg.continuous.comp (continuous_update_right x i)).aestronglyMeasurable)
    (Integrable.of_bound (hg.continuous.comp (continuous_update_right x i)).aestronglyMeasurable
      M (ae_of_all _ fun y ↦ hM _))
    ((hdc.comp (continuous_update_right x i)).clm_comp continuous_const).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ ↦ ?_) (integrable_const _)
    (ae_of_all _ fun y x _ ↦ hasFDerivAt_update_left (hg.differentiable (by simp)) i y x)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))

/-- Averaging a test function over a coordinate `i ∉ s` gives a test function for `s`, whose
partial derivatives are the averages of those of `g`. -/
private lemma isTest_integral_update {s : Finset ι} {K : Set ℝ} {i : ι} (hi : i ∉ s)
    {g : (ι → ℝ) → ℝ} (hg : IsTest (insert i s) K g) :
    IsTest s K (fun x ↦ ∫ y, g (update x i y) ∂ν i) ∧
      ∀ x, ∀ j ∈ s, fderiv ℝ (fun x ↦ ∫ y, g (update x i y) ∂ν i) x (Pi.single j 1) =
        ∫ y, fderiv ℝ g (update x i y) (Pi.single j 1) ∂ν i := by
  obtain ⟨M, hM⟩ := hg.bdd
  obtain ⟨L, hL⟩ := hg.bdd_fderiv
  have hdc := hg.contDiff.continuous_fderiv one_ne_zero
  have hD := hasFDerivAt_integral_update (ν := ν) hg.contDiff hM hL i
  have hDb : ∀ z, ‖(fderiv ℝ g z).comp (eraseL i)‖ ≤ L * ‖eraseL i‖ := fun z ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))
  have hDc : Continuous fun z ↦ (fderiv ℝ g z).comp (eraseL i) := hdc.clm_comp continuous_const
  have hupd : ∀ (x : ι → ℝ) (y : ℝ), ∀ j ∈ s, update x i y j = x j := fun x y j hj ↦
    update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  refine ⟨⟨contDiff_one_iff_hasFDerivAt.2 ⟨_, continuous_integral_update hDc hDb i, hD⟩,
    ⟨M, norm_integral_update_le hM i⟩, ⟨L * ‖eraseL i‖, fun x ↦ ?_⟩, fun x x' h ↦ ?_,
    fun x j hj hx ↦ ?_⟩, fun x j hj ↦ ?_⟩
  · rw [(hD x).fderiv]
    exact norm_integral_update_le hDb i x
  · refine integral_congr_ae (ae_of_all _ fun y ↦ hg.eq_of_forall_eq _ _ fun k hk ↦ ?_)
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simp
    · rw [hupd x y k hk, hupd x' y k hk, h k hk]
  · have : ∀ y, g (update x i y) = 0 := fun y ↦
      hg.eq_zero _ j (Finset.mem_insert_of_mem hj) (by rwa [hupd x y j hj])
    simp [this]
  · have hint : Integrable (fun y ↦ (fderiv ℝ g (update x i y)).comp (eraseL i)) (ν i) :=
      Integrable.of_bound (hDc.comp (continuous_update_right x i)).aestronglyMeasurable _
        (ae_of_all _ fun y ↦ hDb _)
    rw [(hD x).fderiv, ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, eraseL_single (ne_of_mem_of_not_mem hj hi)]

/-! ### Tensorization -/

/-- **Tensorization for test functions**: `Var g ≤ P ∑_{j ∈ s} E (∂ⱼ g)²` for a test function
`g` for `s`. -/
private lemma variance_le_of_isTest (hP : ∀ i, HasPoincareConst (ν i) P) {K : Set ℝ}
    (hK : IsCompact K) (s : Finset ι) :
    ∀ g, IsTest s K g → variance g (Measure.pi ν) ≤
      P * ∑ j ∈ s, ∫ x, fderiv ℝ g x (Pi.single j 1) ^ 2 ∂Measure.pi ν := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have : g = fun _ ↦ g 0 := funext fun x ↦ hg.eq_of_forall_eq x 0 (by simp)
    rw [this, variance_eq_sub (memLp_const _)]
    simp
  | insert i s hi ih =>
    intro g hg
    obtain ⟨M, hM⟩ := hg.bdd
    obtain ⟨L, hL⟩ := hg.bdd_fderiv
    have hdc := hg.contDiff.continuous_fderiv one_ne_zero
    obtain ⟨hh, hh'⟩ := isTest_integral_update (ν := ν) hi hg
    have hpb : ∀ j z, ‖fderiv ℝ g z (Pi.single j 1)‖ ≤ L * ‖(Pi.single j 1 : ι → ℝ)‖ :=
      fun j z ↦ ((fderiv ℝ g z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hL z) (norm_nonneg _))
    have hpc : ∀ j, Continuous fun z ↦ fderiv ℝ g z (Pi.single j 1) := fun j ↦
      hdc.clm_apply continuous_const
    have hint : ∀ j, Integrable
        (fun x ↦ ∫ y, fderiv ℝ g (update x i y) (Pi.single j 1) ^ 2 ∂ν i) (Measure.pi ν) :=
      fun j ↦ Integrable.of_bound (continuous_integral_update (u := fun z ↦
        fderiv ℝ g z (Pi.single j 1) ^ 2) ((hpc j).pow 2) (norm_sq_le (hpb j)) i
        ).aestronglyMeasurable _ (ae_of_all _ (norm_integral_update_le (norm_sq_le (hpb j)) i))
    rw [variance_eq_integral_variance_add hg.contDiff.continuous hM i, Finset.sum_insert hi,
      mul_add]
    refine add_le_add ?_ ((ih _ hh).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j hj ↦ ?_) (hP i).nonneg))
    · calc _ ≤ ∫ x, P * ∫ y, fderiv ℝ g (update x i y) (Pi.single i 1) ^ 2 ∂ν i
            ∂Measure.pi ν :=
          integral_mono_of_nonneg (ae_of_all _ fun x ↦ variance_nonneg _ _)
            ((hint i).const_mul P) (ae_of_all _ fun x ↦ variance_slice_le (hP i) hg.contDiff hK
              (fun x hx ↦ hg.eq_zero x i (Finset.mem_insert_self i s) hx) x)
        _ = _ := by
          rw [integral_const_mul, integral_integral_update (u := fun z ↦
            fderiv ℝ g z (Pi.single i 1) ^ 2) ((hpc i).pow 2) (norm_sq_le (hpb i)) i]
    · calc ∫ x, fderiv ℝ (fun x ↦ ∫ y, g (update x i y) ∂ν i) x (Pi.single j 1) ^ 2
            ∂Measure.pi ν
          = ∫ x, (∫ y, fderiv ℝ g (update x i y) (Pi.single j 1) ∂ν i) ^ 2 ∂Measure.pi ν :=
            integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hh' x j hj])
        _ ≤ ∫ x, ∫ y, fderiv ℝ g (update x i y) (Pi.single j 1) ^ 2 ∂ν i ∂Measure.pi ν :=
          integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) (hint j)
            (ae_of_all _ fun x ↦ sq_integral_le_integral_sq (MemLp.of_bound
              ((hpc j).comp (continuous_update_right x i)).aestronglyMeasurable _
              (ae_of_all _ fun y ↦ hpb j _)))
        _ = _ := integral_integral_update (u := fun z ↦ fderiv ℝ g z (Pi.single j 1) ^ 2)
          ((hpc j).pow 2) (norm_sq_le (hpb j)) i

/-- **Tensorization in coordinates**: if every `νᵢ`, a probability measure on `ℝ`, has Poincaré
constant `P`, then `Var g ≤ P ∑ᵢ E (∂ᵢ g)²` under `∏ᵢ νᵢ` for every compactly supported `C¹`
function `g` on `ι → ℝ`. -/
theorem variance_pi_le_of_hasPoincareConst (hP : ∀ i, HasPoincareConst (ν i) P)
    {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    variance g (Measure.pi ν) ≤ P * ∑ i, ∫ x, fderiv ℝ g x (Pi.single i 1) ^ 2 ∂Measure.pi ν := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  refine variance_le_of_isTest hP (isCompact_closedBall (0 : ℝ) R) Finset.univ g
    ⟨hg, hgc.exists_bound_of_continuous hg.continuous,
      (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero),
      fun x y h ↦ congrArg g (funext fun j ↦ h j (Finset.mem_univ j)), fun x j _ hj ↦ ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hx ↦ hj ?_
  have := hR hx
  rw [mem_closedBall_zero_iff] at this ⊢
  exact (norm_le_pi_norm x j).trans this

end Coordinates

/-- **Tensorization of the Poincaré inequality**: if every `νᵢ`, a probability measure on `ℝ`,
has Poincaré constant `P`, then so does the product `∏ᵢ νᵢ` on `ℝ^ι`. -/
theorem hasPoincareConst_pi (hP : ∀ i, HasPoincareConst (ν i) P) :
    HasPoincareConst ((Measure.pi ν).map (WithLp.toLp 2) : Measure (EuclideanSpace ℝ ι)) P := by
  classical
  intro f hf hfc
  set e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    WithLp.measurable_toLp 2 _
  have hg : ContDiff ℝ 1 (f ∘ e) := hf.comp e.contDiff
  have hgc : HasCompactSupport (f ∘ e) := hfc.comp_homeomorph e.toHomeomorph
  have key := variance_pi_le_of_hasPoincareConst hP hg hgc
  rw [variance_map hf.continuous.aemeasurable hm.aemeasurable,
    integral_map (f := fun y ↦ ‖gradient f y‖ ^ 2) hm.aemeasurable
      ((continuous_gradient hf).norm.pow 2).aestronglyMeasurable]
  refine key.trans_eq ?_
  have hpart : ∀ x i, fderiv ℝ (f ∘ e) x (Pi.single i 1) = gradient f (WithLp.toLp 2 x) i :=
    fun x i ↦ by
      rw [e.comp_right_fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient]
      change ⟪EuclideanSpace.single i (1 : ℝ), _⟫ = _
      rw [EuclideanSpace.inner_single_left]
      simp [e]
  congr 1
  rw [← integral_finsetSum _ fun i _ ↦ ?_]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hpart, EuclideanSpace.real_norm_sq_eq]
  · obtain ⟨L, hL⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
    exact Integrable.of_bound
      (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).aestronglyMeasurable
      _ (ae_of_all _ (norm_sq_le fun x ↦ ((fderiv ℝ _ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))))

end ProbabilityTheory
