/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MalliavinInfinitePi

/-!
# The Clark formula for countably many independent variables

`MalliavinInfinitePi` defines, on `L²(P)` for `P = ⨂_i μ_i` (`Measure.infinitePi μ`) over an
arbitrary index set, the gradient `D_a F = F - E[F | X_j, j ≠ a]` (`gradInfL2`) and the Hoeffding
(chaos) components `F_S` (`chaosL2`), with `F = ∑_S F_S` unconditionally. Here we add the
conditional expectations given finitely many coordinates and prove, for `ι = ℕ`, the Clark
formula for the natural order,

`F = E[F] + ∑_{a ∈ ℕ} E[D_a F | 𝓕_a]`,   `𝓕_a = σ(X_0, …, X_a)`,

an unconditional sum in `L²`, for every `F ∈ L²`, and the divergence `δ u = ∑_a D_a u_a` of the
square-summable adapted processes, with the duality `∑_a E[D_a F · u_a] = E[F δ u]`.

* `condFinL2 μ T = E[· | X_j, j ∈ T]` for a finite set `T`, a continuous linear map on `L²` built
  from Mathlib's `condExpL2`; `condFinL2_ae_eq` identifies it with Mathlib's `condExp`, and
  `condFinL2_Iic_ae_eq` with `condExp` given `Filtration.piLE a = σ(X_0, …, X_a)`.
* `divInfL2 μ u = ∑_a D_a u_a` for a process `u : ℕ → L²`.

The key step is `condFinL2_chaosL2`: `E[F_S | X_j, j ∈ T] = F_S` if `S ⊆ T` and `0` otherwise
(for `S ⊄ T` pick `b ∈ S \ T`: `σ(X_j, j ∈ T) ≤ σ(X_j, j ≠ b)` and `E[F_S | X_j, j ≠ b] = 0`).
Hence two continuous linear maps that agree on the chaos components agree (`ext_chaosL2`), and
the identities between the operators reduce to identities between indicator functions of finite
sets. In particular `E[D_a F | 𝓕_a] = ∑_{S ∋ a, S ⊆ {0, …, a}} F_S = ∑_{max S = a} F_S`, and the
Clark formula is the chaos expansion `F - F_∅ = ∑_{S ≠ ∅} F_S` grouped by `max S`. No martingale
convergence theorem is used; the `L²` martingale convergence `E[F | X_0, …, X_{n-1}] → F`
(`tendsto_condFinL2_range`) follows from the same expansion.

## Main results

* `condFinL2_chaosL2`, `condFinL2_eq_sum_powerset`: `E[F | X_T] = ∑_{S ⊆ T} F_S`.
* `condFinL2_Iic_sub_condFinL2_Iio`: **the martingale differences**,
  `E[F | 𝓕_a] - E[F | 𝓕_{a-1}] = E[D_a F | 𝓕_a]` (`𝓕_{-1}` trivial).
* `hasSum_clark`: **the Clark formula**, `F = E[F] + ∑_a E[D_a F | 𝓕_a]`, `HasSum` in `L²`,
  for `ℕ` with its natural order.
* `hasSum_norm_sq_clark`: the terms are orthogonal, so
  `‖F - E[F]‖² = Var F = ∑_a ‖E[D_a F | 𝓕_a]‖²`.
* `tendsto_condFinL2_range`: `E[F | X_0, …, X_{n-1}] → F` in `L²`.
* `hasSum_divInfL2`, `hasSum_norm_sq_divInfL2`, `norm_sq_divInfL2_le`: for an adapted process
  (`E[u_a | 𝓕_a] = u_a`) with `∑_a ‖u_a‖² < ∞`, `δ u = ∑_a D_a u_a` converges unconditionally,
  its terms are orthogonal and `‖δ u‖² ≤ ∑_a ‖u_a‖²`.
* `hasSum_inner_gradInfL2_divInfL2`: **the duality** `∑_a ⟪D_a F, u_a⟫ = ⟪F, δ u⟫` for every
  `F ∈ L²` and every such `u`, with infinitely many coordinates and adapted integrands.
* `divInfL2_clark`: the Clark formula as `F = E[F] + δ(E[D F | 𝓕])`.
* `tendsto_eLpNorm_clark_condExp`, `condExp_piLE_succ_sub_ae_eq`: the Clark formula and the
  martingale differences for functions `F` with `MemLp F 2`, with Mathlib's `condExp`.

## References

* L. Decreusefond and H. Halconruy, *Malliavin and Dirichlet structures for independent random
  variables*, arXiv:1707.07915v3, Lemma 3.2 and Theorem 3.3. Their countable-product formula
  holds on the domain of the gradient. Here the formula holds for every square-integrable
  functional.
* J. M. C. Clark, *The representation of functionals of Brownian motion by stochastic
  integrals*, Ann. Math. Statist. 41 (1970) 1282–1295, doi:10.1214/aoms/1177696903
  (the Brownian antecedent of the Clark formula).
* D. Ocone, *Malliavin's calculus and stochastic integral representations of functionals of
  diffusion processes*, Stochastics 12 (1984) 161–185, doi:10.1080/17442508408833299.
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948) 293–325, doi:10.1214/aoms/1177730196.
* N. Privault, *Stochastic analysis of Bernoulli processes*, Probab. Surveys 5 (2008) 435–483,
  doi:10.1214/08-PS139 (the Clark formula for Bernoulli sequences).
-/

@[expose] public section

open MeasureTheory Finset Filter Topology ProbabilityTheory.ProductMalliavin

namespace ProbabilityTheory.ProductMalliavin

section Finite

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- `σ(X_j, j ∈ T) ≤ σ(X_j, j ∈ U)` for `T ⊆ U`. -/
theorem comap_restrict_mono {T U : Finset ι} (hTU : T ⊆ U) :
    MeasurableSpace.comap (T.restrict (π := Ω)) MeasurableSpace.pi ≤
      MeasurableSpace.comap (U.restrict (π := Ω)) MeasurableSpace.pi := by
  rw [← Finset.restrict₂_comp_restrict hTU, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ hTU).comap_le

theorem comap_restrict_le_pi (T : Finset ι) :
    MeasurableSpace.comap (T.restrict (π := Ω)) MeasurableSpace.pi ≤ MeasurableSpace.pi :=
  (Finset.measurable_restrict T).comap_le

variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

variable (μ) in
/-- The conditional expectation `E[· | X_j, j ∈ T]` given finitely many coordinates, as a
continuous linear map on `L²(⨂ μ_i)`. -/
noncomputable def condFinL2 (T : Finset ι) :
    Lp ℝ 2 (Measure.infinitePi μ) →L[ℝ] Lp ℝ 2 (Measure.infinitePi μ) :=
  (lpMeas ℝ ℝ (MeasurableSpace.comap (T.restrict (π := Ω)) MeasurableSpace.pi) 2
    (Measure.infinitePi μ)).subtypeL ∘L condExpL2 ℝ ℝ (comap_restrict_le_pi T)

/-- `condFinL2` is Mathlib's `condExp` almost everywhere. -/
theorem condFinL2_ae_eq (T : Finset ι) (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    condFinL2 μ T F =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[F | MeasurableSpace.comap (T.restrict (π := Ω))
        MeasurableSpace.pi] := by
  have hF := Lp.memLp F
  have h1 := hF.condExpL2_ae_eq_condExp (𝕜 := ℝ) (comap_restrict_le_pi T)
  rw [Lp.toLp_coeFn F hF] at h1
  exact h1

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `⟪E[F | X_T], G⟫ = ⟪F, E[G | X_T]⟫`. -/
theorem inner_condFinL2_left (T : Finset ι) (F G : Lp ℝ 2 (Measure.infinitePi μ)) :
    inner ℝ (condFinL2 μ T F) G = inner ℝ F (condFinL2 μ T G) := by
  simp only [condFinL2, ContinuousLinearMap.comp_apply]
  exact inner_condExpL2_left_eq_right (comap_restrict_le_pi T)

variable [DecidableEq ι]

/-- **`E[F_S | X_j, j ∈ T]` is `F_S` if `S ⊆ T` and `0` otherwise.** -/
theorem condFinL2_chaosL2 (T S : Finset ι) (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    condFinL2 μ T (chaosL2 μ S F) = if S ⊆ T then chaosL2 μ S F else 0 := by
  have hFi : Integrable F (Measure.infinitePi μ) := (Lp.memLp F).integrable one_le_two
  have hFm : Measurable F := (Lp.stronglyMeasurable F).measurable
  have hKi : Integrable (hoeffdingKeep μ S F) (Measure.infinitePi μ) :=
    integrable_finsetSum' _ fun U _ => (integrable_condKeep hFi U).smul _
  have h1 := (condFinL2_ae_eq T (chaosL2 μ S F)).trans (condExp_congr_ae (chaosL2_ae_eq S F))
  refine Lp.ext ?_
  split_ifs with hST
  · have hmeas : StronglyMeasurable[MeasurableSpace.comap (T.restrict (π := Ω))
        MeasurableSpace.pi] (hoeffdingKeep μ S F) := by
      refine Measurable.stronglyMeasurable ?_
      rw [hoeffdingKeep, Finset.sum_fn]
      refine Finset.measurable_sum (f := fun U => ((-1 : ℝ) ^ #(S \ U)) • condKeep μ U F) _
        fun U hU => Measurable.const_smul ?_ _
      exact (measurable_condKeep_comap hFm U).mono
        (comap_restrict_mono ((mem_powerset.1 hU).trans hST)) le_rfl
    rw [condExp_of_stronglyMeasurable (comap_restrict_le_pi T) hmeas hKi] at h1
    exact h1.trans (chaosL2_ae_eq S F).symm
  · obtain ⟨b, hbS, hbT⟩ := not_subset.1 hST
    have hle := comap_restrict_le_sigmaExcept (Ω := Ω) hbT
    have h2 := (condExp_condExp_of_le (μ := Measure.infinitePi μ) (f := hoeffdingKeep μ S F)
      hle (sigmaExcept_le b)).symm
    have h3 : (Measure.infinitePi μ)[(Measure.infinitePi μ)[hoeffdingKeep μ S F |
        sigmaExcept Ω b] | MeasurableSpace.comap (T.restrict (π := Ω)) MeasurableSpace.pi]
        =ᵐ[Measure.infinitePi μ] (Measure.infinitePi μ)[(0 : (∀ i, Ω i) → ℝ) |
          MeasurableSpace.comap (T.restrict (π := Ω)) MeasurableSpace.pi] :=
      condExp_congr_ae (condExp_hoeffdingKeep_of_mem hFi hbS)
    rw [condExp_zero] at h3
    exact ((h1.trans h2).trans h3).trans (Lp.coeFn_zero ℝ 2 (Measure.infinitePi μ)).symm

/-- **Two continuous linear maps on `L²` that agree on the chaos components are equal.** -/
theorem ext_chaosL2 {A B : Lp ℝ 2 (Measure.infinitePi μ) →L[ℝ] Lp ℝ 2 (Measure.infinitePi μ)}
    (h : ∀ S F, A (chaosL2 μ S F) = B (chaosL2 μ S F)) : A = B :=
  ContinuousLinearMap.ext fun F => (A.hasSum (hasSum_chaosL2 F)).unique
    (by simpa only [h] using B.hasSum (hasSum_chaosL2 F))

/-- `E[F | X_T] = ∑_{S ⊆ T} F_S`. -/
theorem condFinL2_eq_sum_powerset (T : Finset ι) (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    condFinL2 μ T F = ∑ S ∈ T.powerset, chaosL2 μ S F := by
  have h := (condFinL2 μ T).hasSum (hasSum_chaosL2 F)
  simp only [condFinL2_chaosL2] at h
  have h2 : HasSum (fun S => if S ⊆ T then chaosL2 μ S F else 0)
      (∑ S ∈ T.powerset, if S ⊆ T then chaosL2 μ S F else 0) :=
    hasSum_sum_of_ne_finset_zero fun S hS => by
      rw [mem_powerset] at hS
      simp [hS]
  have e : ∑ S ∈ T.powerset, (if S ⊆ T then chaosL2 μ S F else 0) =
      ∑ S ∈ T.powerset, chaosL2 μ S F := sum_congr rfl fun S hS => by simp [mem_powerset.1 hS]
  rw [e] at h2
  exact h.unique h2

/-- `F_∅ = E[F]`, a constant. -/
theorem chaosL2_empty (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    chaosL2 μ ∅ F = Lp.const 2 (Measure.infinitePi μ) (∫ x, F x ∂Measure.infinitePi μ) := by
  have h : hoeffdingKeep μ ∅ F = fun _ => ∫ x, F x ∂Measure.infinitePi μ := by
    ext x
    simp [hoeffdingKeep, condKeep]
  refine Lp.ext ?_
  filter_upwards [chaosL2_ae_eq ∅ F, Lp.coeFn_const (p := 2) (μ := Measure.infinitePi μ)
    (∫ x, F x ∂Measure.infinitePi μ)] with x h1 h2
  rw [h1, h2, h]
  rfl

omit [DecidableEq ι] in
/-- `D_a E[· | X_T] = E[D_a · | X_T]`. -/
theorem gradInfL2_comp_condFinL2 (a : ι) (T : Finset ι) :
    gradInfL2 μ a ∘L condFinL2 μ T = condFinL2 μ T ∘L gradInfL2 μ a := by
  classical
  refine ext_chaosL2 fun S F => ?_
  simp only [ContinuousLinearMap.comp_apply, condFinL2_chaosL2, gradInfL2_chaosL2]
  split_ifs <;> simp [condFinL2_chaosL2, gradInfL2_chaosL2, *]

omit [DecidableEq ι] in
/-- `D_b E[· | X_T] = 0` if `b ∉ T`. -/
theorem gradInfL2_comp_condFinL2_of_notMem {b : ι} {T : Finset ι} (hb : b ∉ T) :
    gradInfL2 μ b ∘L condFinL2 μ T = 0 := by
  classical
  refine ext_chaosL2 fun S F => ?_
  simp only [ContinuousLinearMap.comp_apply, condFinL2_chaosL2, _root_.zero_apply]
  split_ifs with h
  · rw [gradInfL2_chaosL2]
    split_ifs with hbS
    exacts [absurd (h hbS) hb, rfl]
  · exact map_zero _

omit [DecidableEq ι] in
/-- `E[E[· | X_U] | X_T] = E[· | X_T]` for `T ⊆ U`. -/
theorem condFinL2_comp_condFinL2_of_subset {T U : Finset ι} (hTU : T ⊆ U) :
    condFinL2 μ T ∘L condFinL2 μ U = condFinL2 μ T := by
  classical
  refine ext_chaosL2 fun S F => ?_
  by_cases h2 : S ⊆ T
  · simp [condFinL2_chaosL2, h2, h2.trans hTU]
  · by_cases h1 : S ⊆ U <;> simp [condFinL2_chaosL2, h1, h2]

omit [DecidableEq ι] in
/-- `D_a` is idempotent. -/
theorem gradInfL2_comp_gradInfL2 (a : ι) : gradInfL2 μ a ∘L gradInfL2 μ a = gradInfL2 μ a := by
  classical
  refine ext_chaosL2 fun S F => ?_
  simp only [ContinuousLinearMap.comp_apply, gradInfL2_chaosL2]
  split_ifs <;> simp [gradInfL2_chaosL2, *]

omit [DecidableEq ι] in
/-- `‖D_a F‖ ≤ ‖F‖`. -/
theorem norm_gradInfL2_le (a : ι) (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    ‖gradInfL2 μ a F‖ ≤ ‖F‖ := by
  classical
  have h : ‖gradInfL2 μ a F‖ ^ 2 = inner ℝ F (gradInfL2 μ a F) := by
    rw [← real_inner_self_eq_norm_sq, inner_gradInfL2_left, ← ContinuousLinearMap.comp_apply,
      gradInfL2_comp_gradInfL2]
  have h2 := real_inner_le_norm F (gradInfL2 μ a F)
  nlinarith [norm_nonneg (gradInfL2 μ a F), norm_nonneg F]

end Finite

section Nat

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- `E[F | X_0, …, X_a]` on `L²` is Mathlib's `condExp` given `Filtration.piLE a`. -/
theorem condFinL2_Iic_ae_eq (a : ℕ) (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    condFinL2 μ (Iic a) F =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[F | Filtration.piLE a] := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact condFinL2_ae_eq _ F

/-- **The martingale differences**: `E[F | 𝓕_a] - E[F | 𝓕_{a-1}] = E[D_a F | 𝓕_a]`, with
`𝓕_a = σ(X_0, …, X_a)` and `𝓕_{a-1} = σ(X_j, j < a)` (trivial for `a = 0`). -/
theorem condFinL2_Iic_sub_condFinL2_Iio (a : ℕ) (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    condFinL2 μ (Iic a) F - condFinL2 μ (Iio a) F = condFinL2 μ (Iic a) (gradInfL2 μ a F) := by
  have h : condFinL2 μ (Iic a) - condFinL2 μ (Iio a) = condFinL2 μ (Iic a) ∘L gradInfL2 μ a := by
    refine ext_chaosL2 fun S G => ?_
    have hS : S ⊆ Iio a ↔ S ⊆ Iic a ∧ a ∉ S := by
      constructor
      · intro h
        exact ⟨h.trans Iio_subset_Iic_self, fun ha => by simpa using h ha⟩
      · rintro ⟨h1, h2⟩ x hx
        exact mem_Iio.2 (lt_of_le_of_ne (mem_Iic.1 (h1 hx)) fun e => h2 (e ▸ hx))
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, condFinL2_chaosL2,
      gradInfL2_chaosL2, hS]
    by_cases h1 : S ⊆ Iic a <;> by_cases h2 : a ∈ S <;> simp [h1, h2, condFinL2_chaosL2]
  have := congrArg (fun A => A F) h
  simpa only [_root_.sub_apply, ContinuousLinearMap.comp_apply] using this

/-- **The Clark formula for countably many independent variables**, for `ℕ` with its natural
order: for every `F ∈ L²(⨂_n μ_n)`,
`F = E[F] + ∑_a E[D_a F | X_0, …, X_a]`, an unconditional sum in `L²`. -/
theorem hasSum_clark (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    HasSum (fun a => condFinL2 μ (Iic a) (gradInfL2 μ a F))
      (F - Lp.const 2 (Measure.infinitePi μ) (∫ x, F x ∂Measure.infinitePi μ)) := by
  set g : ℕ × Finset ℕ → Lp ℝ 2 (Measure.infinitePi μ) := fun p =>
    if p.1 ∈ p.2 ∧ p.2 ⊆ Iic p.1 then chaosL2 μ p.2 F else 0 with hg
  have hfib : ∀ a, HasSum (fun S => g (a, S)) (condFinL2 μ (Iic a) (gradInfL2 μ a F)) := by
    intro a
    have h := (condFinL2 μ (Iic a)).hasSum (hasSum_ite_gradInfL2 a F)
    refine h.congr_fun fun S => ?_
    by_cases h1 : a ∈ S <;> by_cases h2 : S ⊆ Iic a <;> simp [hg, h1, h2, condFinL2_chaosL2]
  have htot : HasSum g (F - chaosL2 μ ∅ F) := by
    let e : Finset ℕ → ℕ × Finset ℕ := fun S => (S.sup id, S)
    have he : Function.Injective e := fun S T h => congrArg Prod.snd h
    have hg0 : ∀ p ∉ Set.range e, g p = 0 := by
      rintro ⟨a, S⟩ hp
      simp only [hg]
      split_ifs with h
      · refine absurd ⟨S, ?_⟩ hp
        simp only [e, Prod.mk.injEq, and_true]
        exact le_antisymm (Finset.sup_le fun x hx => mem_Iic.1 (h.2 hx))
          (Finset.le_sup (f := id) h.1)
      · rfl
    refine (he.hasSum_iff hg0).1 ?_
    have h1 := (hasSum_chaosL2 F).sub (hasSum_ite_eq ∅ (chaosL2 μ ∅ F))
    refine h1.congr_fun fun S => ?_
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [hg, e]
    · have hmem : S.sup id ∈ S := by
        obtain ⟨m, hm, hmeq⟩ := S.exists_mem_eq_sup hne id
        rw [hmeq]
        exact hm
      have hsub : S ⊆ Iic (S.sup id) := fun x hx => mem_Iic.2 (Finset.le_sup (f := id) hx)
      simp [hg, e, hmem, hsub, hne.ne_empty]
  rw [← chaosL2_empty]
  exact htot.prod_fiberwise hfib

/-- The terms of the Clark formula are orthogonal. -/
theorem inner_condFinL2_gradInfL2_of_lt (F : Lp ℝ 2 (Measure.infinitePi μ)) {a b : ℕ}
    (hab : a < b) :
    inner ℝ (condFinL2 μ (Iic a) (gradInfL2 μ a F))
      (condFinL2 μ (Iic b) (gradInfL2 μ b F)) = 0 := by
  have h0 : gradInfL2 μ b (condFinL2 μ (Iic a) (gradInfL2 μ a F)) = 0 := by
    rw [← ContinuousLinearMap.comp_apply,
      gradInfL2_comp_condFinL2_of_notMem (by simpa using hab), _root_.zero_apply]
  rw [← inner_condFinL2_left, ← inner_gradInfL2_left, ← ContinuousLinearMap.comp_apply
    (gradInfL2 μ b), gradInfL2_comp_condFinL2, ContinuousLinearMap.comp_apply, h0, map_zero,
    inner_zero_left]

/-- **Isometry of the Clark formula**: `‖F - E[F]‖² = ∑_a ‖E[D_a F | X_0, …, X_a]‖²`. -/
theorem hasSum_norm_sq_clark (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    HasSum (fun a => ‖condFinL2 μ (Iic a) (gradInfL2 μ a F)‖ ^ 2)
      (‖F - Lp.const 2 (Measure.infinitePi μ) (∫ x, F x ∂Measure.infinitePi μ)‖ ^ 2) := by
  refine hasSum_norm_sq_of_orthogonal (fun a b hab => ?_) (hasSum_clark F)
  rcases lt_or_gt_of_ne hab with h | h
  · exact inner_condFinL2_gradInfL2_of_lt F h
  · rw [real_inner_comm]
    exact inner_condFinL2_gradInfL2_of_lt F h

/-- **`L²` martingale convergence**: `E[F | X_0, …, X_{n-1}] → F` in `L²`. -/
theorem tendsto_condFinL2_range (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    Tendsto (fun n => condFinL2 μ (range n) F) atTop (𝓝 F) := by
  have h := hasSum_chaosL2 F
  unfold HasSum at h
  simp only [SummationFilter.unconditional_filter] at h
  have hp : Tendsto (fun n => (range n).powerset) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun _ _ h => powerset_mono.2 (range_mono h))
      fun s => ⟨(s.biUnion id).sup id + 1, fun S hS => mem_powerset.2 fun x hx =>
        mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) (mem_biUnion.2 ⟨S, hS, hx⟩)))⟩
  exact (h.comp hp).congr fun n => (condFinL2_eq_sum_powerset _ F).symm

/-! ### The divergence of adapted processes -/

variable (μ) in
/-- The divergence `δ u = ∑_a D_a u_a` of a process `u : ℕ → L²` (the junk value `0` if the
family is not summable). -/
noncomputable def divInfL2 (u : ℕ → Lp ℝ 2 (Measure.infinitePi μ)) :
    Lp ℝ 2 (Measure.infinitePi μ) :=
  ∑' a, gradInfL2 μ a (u a)

/-- For an adapted process, `E[u_a | X_0, …, X_a] = u_a`, the terms `D_a u_a` are orthogonal. -/
theorem inner_gradInfL2_of_adapted {u : ℕ → Lp ℝ 2 (Measure.infinitePi μ)}
    (hu : ∀ a, condFinL2 μ (Iic a) (u a) = u a) {a b : ℕ} (hab : a ≠ b) :
    inner ℝ (gradInfL2 μ a (u a)) (gradInfL2 μ b (u b)) = 0 := by
  have key : ∀ a b, a < b → inner ℝ (gradInfL2 μ a (u a)) (gradInfL2 μ b (u b)) = 0 := by
    intro a b hab
    have h0 : gradInfL2 μ b (gradInfL2 μ a (u a)) = 0 := by
      rw [← hu a, ← ContinuousLinearMap.comp_apply (gradInfL2 μ a), gradInfL2_comp_condFinL2,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (gradInfL2 μ b),
        gradInfL2_comp_condFinL2_of_notMem (by simpa using hab), _root_.zero_apply]
    rw [← inner_gradInfL2_left, h0, inner_zero_left]
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · rw [real_inner_comm]
    exact key b a h

/-- **The divergence of a square-summable adapted process**: `δ u = ∑_a D_a u_a` converges
unconditionally in `L²`. -/
theorem hasSum_divInfL2 {u : ℕ → Lp ℝ 2 (Measure.infinitePi μ)}
    (hu : ∀ a, condFinL2 μ (Iic a) (u a) = u a) (hs : Summable fun a => ‖u a‖ ^ 2) :
    HasSum (fun a => gradInfL2 μ a (u a)) (divInfL2 μ u) :=
  (summable_of_orthogonal (fun _ _ h => inner_gradInfL2_of_adapted hu h)
    (hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun a =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_gradInfL2_le a (u a)) 2)).hasSum

/-- `‖δ u‖² = ∑_a ‖D_a u_a‖²` for a square-summable adapted process. -/
theorem hasSum_norm_sq_divInfL2 {u : ℕ → Lp ℝ 2 (Measure.infinitePi μ)}
    (hu : ∀ a, condFinL2 μ (Iic a) (u a) = u a) (hs : Summable fun a => ‖u a‖ ^ 2) :
    HasSum (fun a => ‖gradInfL2 μ a (u a)‖ ^ 2) (‖divInfL2 μ u‖ ^ 2) :=
  hasSum_norm_sq_of_orthogonal (fun _ _ h => inner_gradInfL2_of_adapted hu h)
    (hasSum_divInfL2 hu hs)

/-- `‖δ u‖² ≤ ∑_a ‖u_a‖²` for a square-summable adapted process. -/
theorem norm_sq_divInfL2_le {u : ℕ → Lp ℝ 2 (Measure.infinitePi μ)}
    (hu : ∀ a, condFinL2 μ (Iic a) (u a) = u a) (hs : Summable fun a => ‖u a‖ ^ 2) :
    ‖divInfL2 μ u‖ ^ 2 ≤ ∑' a, ‖u a‖ ^ 2 :=
  hasSum_le (fun a => pow_le_pow_left₀ (norm_nonneg _) (norm_gradInfL2_le a (u a)) 2)
    (hasSum_norm_sq_divInfL2 hu hs) hs.hasSum

/-- **Duality between the gradient and the divergence**: for every `F ∈ L²` and every
square-summable adapted process `u`, `∑_a ⟪D_a F, u_a⟫ = ⟪F, δ u⟫`, i.e.
`∑_a E[D_a F · u_a] = E[F δ u]`. -/
theorem hasSum_inner_gradInfL2_divInfL2 {u : ℕ → Lp ℝ 2 (Measure.infinitePi μ)}
    (hu : ∀ a, condFinL2 μ (Iic a) (u a) = u a) (hs : Summable fun a => ‖u a‖ ^ 2)
    (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    HasSum (fun a => inner ℝ (gradInfL2 μ a F) (u a)) (inner ℝ F (divInfL2 μ u)) := by
  have h := (hasSum_divInfL2 hu hs).mapL (innerSL ℝ F)
  simp only [innerSL_apply_apply] at h
  simpa only [inner_gradInfL2_left] using h

/-- The integrand of the Clark formula, `u_a = E[D_a F | X_0, …, X_a]`, is adapted. -/
theorem condFinL2_clark (F : Lp ℝ 2 (Measure.infinitePi μ)) (a : ℕ) :
    condFinL2 μ (Iic a) (condFinL2 μ (Iic a) (gradInfL2 μ a F)) =
      condFinL2 μ (Iic a) (gradInfL2 μ a F) := by
  rw [← ContinuousLinearMap.comp_apply, condFinL2_comp_condFinL2_of_subset subset_rfl]

/-- **The Clark formula as a divergence**: `F = E[F] + δ(E[D F | 𝓕])`. -/
theorem divInfL2_clark (F : Lp ℝ 2 (Measure.infinitePi μ)) :
    divInfL2 μ (fun a => condFinL2 μ (Iic a) (gradInfL2 μ a F)) =
      F - Lp.const 2 (Measure.infinitePi μ) (∫ x, F x ∂Measure.infinitePi μ) := by
  have h : ∀ a, gradInfL2 μ a (condFinL2 μ (Iic a) (gradInfL2 μ a F)) =
      condFinL2 μ (Iic a) (gradInfL2 μ a F) := by
    intro a
    rw [← ContinuousLinearMap.comp_apply, gradInfL2_comp_condFinL2,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (gradInfL2 μ a),
      gradInfL2_comp_gradInfL2]
  simp only [divInfL2, h]
  exact (hasSum_clark F).tsum_eq

/-! ### Functions -/

/-- `E[D_a F | X_0, …, X_a]` for a function `F ∈ L²`. -/
theorem condFinL2_gradInfL2_toLp_ae_eq {F : (∀ n, Ω n) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) (a : ℕ) :
    condFinL2 μ (Iic a) (gradInfL2 μ a (hF.toLp F)) =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[F - (Measure.infinitePi μ)[F | sigmaExcept Ω a] |
        Filtration.piLE a] :=
  (condFinL2_Iic_ae_eq a _).trans (condExp_congr_ae (gradInfL2_toLp_ae_eq hF a))

/-- **The Clark formula for functions**, with Mathlib's conditional expectations: for
`F ∈ L²(⨂_n μ_n)`, `∑_{a < n} E[F - E[F | X_j, j ≠ a] | X_0, …, X_a] → F - E[F]` in `L²`. -/
theorem tendsto_eLpNorm_clark_condExp {F : (∀ n, Ω n) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ a ∈ range n, (Measure.infinitePi μ)[F -
        (Measure.infinitePi μ)[F | sigmaExcept Ω a] | Filtration.piLE a] x -
        (F x - ∫ y, F y ∂Measure.infinitePi μ)) 2 (Measure.infinitePi μ)) atTop (𝓝 0) := by
  set G := hF.toLp F
  have hint : ∫ x, G x ∂Measure.infinitePi μ = ∫ x, F x ∂Measure.infinitePi μ :=
    integral_congr_ae hF.coeFn_toLp
  have h := (hasSum_clark G).tendsto_sum_nat
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
  refine h.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum (range n)
      fun a => condFinL2 μ (Iic a) (gradInfL2 μ a G),
    Lp.coeFn_sub G (Lp.const 2 (Measure.infinitePi μ) (∫ x, G x ∂Measure.infinitePi μ)),
    Lp.coeFn_const (p := 2) (μ := Measure.infinitePi μ) (∫ x, G x ∂Measure.infinitePi μ),
    hF.coeFn_toLp, ae_all_iff.2 fun a => condFinL2_gradInfL2_toLp_ae_eq hF a]
    with x h1 h2 h3 h4 h5
  simp only [Pi.sub_apply]
  rw [h1, h2, Pi.sub_apply, h3, h4, Function.const_apply, hint]
  exact congrArg (· - _) (sum_congr rfl fun a _ => h5 a)

/-- **The martingale differences for functions**:
`E[F | 𝓕_{a+1}] - E[F | 𝓕_a] = E[F - E[F | X_j, j ≠ a + 1] | 𝓕_{a+1}]` a.e. for `F ∈ L²`, with
`𝓕_a = σ(X_0, …, X_a)` (Mathlib's `Filtration.piLE`). -/
theorem condExp_piLE_succ_sub_ae_eq {F : (∀ n, Ω n) → ℝ} (hF : MemLp F 2 (Measure.infinitePi μ))
    (a : ℕ) :
    (Measure.infinitePi μ)[F | Filtration.piLE (a + 1)] -
        (Measure.infinitePi μ)[F | Filtration.piLE a] =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[F - (Measure.infinitePi μ)[F | sigmaExcept Ω (a + 1)] |
        Filtration.piLE (a + 1)] := by
  set G := hF.toLp F
  have h := condFinL2_Iic_sub_condFinL2_Iio (μ := μ) (a + 1) G
  rw [Finset.Iio_add_one_eq_Iic] at h
  have h' := congrArg (fun H : Lp ℝ 2 (Measure.infinitePi μ) => (H : (∀ n, Ω n) → ℝ)) h
  filter_upwards [Lp.coeFn_sub (condFinL2 μ (Iic (a + 1)) G) (condFinL2 μ (Iic a) G),
    condFinL2_Iic_ae_eq (a + 1) G, condFinL2_Iic_ae_eq a G,
    condExp_congr_ae (m := Filtration.piLE (a + 1)) hF.coeFn_toLp,
    condExp_congr_ae (m := Filtration.piLE a) hF.coeFn_toLp,
    condFinL2_gradInfL2_toLp_ae_eq hF (a + 1)] with x h1 h2 h3 h4 h5 h6
  have hx := congrFun h' x
  rw [Pi.sub_apply, ← h4, ← h5, ← h2, ← h3, ← h6, ← hx, h1, Pi.sub_apply]

end Nat

end ProbabilityTheory.ProductMalliavin
