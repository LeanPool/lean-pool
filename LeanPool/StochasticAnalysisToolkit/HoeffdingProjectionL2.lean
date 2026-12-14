/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Hoeffding projections as continuous linear maps on `L²`

Let `ι` be finite, `μ_i` probability measures and `P = ⨂_i μ_i`. `HoeffdingDecompositionL2`
defines, for functions, `E_S F(x) = ∫ F(S.piecewise y x) dP(y)` (`condOn`, the conditional
expectation given the coordinates outside `S`) and the Hoeffding components
`F_S = ∑_{T ⊆ S} (-1)^{|S \ T|} E_{T^c} F` (`hoeffding`), with their properties for `MemLp`
functionals. Here they are bundled as continuous linear maps on `Lp ℝ 2 P`:

* `condOnL2 μ S`, Mathlib's `condExpL2` for `σ(X_j, j ∉ S)` followed by the inclusion of the
  subspace, and
* `hoeffdingL2 μ S = ∑_{T ⊆ S} (-1)^{|S \ T|} condOnL2 μ Tᶜ`.

## Main results

* `condOnL2_ae_eq`, `hoeffdingL2_ae_eq`: they agree a.e. with `condOn` and `hoeffding`.
* `isSelfAdjoint_condOnL2`, `condOnL2_comp_condOnL2`, `isStarProjection_condOnL2`: `E_S` is an
  orthogonal projection and `E_S E_T = E_{S ∪ T}`.
* `sum_hoeffdingL2`: `∑_S π_S = id`.
* `inner_hoeffdingL2_hoeffdingL2_of_ne`: the ranges are orthogonal.
* `isSelfAdjoint_hoeffdingL2`, `hoeffdingL2_comp_hoeffdingL2`, `isStarProjection_hoeffdingL2`:
  `π_S` is an orthogonal projection, `π_S π_T = 0` for `S ≠ T`.
* `norm_sq_eq_sum_hoeffdingL2`: Parseval, `‖F‖² = ∑_S ‖π_S F‖²`.

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948) 293–325, doi:10.1214/aoms/1177730196.
* B. Efron, C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981) 586–596,
  doi:10.1214/aos/1176345462.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory.ProductMalliavin

namespace ProbabilityTheory.ProductMalliavin

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [Fintype ι] [DecidableEq ι]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- The conditional expectation `E_S = E[· | X_j, j ∉ S]` as a continuous linear map on `L²`. -/
noncomputable def condOnL2 (S : Finset ι) : Lp ℝ 2 (Measure.pi μ) →L[ℝ] Lp ℝ 2 (Measure.pi μ) :=
  (lpMeas ℝ ℝ (sigmaOutside Ω S) 2 (Measure.pi μ)).subtypeL ∘L
    condExpL2 ℝ ℝ (sigmaOutside_le S)

/-- The Hoeffding projection `π_S = ∑_{T ⊆ S} (-1)^{|S \ T|} E_{T^c}` on `L²`. -/
noncomputable def hoeffdingL2 (S : Finset ι) :
    Lp ℝ 2 (Measure.pi μ) →L[ℝ] Lp ℝ 2 (Measure.pi μ) :=
  ∑ T ∈ S.powerset, ((-1 : ℝ) ^ #(S \ T)) • condOnL2 μ Tᶜ

variable {μ}

/-- `condOnL2` is `condOn` almost everywhere. -/
theorem condOnL2_ae_eq (S : Finset ι) (F : Lp ℝ 2 (Measure.pi μ)) :
    condOnL2 μ S F =ᵐ[Measure.pi μ] condOn μ S F := by
  have hF := Lp.memLp F
  have h1 := hF.condExpL2_ae_eq_condExp (𝕜 := ℝ) (sigmaOutside_le S)
  rw [Lp.toLp_coeFn F hF] at h1
  exact h1.trans (condOn_ae_eq_condExp (hF.integrable one_le_two) S).symm

/-- `hoeffdingL2` is `hoeffding` almost everywhere. -/
theorem hoeffdingL2_ae_eq (S : Finset ι) (F : Lp ℝ 2 (Measure.pi μ)) :
    hoeffdingL2 μ S F =ᵐ[Measure.pi μ] hoeffding μ S F := by
  have h1 : ∀ᵐ x ∂Measure.pi μ, ∀ T ∈ S.powerset, condOnL2 μ Tᶜ F x = condOn μ Tᶜ F x :=
    (Filter.eventually_all_finset _).2 fun T _ => condOnL2_ae_eq Tᶜ F
  have h2 : ∀ᵐ x ∂Measure.pi μ, ∀ T ∈ S.powerset,
      (((-1 : ℝ) ^ #(S \ T)) • condOnL2 μ Tᶜ F) x = (-1 : ℝ) ^ #(S \ T) * condOnL2 μ Tᶜ F x :=
    (Filter.eventually_all_finset _).2 fun T _ => Lp.coeFn_smul _ _
  have h3 := Lp.coeFn_fun_finsetSum S.powerset fun T => ((-1 : ℝ) ^ #(S \ T)) • condOnL2 μ Tᶜ F
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [hoeffdingL2, _root_.sum_apply, _root_.smul_apply]
  rw [hx3, hoeffding, Finset.sum_apply]
  refine sum_congr rfl fun T hT => ?_
  rw [hx2 T hT, hx1 T hT, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)] in
/-- `E_S` is self-adjoint. -/
theorem isSelfAdjoint_condOnL2 (S : Finset ι) : IsSelfAdjoint (condOnL2 μ S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro F G
  exact inner_condExpL2_left_eq_right (sigmaOutside_le S)

/-- `E_S E_T = E_{S ∪ T}` on `L²`. -/
theorem condOnL2_comp_condOnL2 (S T : Finset ι) :
    condOnL2 μ S ∘L condOnL2 μ T = condOnL2 μ (S ∪ T) := by
  ext1 F
  refine Lp.ext ?_
  have hF := Lp.memLp F
  have hTF := Lp.memLp (condOnL2 μ T F)
  filter_upwards [condOnL2_ae_eq S (condOnL2 μ T F),
    condOn_congr_ae (condOnL2_ae_eq T F) S, condOn_condOn_ae (hF.integrable one_le_two) S T,
    condOnL2_ae_eq (S ∪ T) F] with x h1 h2 h3 h4
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, h4]

omit [DecidableEq ι] in
/-- `E_S` is an orthogonal projection. -/
theorem isStarProjection_condOnL2 (S : Finset ι) : IsStarProjection (condOnL2 μ S) :=
  ⟨by
    classical
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def, condOnL2_comp_condOnL2, union_self],
    isSelfAdjoint_condOnL2 S⟩

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)] in
/-- `⟪E_S F, G⟫ = ⟪F, E_S G⟫`. -/
theorem inner_condOnL2_left (S : Finset ι) (F G : Lp ℝ 2 (Measure.pi μ)) :
    inner ℝ (condOnL2 μ S F) G = inner ℝ F (condOnL2 μ S G) := by
  have := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_condOnL2 S) F G
  simpa only [ContinuousLinearMap.coe_coe] using this

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `⟪π_S F, G⟫ = ⟪F, π_S G⟫`. -/
theorem inner_hoeffdingL2_left (S : Finset ι) (F G : Lp ℝ 2 (Measure.pi μ)) :
    inner ℝ (hoeffdingL2 μ S F) G = inner ℝ F (hoeffdingL2 μ S G) := by
  simp only [hoeffdingL2, _root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, inner_condOnL2_left]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `π_S` is self-adjoint. -/
theorem isSelfAdjoint_hoeffdingL2 (S : Finset ι) : IsSelfAdjoint (hoeffdingL2 μ S) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun F G => by
    simpa only [ContinuousLinearMap.coe_coe] using inner_hoeffdingL2_left S F G

/-- **The Hoeffding decomposition**: `∑_S π_S = id` on `L²`. -/
theorem sum_hoeffdingL2 :
    ∑ S, hoeffdingL2 μ S = ContinuousLinearMap.id ℝ (Lp ℝ 2 (Measure.pi μ)) := by
  ext1 F
  refine Lp.ext ?_
  have h1 : ∀ᵐ x ∂Measure.pi μ, ∀ S ∈ (univ : Finset (Finset ι)),
      hoeffdingL2 μ S F x = hoeffding μ S F x :=
    (Filter.eventually_all_finset _).2 fun S _ => hoeffdingL2_ae_eq S F
  filter_upwards [h1, Lp.coeFn_fun_finsetSum univ fun S => hoeffdingL2 μ S F] with x h1 h2
  rw [_root_.sum_apply, h2, ContinuousLinearMap.id_apply, sum_congr rfl h1,
    ← Finset.sum_apply, sum_hoeffding]

/-- **Orthogonality**: `⟪π_S F, π_T G⟫ = 0` for `S ≠ T`. -/
theorem inner_hoeffdingL2_hoeffdingL2_of_ne {S T : Finset ι} (hST : S ≠ T)
    (F G : Lp ℝ 2 (Measure.pi μ)) :
    inner ℝ (hoeffdingL2 μ S F) (hoeffdingL2 μ T G) = 0 := by
  rw [L2.inner_def]
  have h := integral_hoeffding_mul_hoeffding_of_memLp (Lp.memLp F) (Lp.memLp G) hST
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hoeffdingL2_ae_eq S F, hoeffdingL2_ae_eq T G] with x h1 h2
  rw [Real.inner_apply, h1, h2]

/-- `π_S π_T = π_S` if `S = T` and `0` otherwise. -/
theorem hoeffdingL2_comp_hoeffdingL2 (S T : Finset ι) :
    hoeffdingL2 μ S ∘L hoeffdingL2 μ T = if S = T then hoeffdingL2 μ S else 0 := by
  have hne : ∀ {S T : Finset ι}, S ≠ T → hoeffdingL2 μ S ∘L hoeffdingL2 μ T = 0 := by
    intro S T hST
    ext1 F
    refine ext_inner_right ℝ fun G => ?_
    rw [ContinuousLinearMap.comp_apply, _root_.zero_apply, inner_zero_left,
      inner_hoeffdingL2_left, inner_hoeffdingL2_hoeffdingL2_of_ne (Ne.symm hST)]
  split_ifs with hST
  · subst hST
    ext1 F
    have h := congrArg (fun A => A (hoeffdingL2 μ S F)) (sum_hoeffdingL2 (μ := μ))
    simp only [_root_.sum_apply, ContinuousLinearMap.id_apply] at h
    rw [sum_eq_single S (fun T _ hT => by
      rw [← ContinuousLinearMap.comp_apply, hne hT, _root_.zero_apply])
      (fun h => absurd (mem_univ S) h)] at h
    rw [ContinuousLinearMap.comp_apply, h]
  · exact hne hST

/-- `π_S` is an orthogonal projection. -/
theorem isStarProjection_hoeffdingL2 (S : Finset ι) : IsStarProjection (hoeffdingL2 μ S) :=
  ⟨by rw [IsIdempotentElem, ContinuousLinearMap.mul_def, hoeffdingL2_comp_hoeffdingL2,
    ite_eq_left rfl], isSelfAdjoint_hoeffdingL2 S⟩

/-- **Parseval**: `‖F‖² = ∑_S ‖π_S F‖²` in `L²`. -/
theorem norm_sq_eq_sum_hoeffdingL2 (F : Lp ℝ 2 (Measure.pi μ)) :
    ‖F‖ ^ 2 = ∑ S, ‖hoeffdingL2 μ S F‖ ^ 2 := by
  have hF : F = ∑ S, hoeffdingL2 μ S F := by
    conv_lhs => rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) F, ← sum_hoeffdingL2 (μ := μ)]
    rw [_root_.sum_apply]
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [hF]
  rw [sum_inner]
  refine sum_congr rfl fun S _ => ?_
  rw [inner_sum, sum_eq_single S (fun T _ hT => inner_hoeffdingL2_hoeffdingL2_of_ne
    (Ne.symm hT) F F) (fun h => absurd (mem_univ S) h), real_inner_self_eq_norm_sq]

end ProbabilityTheory.ProductMalliavin
