/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Unconditional convergence of the Hoeffding (chaos) expansion in `L²`

Let `ι` be an arbitrary index set, `μ_i` probability measures and `P = ⨂_i μ_i`
(`Measure.infinitePi μ`). `HoeffdingDecompositionL2` defines, for a finite set `A` of
coordinates, `condKeep μ A F = E[F | X_i, i ∈ A]` and the Hoeffding components
`hoeffdingKeep μ S F = F_S = ∑_{T ⊆ S} (-1)^{|S \ T|} E[F | X_T]`, proves that they are
orthogonal in `L²` and that `∑_{S ⊆ A} F_S = E[F | X_A]`, and, for `ι = ℕ`, that the partial sums
over the subsets of `{0, …, n}` converge to `F` in `L²`.

Here the expansion is summed over **all** finite sets `S`, with no order and for any index set:
the family `(F_S)_S` of elements of `L²(P)` is summable with sum `F` (`HasSum`), and Parseval holds
as a `HasSum` of real numbers.

The proof does not use the martingale convergence theorem. The components are pairwise orthogonal
and the partial sum over the subsets of `A` is `E[F | X_A]`, of norm at most `‖F‖`. Hence
`∑_S ‖F_S‖² < ∞`, and the family is summable (`OrthogonalFamily.summable_iff_norm_sq_summable`).
Its sum `G` is the limit of `E[F | X_A]` along the finite sets `A`, so `∫_B G = ∫_B F` for every
measurable cylinder `B`. The cylinders are a π-system generating the product σ-algebra, so
`G = F`.

## Main results

* `setIntegral_eq_of_forall_measurableCylinders`: two integrable functions on a product with the
  same integral over every measurable cylinder have the same integral over every measurable set.
* `hasSum_toLp_hoeffdingKeep`: `∑_S F_S = F` in `L²(P)`, unconditionally (Hoeffding 1948, Efron and
  Stein 1981 for finitely many variables).
* `tendsto_eLpNorm_sum_hoeffdingKeep_sub_finset`: the same, for functions,
  `‖∑_{S ∈ s} F_S - F‖₂ → 0` along the finite families `s` of finite sets.
* `hasSum_integral_sq_hoeffdingKeep`: Parseval, `∑_S E[F_S²] = E[F²]` as a `HasSum`.
* `tendsto_eLpNorm_condKeep_sub`: `E[F | X_A] → F` in `L²` along the finite sets `A`, ordered by
  inclusion.
* `tendsto_eLpNorm_sum_hoeffdingKeep_sub_of_tendsto`: the chaos expansion along any sequence of
  finite sets `A_n` tending to `atTop` (for instance an exhaustion of a countable index set).

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948) 293–325, doi:10.1214/aoms/1177730196.
* B. Efron and C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981) 586–596,
  doi:10.1214/aos/1176345462.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology ProbabilityTheory.ProductMalliavin

namespace ProbabilityTheory.ProductMalliavin

section Cylinders

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : Measure (∀ i, Ω i)}

/-- Two integrable functions on a product space with the same integral over every measurable
cylinder have the same integral over every measurable set (Dynkin's π-λ theorem). -/
theorem setIntegral_eq_of_forall_measurableCylinders {f g : (∀ i, Ω i) → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ B ∈ measurableCylinders Ω, ∫ x in B, f x ∂P = ∫ x in B, g x ∂P)
    {B : Set (∀ i, Ω i)} (hB : MeasurableSet B) :
    ∫ x in B, f x ∂P = ∫ x in B, g x ∂P := by
  have huniv : ∫ x, f x ∂P = ∫ x, g x ∂P := by
    simpa using h _ (univ_mem_measurableCylinders Ω)
  induction B, hB using MeasurableSpace.induction_on_inter generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders with
  | empty => simp
  | basic t ht => exact h t ht
  | compl t ht iht => rw [setIntegral_compl ht hf, setIntegral_compl ht hg, iht, huniv]
  | iUnion t htd htm iht =>
    rw [integral_iUnion htm htd hf.integrableOn, integral_iUnion htm htd hg.integrableOn]
    simp_rw [iht]

end Cylinders

section L2

variable {α : Type*} {m : MeasurableSpace α} {P : Measure α}

/-- The inner product of two `L²` classes is the integral of the product. -/
theorem inner_toLp_toLp {f g : α → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

/-- The square of the `L²` norm is the integral of the square. -/
theorem norm_toLp_sq {f : α → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_toLp]
  simp_rw [sq]

/-- `toLp` commutes with finite sums. -/
theorem sum_toLp {κ : Type*} (s : Finset κ) {f : κ → α → ℝ} (hf : ∀ k, MemLp (f k) 2 P) :
    ∑ k ∈ s, (hf k).toLp (f k) = (memLp_finsetSum' s fun k _ => hf k).toLp (∑ k ∈ s, f k) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_fun_finsetSum s fun k => (hf k).toLp (f k),
    (memLp_finsetSum' s fun k _ => hf k).coeFn_toLp,
    (eventually_all_finset s).2 fun k _ => (hf k).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, Finset.sum_apply]
  exact sum_congr rfl h3

end L2

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [DecidableEq ι]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- `‖E[F | X_A]‖₂ ≤ ‖F‖₂`. -/
theorem norm_toLp_condKeep_le {F : (∀ i, Ω i) → ℝ} (hF : MemLp F 2 (Measure.infinitePi μ))
    (A : Finset ι) :
    ‖(memLp_condKeep one_le_two hF A).toLp (condKeep μ A F)‖ ≤ ‖hF.toLp F‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  refine ENNReal.toReal_mono hF.eLpNorm_ne_top ?_
  rw [eLpNorm_congr_ae (condKeep_ae_eq_condExp (hF.integrable one_le_two) A)]
  exact eLpNorm_condExp_le_eLpNorm F one_le_two

/-- `∫_B E[F | X_A] = ∫_B F` for a cylinder `B` with base in the coordinates `A₀ ⊆ A`. -/
theorem setIntegral_condKeep_cylinder {F : (∀ i, Ω i) → ℝ}
    (hF : Integrable F (Measure.infinitePi μ)) {A₀ A : Finset ι} (hA : A₀ ⊆ A)
    {C : Set (∀ i : A₀, Ω i)} (hC : MeasurableSet C) :
    ∫ x in cylinder A₀ C, condKeep μ A F x ∂Measure.infinitePi μ =
      ∫ x in cylinder A₀ C, F x ∂Measure.infinitePi μ := by
  have hB : MeasurableSet (cylinder A₀ C) := hC.cylinder
  have hR : ∀ x y : ∀ i, Ω i, A₀.restrict (A.piecewise x y) = A₀.restrict x := by
    intro x y
    ext j
    exact piecewise_eq_of_mem _ _ _ (hA j.property)
  have hind : (cylinder A₀ C).indicator (condKeep μ A F) =
      condKeep μ A ((cylinder A₀ C).indicator F) := by
    ext x
    classical
    simp only [condKeep, Set.indicator_apply, mem_cylinder, hR]
    split_ifs <;> simp
  rw [← integral_indicator hB, ← integral_indicator hB, hind,
    integral_condKeep (hF.indicator hB)]

/-- The Hoeffding components of `F ∈ L²` as elements of `L²`. -/
private noncomputable abbrev comp {F : (∀ i, Ω i) → ℝ} (hF : MemLp F 2 (Measure.infinitePi μ))
    (S : Finset ι) : Lp ℝ 2 (Measure.infinitePi μ) :=
  (memLp_hoeffdingKeep one_le_two hF S).toLp (hoeffdingKeep μ S F)

/-- **Orthogonality** of the Hoeffding components in `L²`. -/
theorem inner_toLp_hoeffdingKeep_of_ne {F G : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) (hG : MemLp G 2 (Measure.infinitePi μ))
    {S T : Finset ι} (hST : S ≠ T) :
    inner ℝ ((memLp_hoeffdingKeep one_le_two hF S).toLp (hoeffdingKeep μ S F))
      ((memLp_hoeffdingKeep one_le_two hG T).toLp (hoeffdingKeep μ T G)) = 0 := by
  rw [inner_toLp_toLp]
  exact integral_hoeffdingKeep_mul_hoeffdingKeep hF hG hST

/-- The partial sum over the subsets of `A` is `E[F | X_A]`, in `L²`. -/
theorem sum_powerset_toLp_hoeffdingKeep {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) (A : Finset ι) :
    ∑ S ∈ A.powerset, (memLp_hoeffdingKeep one_le_two hF S).toLp (hoeffdingKeep μ S F) =
      (memLp_condKeep one_le_two hF A).toLp (condKeep μ A F) := by
  rw [sum_toLp]
  congr 1
  exact sum_powerset_hoeffdingKeep A F

private theorem orthogonalFamily_span {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    OrthogonalFamily ℝ (fun S : Finset ι => (ℝ ∙ comp hF S : Submodule ℝ _))
      (fun S => (ℝ ∙ comp hF S).subtypeₗᵢ) :=
  orthogonalFamily_iff_pairwise.2 fun _ _ hST =>
    Submodule.isOrtho_span.2 fun _ hu _ hv => by
      rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hv]
      exact inner_toLp_hoeffdingKeep_of_ne hF hF hST

private theorem norm_sum_comp_sq {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) (s : Finset (Finset ι)) :
    ‖∑ S ∈ s, comp hF S‖ ^ 2 = ∑ S ∈ s, ‖comp hF S‖ ^ 2 :=
  (orthogonalFamily_span hF).norm_sum
    (fun S => ⟨comp hF S, Submodule.mem_span_singleton_self _⟩) s

omit [DecidableEq ι] in
private theorem tendsto_powerset :
    Tendsto (fun A : Finset ι => A.powerset) atTop atTop := by
  classical
  exact tendsto_atTop_atTop_of_monotone (fun _ _ h => powerset_mono.2 h) fun s =>
    ⟨s.biUnion id, fun _ hS => mem_powerset.2 (subset_biUnion_of_mem id hS)⟩

/-- **Unconditional chaos expansion**: for `F ∈ L²(⨂_i μ_i)` over an arbitrary index set, the
Hoeffding components `F_S`, `S` ranging over all finite sets of coordinates, are summable in `L²`
with sum `F` (Hoeffding 1948; Efron and Stein 1981). -/
theorem hasSum_toLp_hoeffdingKeep {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    HasSum (fun S : Finset ι => (memLp_hoeffdingKeep one_le_two hF S).toLp (hoeffdingKeep μ S F))
      (hF.toLp F) := by
  -- the family is summable: its partial sums are bounded by `‖F‖²`
  have hsq : Summable fun S : Finset ι => ‖comp hF S‖ ^ 2 := by
    refine summable_of_sum_le (c := ‖hF.toLp F‖ ^ 2) (fun _ => sq_nonneg _) fun u => ?_
    set A := u.biUnion id
    calc ∑ S ∈ u, ‖comp hF S‖ ^ 2 ≤ ∑ S ∈ A.powerset, ‖comp hF S‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg
            (fun S hS => mem_powerset.2 (subset_biUnion_of_mem id hS)) fun _ _ _ => sq_nonneg _
      _ = ‖(memLp_condKeep one_le_two hF A).toLp (condKeep μ A F)‖ ^ 2 := by
          rw [← norm_sum_comp_sq hF, sum_powerset_toLp_hoeffdingKeep hF]
      _ ≤ ‖hF.toLp F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_condKeep_le hF A) 2
  have hsum : Summable fun S : Finset ι => comp hF S :=
    ((orthogonalFamily_span hF).summable_iff_norm_sq_summable
      (fun S => ⟨comp hF S, Submodule.mem_span_singleton_self _⟩)).2 hsq
  set G := ∑' S, comp hF S
  -- `E[F | X_A] → G` along the finite sets `A`
  have hc : Tendsto (fun A : Finset ι => (memLp_condKeep one_le_two hF A).toLp (condKeep μ A F))
      atTop (𝓝 G) := by
    have h := hsum.hasSum
    unfold HasSum at h
    simp only [SummationFilter.unconditional_filter] at h
    refine (h.comp tendsto_powerset).congr fun A => ?_
    exact sum_powerset_toLp_hoeffdingKeep hF A
  -- `G` and `F` have the same integral over every measurable cylinder
  have hcyl : ∀ B ∈ measurableCylinders Ω, ∫ x in B, G x ∂Measure.infinitePi μ =
      ∫ x in B, hF.toLp F x ∂Measure.infinitePi μ := by
    intro B hB
    obtain ⟨A₀, C, hC, rfl⟩ := (mem_measurableCylinders _).1 hB
    have hBm : MeasurableSet (cylinder A₀ C) := hC.cylinder
    have hlim := (tendsto_const_nhds (x := indicatorConstLp 2 hBm (measure_ne_top _ _)
      (1 : ℝ))).inner (𝕜 := ℝ) hc
    simp only [L2.inner_indicatorConstLp_one] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop A₀] with A hA
    rw [setIntegral_congr_ae hBm ((memLp_condKeep one_le_two hF A).coeFn_toLp.mono
        fun x hx _ => hx),
      setIntegral_congr_ae hBm (hF.coeFn_toLp.mono fun x hx _ => hx),
      setIntegral_condKeep_cylinder (hF.integrable one_le_two) hA hC]
  have hGF : G = hF.toLp F := by
    have hGi : Integrable G (Measure.infinitePi μ) := (Lp.memLp G).integrable one_le_two
    have hFi : Integrable (hF.toLp F) (Measure.infinitePi μ) := (Lp.memLp _).integrable one_le_two
    refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq G (hF.toLp F) ENNReal.ofNat_ne_top
      (fun _ _ _ => hGi.integrableOn) (fun _ _ _ => hFi.integrableOn) fun B hB _ => ?_)
    exact setIntegral_eq_of_forall_measurableCylinders hGi hFi hcyl hB
  rw [← hGF]
  exact hsum.hasSum

/-- **Parseval identity** for the unconditional chaos expansion: `∑_S E[F_S²] = E[F²]`, summed
over all finite sets `S` of coordinates. -/
theorem hasSum_integral_sq_hoeffdingKeep {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    HasSum (fun S : Finset ι => ∫ x, hoeffdingKeep μ S F x ^ 2 ∂Measure.infinitePi μ)
      (∫ x, F x ^ 2 ∂Measure.infinitePi μ) := by
  have h := ((continuous_norm.pow 2).tendsto _).comp (hasSum_toLp_hoeffdingKeep hF)
  rw [← norm_toLp_sq hF]
  unfold HasSum
  refine h.congr fun s => ?_
  simp only [Function.comp_apply, Pi.pow_apply]
  rw [norm_sum_comp_sq hF]
  exact sum_congr rfl fun S _ => norm_toLp_sq _

/-- The unconditional chaos expansion for functions: `‖∑_{S ∈ s} F_S - F‖₂ → 0` as the finite
family `s` of finite sets of coordinates grows. -/
theorem tendsto_eLpNorm_sum_hoeffdingKeep_sub_finset {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    Tendsto (fun s : Finset (Finset ι) =>
      eLpNorm (∑ S ∈ s, hoeffdingKeep μ S F - F) 2 (Measure.infinitePi μ)) atTop (𝓝 0) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun s => memLp_finsetSum' s fun S _ => memLp_hoeffdingKeep one_le_two hF S) F hF).1 ?_
  have h := hasSum_toLp_hoeffdingKeep hF
  unfold HasSum at h
  simp only [SummationFilter.unconditional_filter] at h
  exact h.congr fun s => sum_toLp s _

/-- **`L²` convergence of `E[F | X_A]` to `F`** along the finite sets `A` of coordinates, ordered
by inclusion. -/
theorem tendsto_eLpNorm_condKeep_sub {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    Tendsto (fun A : Finset ι => eLpNorm (condKeep μ A F - F) 2 (Measure.infinitePi μ)) atTop
      (𝓝 0) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun A => memLp_condKeep one_le_two hF A) F
    hF).1 ?_
  have h := hasSum_toLp_hoeffdingKeep hF
  unfold HasSum at h
  simp only [SummationFilter.unconditional_filter] at h
  exact (h.comp tendsto_powerset).congr fun A => sum_powerset_toLp_hoeffdingKeep hF A

/-- **Chaos expansion along an exhaustion**: if the finite sets `A_n` tend to `atTop` (for
instance, increase to a countable index set), then `∑_{S ⊆ A_n} F_S → F` in `L²`. -/
theorem tendsto_eLpNorm_sum_hoeffdingKeep_sub_of_tendsto {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) {A : ℕ → Finset ι} (hA : Tendsto A atTop atTop) :
    Tendsto (fun n => eLpNorm (∑ S ∈ (A n).powerset, hoeffdingKeep μ S F - F) 2
      (Measure.infinitePi μ)) atTop (𝓝 0) := by
  simp_rw [sum_powerset_hoeffdingKeep]
  exact (tendsto_eLpNorm_condKeep_sub hF).comp hA

end ProbabilityTheory.ProductMalliavin
