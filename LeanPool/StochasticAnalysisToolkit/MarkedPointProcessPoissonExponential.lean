/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoissonFiltration

/-!
# The exponential formula for the Poisson process, and Kakutani's dichotomy in continuous time

Let `P = mppLaw (poissonMPPKernel ν z₀) μ₀` be the Poisson process with finite mark intensity `ν`
on the canonical space, with initial time `T₀ = s₀` almost surely, and `ψ` a deterministic
measurable factor with `ε ≤ ψ ≤ C`, `0 < ε`, `C < ∞`. For a deterministic factor, the explicit
Girsanov density of `MarkedPointProcessGirsanovPoissonFiltration` splits as

`L^ψ_t = ∏_{k ≥ 1, Tₖ ≤ t} ψ(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (ψ - 1) ds ν(dz))`,

and the exponential factor is deterministic once `T₀ = s₀`. Since `E_P[L^ψ_t] = 1`, this gives the
**exponential formula**

`E_P[∏_{k ≥ 1, Tₖ ≤ t} ψ(Tₖ, Zₖ)] = exp(∫_{(s₀, t] × E} (ψ - 1) ds ν(dz))`.

Applied to `ψ = φ²`, `ψ = φ⁻¹` and `ψ = √φ` it computes, for the density `L_t = L^φ_t` of the
Girsanov transform `Pᵠ` (compensator `φ(t, z) dt ν(dz)`),

* `E_P[L_t²] = exp(∫_{(s₀, t] × E} (φ - 1)²)`,
* `E_P[L_t⁻¹] = exp(∫_{(s₀, t] × E} (φ - 1)² / φ)`,
* `E_P[√L_t] = exp(-½ ∫_{(s₀, t] × E} (√φ - 1)²)` (the Hellinger affinity on `𝓕_t`).

**Kakutani's dichotomy for the Poisson process.** If the Hellinger integral
`∫_{(s₀, ∞] × E} (√φ - 1)² ds ν(dz)` is finite, so that (`φ` being bounded) the `L²` integral
`∫_{(s₀, ∞] × E} (φ - 1)² ds ν(dz)` is finite, the density martingale is bounded in `L²`, hence
uniformly integrable, so `Pᵠ ≪ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`; and its limit `L_∞` is positive
`P`-almost surely because `E_P[Lₙ⁻¹]` stays bounded (Fatou), so `P ≪ Pᵠ` too. If the Hellinger
integral is infinite, `E_P[√Lₙ] → 0`, so `Lₙ → 0` `P`-almost surely (martingale convergence and
Fatou), while `Pᵠ(Lₙ < δ) = E_P[Lₙ; Lₙ < δ] ≤ δ`: the event `{Lₙ → 0}` separates `P` and `Pᵠ`,
which are mutually singular on `𝓕_∞`. Both halves transfer to the predictable change of marks of
`MarkedPointProcessQuasiInvariance` with a deterministic factor.

This replaces the hypothesis "`φ = 1` after a finite time" of
`MarkedPointProcessGirsanovPoissonInfinity` by the sharp
integrability condition, in continuous time.

## Main results

* `uniformIntegrable_of_lintegral_enorm_sq_le`: a family bounded in `L²` is uniformly integrable
  (finite measure, any index set).
* `mppProdAt`, `mppProdAt_of_mem`, `mppProdAt_mul`, `mppProdAt_inv`: the product
  `∏_{k ≥ 1, Tₖ ≤ t} ψ(Tₖ, Zₖ)` over the points before `t`.
* `poissonPredGirsanovDensityAt_eq_mppProdAt_mul`: the density splits as product times
  exponential.
* `lintegral_mppProdAt_mul_exp`, `lintegral_mppProdAt`: **the exponential formula**.
* `lintegral_poissonPredGirsanovDensityAt_sq`, `lintegral_inv_poissonPredGirsanovDensityAt`,
  `lintegral_poissonPredGirsanovDensityAt_rpow_half`: the moments `E L_t²`, `E L_t⁻¹`, `E √L_t`.
* `exists_martingale_poissonPredGirsanovDensityAt_uniformIntegrable_of_lintegral_sq`,
  `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_absolutelyContinuous_of_lintegral_sq`,
  `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_lintegral_sq`,
  `girsanovKernel_poissonMPPKernel_equivalent_of_hellinger`: **`Pᵠ ~ P` on
  `𝓕_∞` under the `L²` or the Hellinger condition**.
* `girsanovKernel_poissonMPPKernel_mutuallySingular`: **`Pᵠ ⟂ P` on `𝓕_∞` when
  the Hellinger integral is infinite**.
* `trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent_of_lintegral_sq`,
  `trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_mutuallySingular`: **the dichotomy for
  a predictable change of marks** with a deterministic factor, both halves.

Not done here: random predictable factors (the exponential formula needs a deterministic `ψ`);
factors which are unbounded or not bounded away from `0`; the exponential formula at `t = ∞`;
initial laws whose time `T₀` is not deterministic (the compensated form
`lintegral_mppProdAt_mul_exp` holds for any initial law).

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§5).
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907.
* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224,
  doi:10.2307/1969123.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Moment bounds and the limiting density -/

section SecondMoment

variable {ι α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **A family bounded in `L²` is uniformly integrable** (finite measure, any index set). -/
theorem uniformIntegrable_of_lintegral_enorm_sq_le [IsFiniteMeasure μ] {f : ι → α → ℝ}
    (hf : ∀ i, StronglyMeasurable (f i)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ i, ∫⁻ a, ‖f i a‖ₑ ^ 2 ∂μ ≤ K) : UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun i => (hf i).aestronglyMeasurable)
    fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, fun _ => le_top⟩
  set C : ℝ≥0 := (K / ε).toNNReal + 1 with hCdef
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by simp [hCdef]
  have hKC : K / C ≤ ε := by
    rw [ENNReal.div_le_iff hC0 ENNReal.coe_ne_top]
    calc K = K / ε * ε := (ENNReal.div_mul_cancel hε.ne' hεt).symm
      _ ≤ C * ε := by
          gcongr
          rw [hCdef, ENNReal.coe_add, ENNReal.coe_toNNReal (ENNReal.div_ne_top hK hε.ne')]
          exact le_self_add
      _ = ε * C := mul_comm _ _
  refine ⟨C, fun i => ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm ((hf i).aestronglyMeasurable.indicator
    (measurableSet_le measurable_const (hf i).measurable.nnNorm))]
  calc ∫⁻ a, ‖{x | C ≤ ‖f i x‖₊}.indicator (f i) a‖ₑ ∂μ ≤ ∫⁻ a, ‖f i a‖ₑ ^ 2 / C ∂μ := by
        refine lintegral_mono fun a => ?_
        by_cases ha : a ∈ {x | C ≤ ‖f i x‖₊}
        · rw [indicator_of_mem ha, ENNReal.le_div_iff_mul_le (Or.inl hC0)
            (Or.inl ENNReal.coe_ne_top), sq]
          gcongr
          rw [← ofReal_norm, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
          exact ENNReal.coe_le_coe.2 ha
        · rw [indicator_of_notMem ha, eNorm_zero]
          exact zero_le
    _ = (∫⁻ a, ‖f i a‖ₑ ^ 2 ∂μ) / C := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hC0)]
    _ ≤ K / C := by gcongr; exact h i
    _ ≤ ε := hKC

end SecondMoment

/-- A nonnegative uniformly integrable martingale with uniformly bounded inverse moments has a
positive limit almost surely. On the terminal σ-algebra, the original measure is absolutely
continuous with respect to the measure defined by the limiting density. -/
theorem trim_absolutelyContinuous_withDensity_limitProcess_of_lintegral_inv_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hmart : Martingale f 𝒢 P)
    (hUI : UniformIntegrable f 1 P) (hnonneg : ∀ t ω, 0 ≤ f t ω)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hinv : ∀ n : ℕ, ∫⁻ ω, (ENNReal.ofReal (f n ω))⁻¹ ∂P ≤ K) :
    P.trim (iSup_le 𝒢.le) ≪
      (P.withDensity fun ω => ENNReal.ofReal ((natFiltration 𝒢).limitProcess
        (fun n : ℕ => f n) P ω)).trim (iSup_le 𝒢.le) := by
  set M : ℕ → Ω → ℝ := fun n => f n
  set M' := (natFiltration 𝒢).limitProcess M P
  have hmartN : Martingale M (natFiltration 𝒢) P :=
    ⟨fun n => hmart.stronglyAdapted n, fun {i j} hij =>
      hmart.condExp_ae_eq (i := (i : ℝ≥0)) (j := (j : ℝ≥0)) (Nat.cast_le.2 hij)⟩
  have hbdd : ⨆ n, eLpNorm (M n) 1 P < ⊤ :=
    (iSup_comp_le (fun t => eLpNorm (f t) 1 P) _).trans_lt hUI.iSup_eLpNorm_lt
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (M' ω)) :=
    hmartN.submartingale.ae_tendsto_limitProcess hbdd
  have hmeas : ∀ n, Measurable fun ω => (ENNReal.ofReal (M n ω))⁻¹ := fun n =>
    ((hmart.stronglyAdapted n).mono (𝒢.le n)).measurable.ennreal_ofReal.inv
  have hliminf : ∫⁻ ω, liminf (fun n => (ENNReal.ofReal (M n ω))⁻¹) atTop ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hK ((lintegral_liminf_le hmeas).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hinv)))
  have hpos : ∀ᵐ ω ∂P, 0 < M' ω := by
    filter_upwards [hconv, ae_lt_top (Measurable.liminf hmeas) hliminf] with ω h1 h2
    have h0 : 0 ≤ M' ω := ge_of_tendsto' h1 fun n => hnonneg n ω
    refine lt_of_le_of_ne h0 fun h => ?_
    rw [← h] at h1
    have h3 : Tendsto (fun n => (ENNReal.ofReal (M n ω))⁻¹) atTop (𝓝 ⊤) := by
      have := (tendsto_inv_iff (G := ℝ≥0∞)).2 (ENNReal.tendsto_ofReal h1)
      simpa using this
    rw [h3.liminf_eq] at h2
    exact lt_irrefl _ h2
  have hM' : Measurable M' := Filtration.stronglyMeasurable_limit_process'.measurable
  exact (withDensity_absolutelyContinuous' hM'.ennreal_ofReal.aemeasurable
    (hpos.mono fun _ h => (ENNReal.ofReal_pos.2 h).ne')).trim (iSup_le 𝒢.le)

/-! ### The product over the points before `t` -/

section ProdAt

variable {E : Type*} [MeasurableSpace E] {ψ ψ' : ℝ≥0∞ × E → ℝ≥0∞} {t : ℝ≥0∞}
  {ω : ℕ → ℝ≥0∞ × E}

variable (ψ t) in
/-- **The product over the points before `t`**: `∏_{k ≥ 1, Tₖ ≤ t} ψ(Tₖ, Zₖ)` on the stratum
`{Tₙ ≤ t < Tₙ₊₁}` containing the outcome, and `0` off the strata (on the explosion event and on
non-increasing paths). -/
noncomputable def mppProdAt (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∑' n, (mppStratum seqTime n t).indicator
    (fun ω => ∏ k ∈ Finset.range n, ψ (ω (k + 1))) ω

omit [MeasurableSpace E] in
theorem mppProdAt_of_mem {n : ℕ} (hω : ω ∈ mppStratum seqTime n t) :
    mppProdAt ψ t ω = ∏ k ∈ Finset.range n, ψ (ω (k + 1)) := by
  rw [mppProdAt, tsum_eq_single n, indicator_of_mem hω]
  intro m hm
  exact indicator_of_notMem (disjoint_left.1 (pairwise_disjoint_mppStratum t hm.symm) hω) _

omit [MeasurableSpace E] in
theorem mppProdAt_of_notMem (h : ω ∉ ⋃ n, mppStratum seqTime n t) : mppProdAt ψ t ω = 0 :=
  tsum_eq_zero_iff.2 fun n => indicator_of_notMem (fun h' => h (mem_iUnion.2 ⟨n, h'⟩)) _

theorem measurable_mppProdAt (hψ : Measurable ψ) (t : ℝ≥0∞) : Measurable (mppProdAt ψ t) :=
  Measurable.tsum fun n => (Finset.measurable_prod _ fun k _ =>
    hψ.comp (measurable_pi_apply (k + 1))).indicator
      (measurableSet_mppStratum_of_measurable measurable_seqTime n t)

omit [MeasurableSpace E] in
/-- The product of the factors is multiplicative in the factor. -/
theorem mppProdAt_mul (ψ ψ' : ℝ≥0∞ × E → ℝ≥0∞) (t : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) :
    mppProdAt (fun q => ψ q * ψ' q) t ω = mppProdAt ψ t ω * mppProdAt ψ' t ω := by
  by_cases h : ω ∈ ⋃ n, mppStratum seqTime n t
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    rw [mppProdAt_of_mem hn, mppProdAt_of_mem hn, mppProdAt_of_mem hn, Finset.prod_mul_distrib]
  · rw [mppProdAt_of_notMem h, mppProdAt_of_notMem h, mppProdAt_of_notMem h, zero_mul]

omit [MeasurableSpace E] in
/-- With a bounded factor, the product over the points before `t` is finite. -/
theorem mppProdAt_ne_top {C : ℝ≥0∞} (hC : C ≠ ⊤) (hψC : ∀ q, ψ q ≤ C) (t : ℝ≥0∞)
    (ω : ℕ → ℝ≥0∞ × E) : mppProdAt ψ t ω ≠ ⊤ := by
  by_cases h : ω ∈ ⋃ n, mppStratum seqTime n t
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    rw [mppProdAt_of_mem hn]
    exact ENNReal.prod_ne_top fun k _ => ne_top_of_le_ne_top hC (hψC _)
  · rw [mppProdAt_of_notMem h]
    exact ENNReal.zero_ne_top

omit [MeasurableSpace E] in
/-- On the strata, the product of the inverse factors is the inverse of the product. -/
theorem mppProdAt_inv (hψ0 : ∀ q, ψ q ≠ 0) (hψt : ∀ q, ψ q ≠ ⊤)
    (h : ω ∈ ⋃ n, mppStratum seqTime n t) :
    mppProdAt (fun q => (ψ q)⁻¹) t ω = (mppProdAt ψ t ω)⁻¹ := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  rw [mppProdAt_of_mem hn, mppProdAt_of_mem hn]
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => ENNReal.inv_mul_cancel (hψ0 _) (hψt _)

end ProdAt

/-! ### The exponential formula -/

section Exponential

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {ψ φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {t : ℝ≥0∞}

/-- For a deterministic factor, the explicit Girsanov density at time `t` splits as the product
over the points before `t` times the exponential of the compensator:
`L_t = ∏_{k ≥ 1, Tₖ ≤ t} ψ(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (ψ - 1) ds ν(dz))`. -/
theorem poissonPredGirsanovDensityAt_eq_mppProdAt_mul (ν : Measure E) (ψ : ℝ≥0∞ × E → ℝ≥0∞)
    (t : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) :
    poissonPredGirsanovDensityAt ν (fun _ p => ψ p.2) t ω = mppProdAt ψ t ω *
      ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
        ((ψ p).toReal - 1) ∂(ennvolume.prod ν))) := by
  rw [poissonPredGirsanovDensityAt, mppProdAt, ← ENNReal.tsum_mul_right]
  congr 1
  funext n
  by_cases h : ω ∈ mppStratum seqTime n t
  · rw [indicator_of_mem h, indicator_of_mem h]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

omit [IsProbabilityMeasure μ₀] in
/-- Under the Poisson process with initial law carried by `{T₀ = s₀}`, `T₀ = s₀` almost surely. -/
theorem ae_seqTime_zero_eq [IsFiniteMeasure ν] (z₀ : E) {s₀ : ℝ≥0∞}
    (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), seqTime 0 ω = s₀ := by
  rw [← map_apply_zero_mppLaw (G := poissonMPPKernel ν z₀) (μ₀ := μ₀)] at hμ₀
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hμ₀

/-- **The exponential formula, compensated form.** For the Poisson process `P` with finite mark
intensity `ν`, a deterministic measurable factor `ε ≤ ψ ≤ C` (`0 < ε`, `C < ∞`) and `t < ∞`,
`E_P[∏_{k ≥ 1, Tₖ ≤ t} ψ(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (ψ - 1) ds ν(dz))] = 1`. -/
theorem lintegral_mppProdAt_mul_exp [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hψ : Measurable ψ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hψε : ∀ q, ε ≤ ψ q) (hψC : ∀ q, ψ q ≤ C)
    (ht : t < ⊤) :
    ∫⁻ ω, mppProdAt ψ t ω * ENNReal.ofReal (Real.exp (-∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
        ((ψ p).toReal - 1) ∂(ennvolume.prod ν))) ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) = 1 := by
  simp_rw [← poissonPredGirsanovDensityAt_eq_mppProdAt_mul]
  exact lintegral_poissonPredGirsanovDensityAt z₀ (fun _ => hψ.comp measurable_snd) hε hC
    (fun _ p => hψε p.2) (fun _ p => hψC p.2) ht

/-- **The exponential formula for the Poisson process** (Jacod 1975). For the Poisson process `P`
with finite mark intensity `ν` and initial time `T₀ = s₀` almost surely, a deterministic
measurable factor `ε ≤ ψ ≤ C` (`0 < ε`, `C < ∞`) and `t < ∞`,
`E_P[∏_{k ≥ 1, Tₖ ≤ t} ψ(Tₖ, Zₖ)] = exp(∫_{(s₀, t] × E} (ψ - 1) ds ν(dz))`. -/
theorem lintegral_mppProdAt [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hψ : Measurable ψ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hψε : ∀ q, ε ≤ ψ q) (hψC : ∀ q, ψ q ≤ C)
    {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀) (ht : t < ⊤) :
    ∫⁻ ω, mppProdAt ψ t ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ENNReal.ofReal (Real.exp (∫ p in Ioc s₀ t ×ˢ univ,
        ((ψ p).toReal - 1) ∂(ennvolume.prod ν))) := by
  have h := lintegral_mppProdAt_mul_exp (ν := ν) (μ₀ := μ₀) z₀ hψ hε hC hψε hψC ht
  rw [lintegral_congr_ae (by
    filter_upwards [ae_seqTime_zero_eq z₀ hμ₀] with ω hω
    rw [hω]), lintegral_mul_const _ (measurable_mppProdAt hψ t)] at h
  rw [ENNReal.eq_inv_of_mul_eq_one_left h, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    Real.exp_neg, inv_inv]

/-- **The second moment of the Girsanov density** for a deterministic factor `ε ≤ φ ≤ C`, initial
time `T₀ = s₀` almost surely and `t < ∞`:
`E_P[L_t²] = exp(∫_{(s₀, t] × E} (φ - 1)² ds ν(dz))`. -/
theorem lintegral_poissonPredGirsanovDensityAt_sq [IsFiniteMeasure ν] [MeasurableSingletonClass E]
    (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q)
    (hφC : ∀ q, φ q ≤ C) {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀) (ht : t < ⊤) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t ω ^ 2
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ENNReal.ofReal (Real.exp (∫ p in Ioc s₀ t ×ˢ univ,
        ((φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν))) := by
  set I₁ := ∫ p in Ioc s₀ t ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) with hI₁
  set I₂ := ∫ p in Ioc s₀ t ×ˢ univ, ((φ p * φ p).toReal - 1) ∂(ennvolume.prod ν) with hI₂
  have hφ2 : Measurable fun q => φ q * φ q := hφ.mul hφ
  have hCC : C * C ≠ ⊤ := ENNReal.mul_ne_top hC hC
  have hexp := lintegral_mppProdAt (ν := ν) z₀ hφ2 (mul_ne_zero hε hε) hCC
    (fun q => mul_le_mul' (hφε q) (hφε q)) (fun q => mul_le_mul' (hφC q) (hφC q)) hμ₀ ht
  have hI : I₂ + (-I₁ + -I₁) =
      ∫ p in Ioc s₀ t ×ˢ univ, ((φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν) := by
    have h1 := integrableOn_toReal_sub_one (ν := ν) hφ hC hφC s₀ ht
    have h2 := integrableOn_toReal_sub_one (ν := ν) hφ2 hCC
      (fun q => mul_le_mul' (hφC q) (hφC q)) s₀ ht
    rw [hI₁, hI₂, ← neg_add, ← integral_add h1 h1, ← integral_neg]
    refine Eq.trans (integral_add h2 (h1.add h1).neg).symm ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, ENNReal.toReal_mul]
    ring
  calc ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t ω ^ 2
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)
      = ∫⁻ ω, mppProdAt (fun q => φ q * φ q) t ω * ENNReal.ofReal (Real.exp (-I₁)) ^ 2
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_seqTime_zero_eq z₀ hμ₀] with ω hω
        rw [poissonPredGirsanovDensityAt_eq_mppProdAt_mul, hω, mppProdAt_mul, mul_pow, sq]
    _ = ENNReal.ofReal (Real.exp I₂) * ENNReal.ofReal (Real.exp (-I₁)) ^ 2 := by
        rw [lintegral_mul_const _ (measurable_mppProdAt hφ2 t), hexp]
    _ = _ := by
        rw [← hI, sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]

/-- The Poisson process does not explode: for `t < ∞`, almost surely the outcome lies in one of
the strata `{Tₙ ≤ t < Tₙ₊₁}`. -/
theorem ae_mem_iUnion_mppStratum_poissonMPPKernel [IsFiniteMeasure ν] (z₀ : E) (ht : t ≠ ⊤) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ ⋃ n, mppStratum seqTime n t := by
  filter_upwards [ae_mppLaw_lt_or_eq_top (μ₀ := μ₀) (G := poissonMPPKernel ν z₀) (fun n x => by
      rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _),
    ae_exists_lt_seqTime_mppLaw_poissonMPPKernel (μ₀ := μ₀) z₀ ht] with ω h1 h2
  exact (mem_iUnion_mppStratum_iff h1 t).2 h2

/-- For a bounded deterministic factor the explicit Girsanov density is finite. -/
theorem poissonPredGirsanovDensityAt_ne_top (hC : C ≠ ⊤) (hψC : ∀ q, ψ q ≤ C) (t : ℝ≥0∞)
    (ω : ℕ → ℝ≥0∞ × E) : poissonPredGirsanovDensityAt ν (fun _ p => ψ p.2) t ω ≠ ⊤ := by
  rw [poissonPredGirsanovDensityAt_eq_mppProdAt_mul]
  exact ENNReal.mul_ne_top (mppProdAt_ne_top hC hψC t ω) ENNReal.ofReal_ne_top

/-- **The inverse moment of the Girsanov density** for a deterministic factor `ε ≤ φ ≤ C`, initial
time `T₀ = s₀` almost surely and `t < ∞`:
`E_P[L_t⁻¹] = exp(∫_{(s₀, t] × E} (φ - 1)² / φ ds ν(dz))`. -/
theorem lintegral_inv_poissonPredGirsanovDensityAt [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (ht : t < ⊤) :
    ∫⁻ ω, (poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t ω)⁻¹
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ENNReal.ofReal (Real.exp (∫ p in Ioc s₀ t ×ˢ univ,
        ((φ p).toReal - 1) ^ 2 / (φ p).toReal ∂(ennvolume.prod ν))) := by
  set I₁ := ∫ p in Ioc s₀ t ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) with hI₁
  set I₃ := ∫ p in Ioc s₀ t ×ˢ univ, (((φ p)⁻¹).toReal - 1) ∂(ennvolume.prod ν) with hI₃
  have hφ0 : ∀ q, φ q ≠ 0 := fun q => (lt_of_lt_of_le (pos_iff_ne_zero.2 hε) (hφε q)).ne'
  have hφt : ∀ q, φ q ≠ ⊤ := fun q => ne_top_of_le_ne_top hC (hφC q)
  have hφi : Measurable fun q => (φ q)⁻¹ := hφ.inv
  have hexp := lintegral_mppProdAt (ν := ν) (μ₀ := μ₀) z₀ hφi (ENNReal.inv_ne_zero.2 hC)
    (ENNReal.inv_ne_top.2 hε) (fun q => ENNReal.inv_le_inv.2 (hφC q))
    (fun q => ENNReal.inv_le_inv.2 (hφε q)) hμ₀ ht
  have hI : I₃ + I₁ = ∫ p in Ioc s₀ t ×ˢ univ,
      ((φ p).toReal - 1) ^ 2 / (φ p).toReal ∂(ennvolume.prod ν) := by
    have h1 := integrableOn_toReal_sub_one (ν := ν) hφ hC hφC s₀ ht
    have h3 := integrableOn_toReal_sub_one (ν := ν) hφi (ENNReal.inv_ne_top.2 hε)
      (fun q => ENNReal.inv_le_inv.2 (hφε q)) s₀ ht
    rw [hI₁, hI₃]
    refine Eq.trans (integral_add h3 h1).symm ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have ha : (φ p).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hφ0 p, hφt p⟩
    simp only [ENNReal.toReal_inv]
    field_simp
    ring
  calc ∫⁻ ω, (poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t ω)⁻¹
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)
      = ∫⁻ ω, mppProdAt (fun q => (φ q)⁻¹) t ω * ENNReal.ofReal (Real.exp I₁)
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_seqTime_zero_eq z₀ hμ₀,
          ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ht.ne] with ω hω hS
        rw [poissonPredGirsanovDensityAt_eq_mppProdAt_mul, hω,
          ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
            (Or.inl (mppProdAt_ne_top hC hφC t ω)), ← mppProdAt_inv hφ0 hφt hS,
          ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv]
    _ = ENNReal.ofReal (Real.exp I₃) * ENNReal.ofReal (Real.exp I₁) := by
        rw [lintegral_mul_const _ (measurable_mppProdAt hφi t), hexp]
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hI]

end Exponential

/-! ### Equivalence on `𝓕_∞` under an `L²` condition -/

section Infinity

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- The integral of `(φ - 1)²` over `(s, t] × E` is at most its integral over `(s, ∞] × E`. -/
theorem setIntegral_toReal_sub_one_sq_le (hφ : Measurable φ)
    {s : ℝ≥0∞}
    (hH : ∫⁻ q in Ioi s ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤)
    (t : ℝ≥0∞) :
    ∫ p in Ioc s t ×ˢ univ, ((φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν) ≤
      (∫⁻ q in Ioi s ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2)
        ∂(ennvolume.prod ν)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
    ((hφ.ennreal_toReal.sub_const 1).pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_mono hH (lintegral_mono_set (prod_mono Ioc_subset_Ioi_self subset_rfl))

/-- The integral of `(φ - 1)² / φ` over `(s, t] × E` is at most
`ε⁻¹ ∫_{(s, ∞] × E} (φ - 1)²` when `ε ≤ φ`. -/
theorem setIntegral_toReal_sub_one_sq_div_le (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    {s : ℝ≥0∞}
    (hH : ∫⁻ q in Ioi s ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤)
    (t : ℝ≥0∞) :
    ∫ p in Ioc s t ×ˢ univ, ((φ p).toReal - 1) ^ 2 / (φ p).toReal ∂(ennvolume.prod ν) ≤
      (∫⁻ q in Ioi s ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν)).toReal *
        ε.toReal⁻¹ := by
  have hm : Measurable fun q => ENNReal.ofReal (((φ q).toReal - 1) ^ 2) :=
    ((hφ.ennreal_toReal.sub_const 1).pow_const 2).ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p => div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    (((hφ.ennreal_toReal.sub_const 1).pow_const 2).div hφ.ennreal_toReal).aestronglyMeasurable]
  calc (∫⁻ p in Ioc s t ×ˢ univ, ENNReal.ofReal (((φ p).toReal - 1) ^ 2 / (φ p).toReal)
        ∂(ennvolume.prod ν)).toReal
      ≤ (∫⁻ q in Ioi s ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) * ENNReal.ofReal ε.toReal⁻¹
          ∂(ennvolume.prod ν)).toReal := by
        refine ENNReal.toReal_mono ?_
          ((lintegral_mono_set (prod_mono Ioc_subset_Ioi_self subset_rfl)).trans
          (lintegral_mono fun q => ?_))
        · rw [lintegral_mul_const _ hm]
          exact ENNReal.mul_ne_top hH ENNReal.ofReal_ne_top
        · have hεt : ε ≠ ⊤ := ne_top_of_le_ne_top hC ((hφε q).trans (hφC q))
          have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε hεt
          have hle : ε.toReal ≤ (φ q).toReal :=
            ENNReal.toReal_mono (ne_top_of_le_ne_top hC (hφC q)) (hφε q)
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← div_eq_mul_inv]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hpos hle)
    _ = _ := by
        rw [lintegral_mul_const _ hm, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.2 ENNReal.toReal_nonneg)]

/-- **Uniform integrability of the density under the `L²` condition**: any version `L'` of the
explicit density `L_t`, `t ≥ 0`, of the Poisson process with initial time `T₀ = s₀` and a
deterministic factor `ε ≤ φ ≤ C` with `∫ (φ - 1)² ds ν(dz) < ∞` is bounded in `L²`, by
`exp(∫ (φ - 1)² ds ν(dz))`, hence uniformly integrable. -/
theorem uniformIntegrable_toReal_of_lintegral_sq [IsFiniteMeasure ν] [MeasurableSingletonClass E]
    (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q)
    (hφC : ∀ q, φ q ≤ C) {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hH : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤)
    {L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞} (hLm : ∀ t, StronglyMeasurable fun ω => (L t ω).toReal)
    (hL' : ∀ t : ℝ≥0, L t =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
      poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t) :
    UniformIntegrable (fun t ω => (L t ω).toReal) 1 (mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  refine uniformIntegrable_of_lintegral_enorm_sq_le
    (K := ENNReal.ofReal (Real.exp
      (∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν)).toReal))
    hLm ENNReal.ofReal_ne_top fun t => ?_
  calc ∫⁻ ω, ‖(L t ω).toReal‖ₑ ^ 2 ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)
      ≤ ∫⁻ ω, L t ω ^ 2 ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
        refine lintegral_mono fun ω => ?_
        gcongr
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t ω ^ 2
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hL' t] with ω h
        rw [h]
    _ = ENNReal.ofReal (Real.exp (∫ p in Ioc s₀ t ×ˢ univ,
          ((φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν))) :=
        lintegral_poissonPredGirsanovDensityAt_sq z₀ hφ hε hC hφε hφC hμ₀ ENNReal.coe_lt_top
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (setIntegral_toReal_sub_one_sq_le hφ hH _))

/-- **The density martingale is bounded in `L²`, hence uniformly integrable** (Jacod 1975, §5).
Let `P` be the Poisson process with finite mark intensity `ν` and initial time `T₀ = s₀` almost
surely, and `Pᵠ` its Girsanov transform with compensator `φ(t, z) dt ν(dz)` for a deterministic
factor `ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) with `∫_{(s₀, ∞] × E} (φ - 1)² ds ν(dz) < ∞`. Then there is a
version `L'` of the explicit density `L_t` which is a real `𝓕_t`-martingale under `P`, uniformly
integrable, and `Pᵠ ≪ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem exists_martingale_poissonPredGirsanovDensityAt_uniformIntegrable_of_lintegral_sq
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hH : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤) :
    ∃ L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      (∀ t, L t =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
        poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t) ∧
      Martingale (fun t ω => (L t ω).toReal)
        (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) ∧
      UniformIntegrable (fun t ω => (L t ω).toReal) 1 (mppLaw (poissonMPPKernel ν z₀) μ₀) ∧
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
        (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  have hy : ∀ n, Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => φ x.2 :=
    fun _ => hφ.comp measurable_snd
  obtain ⟨L, hL, hmart, hiff⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    (G := poissonMPPKernel ν z₀) (y := fun _ p => φ p.2) (μ₀ := μ₀) hy
    (fun n x => by rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _)
    (fun _ => ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel z₀ hφ hε hC hφε hφC
      ENNReal.coe_ne_top)
  have hL' : ∀ t : ℝ≥0, L t =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
      poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t := fun t => by
    have h := mppGirsanovDensityAt_poissonMPPKernel (ν := ν) z₀ hy hε hC (fun _ p => hφε p.2)
      (fun _ p => hφC p.2) (ENNReal.coe_lt_top (r := t))
    rw [← h]
    exact hL t
  have hUI := uniformIntegrable_toReal_of_lintegral_sq z₀ hφ hε hC hφε hφC hμ₀ hH
    (fun t => (hmart.stronglyAdapted t).mono
      ((mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le t)) hL'
  exact ⟨L, hL', hmart, hUI, hiff.1 hUI⟩

/-- **The Poisson process under an `L²` condition: `Pᵠ ≪ P` on `𝓕_∞`**
(Jacod 1975, §5). For the Poisson process `P` with finite mark intensity `ν` and initial time
`T₀ = s₀` almost surely, and a deterministic factor `ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) with
`∫_{(s₀, ∞] × E} (φ - 1)² ds ν(dz) < ∞`, the Girsanov–Poisson law `Pᵠ` is absolutely continuous
with respect to `P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_absolutelyContinuous_of_lintegral_sq
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hH : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) :=
  (exists_martingale_poissonPredGirsanovDensityAt_uniformIntegrable_of_lintegral_sq z₀ hφ hε hC
    hφε hφC hμ₀ hH).choose_spec.2.2.2

/-- **The Poisson process under an `L²` condition: equivalence on `𝓕_∞`**
(Jacod 1975, §5). For the Poisson process `P` with finite mark intensity `ν` and initial time
`T₀ = s₀` almost surely, and a deterministic factor `ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) with
`∫_{(s₀, ∞] × E} (φ - 1)² ds ν(dz) < ∞`, the Girsanov–Poisson law `Pᵠ` and `P` are equivalent on
`𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. The density `L_∞ = lim Lₙ` of `Pᵠ` is positive `P`-almost surely, because
`E_P[Lₙ⁻¹] = exp(∫_{(s₀, n] × E} (φ - 1)² / φ ds ν(dz))` stays bounded (Fatou). -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_lintegral_sq
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hH : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  have hy : ∀ n, Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => φ x.2 :=
    fun _ => hφ.comp measurable_snd
  have hG : ∀ n x, ∀ᵐ q ∂(poissonMPPKernel ν z₀ n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤ :=
    fun n x => by rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _
  have hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
      fun p => φ p.2) μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω := fun _ =>
    ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel z₀ hφ hε hC hφε hφC
      ENNReal.coe_ne_top
  obtain ⟨L, hL', hmart, hUI, hAC⟩ :=
    exists_martingale_poissonPredGirsanovDensityAt_uniformIntegrable_of_lintegral_sq z₀ hφ hε hC
      hφε hφC hμ₀ hH
  have hL (t : ℝ≥0) : L t =ᵐ[P] mppGirsanovDensityAt (poissonMPPKernel ν z₀)
      (fun _ p => φ p.2) t := by
    rw [mppGirsanovDensityAt_poissonMPPKernel z₀ hy hε hC (fun _ p => hφε p.2)
      (fun _ p => hφC p.2) (ENNReal.coe_lt_top (r := t))]
    exact hL' t
  refine ⟨hAC, ?_⟩
  have heq := trim_mppLaw_girsanovKernel_iSup_eq_withDensity_limitProcess hy hG hexpl
    (fun t => hmart.stronglyAdapted t) hL hUI
  let upperBound := ENNReal.ofReal (Real.exp
    ((∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2)
      ∂(ennvolume.prod ν)).toReal * ε.toReal⁻¹))
  have hinv : ∀ n : ℕ, ∫⁻ ω, (ENNReal.ofReal (L n ω).toReal)⁻¹ ∂P ≤ upperBound := fun n => by
    calc ∫⁻ ω, (ENNReal.ofReal (L n ω).toReal)⁻¹ ∂P
        = ∫⁻ ω, (poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) (n : ℝ≥0) ω)⁻¹ ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hL' n] with ω h
          rw [h, ENNReal.ofReal_toReal (poissonPredGirsanovDensityAt_ne_top hC hφC _ _)]
      _ = _ := lintegral_inv_poissonPredGirsanovDensityAt z₀ hφ hε hC hφε hφC hμ₀
          ENNReal.coe_lt_top
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (setIntegral_toReal_sub_one_sq_div_le hφ hε hC hφε hφC hH _))
  rw [heq]
  exact trim_absolutelyContinuous_withDensity_limitProcess_of_lintegral_inv_le (P := P) (𝒢 := 𝒢)
    (f := fun t ω => (L t ω).toReal) hmart hUI (fun _ _ => ENNReal.toReal_nonneg)
    (K := upperBound) ENNReal.ofReal_ne_top hinv

/-- **Equivalence for a change of marks of the Poisson process under an `L²` condition**
(Jacod 1975). Let `P` be the Poisson process with finite mark intensity `ν` and initial time
`T₀ = s₀` almost surely, and `gₙ` a measurable predictable change of marks with a left inverse
`g*ₙ`, keeping the mark `z₀` at `t = ∞`, which pushes the Poisson hazard `1{Tₙ < t} dt ν(dz)` to
`φ(t, z) 1{Tₙ < t} dt ν(dz)` for a deterministic factor `ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) with
`∫_{(s₀, ∞] × E} (φ - 1)² ds ν(dz) < ∞`. Then the law of the changed process and `P` are
equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent_of_lintegral_sq
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E} (hg : ∀ n, Measurable (g n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity φ)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hH : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤) :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
    (y := fun p => φ p.2) (hφ.comp measurable_snd)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1
  rw [map_markChangePath_mppLaw_poissonMPPKernel ν z₀ (φ := fun _ p => φ p.2)
    (fun _ => hφ.comp measurable_snd) hg hleft hgφ hgtop]
  exact trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_lintegral_sq z₀ hφ hε hC
    hφε hφC hμ₀ hH

end Infinity

/-! ### Kakutani's dichotomy: the singular half -/

section Kakutani

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- **The Hellinger affinity of the Poisson process and its Girsanov transform on `𝓕_t`**: for a
deterministic factor `ε ≤ φ ≤ C`, initial time `T₀ = s₀` almost surely and `t < ∞`,
`E_P[√L_t] = exp(-½ ∫_{(s₀, t] × E} (√φ - 1)² ds ν(dz))`. -/
theorem lintegral_poissonPredGirsanovDensityAt_rpow_half [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    {t : ℝ≥0∞} (ht : t < ⊤) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ENNReal.ofReal (Real.exp (-(1 / 2 * ∫ p in Ioc s₀ t ×ˢ univ,
        (√(φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν)))) := by
  have hhalf : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  set ψ : ℝ≥0∞ × E → ℝ≥0∞ := fun q => φ q ^ (1 / 2 : ℝ) with hψdef
  have hψm : Measurable ψ := hφ.pow_const _
  have hψε : ∀ q, ε ^ (1 / 2 : ℝ) ≤ ψ q := fun q => ENNReal.rpow_le_rpow (hφε q) (by norm_num)
  have hψC : ∀ q, ψ q ≤ C ^ (1 / 2 : ℝ) := fun q => ENNReal.rpow_le_rpow (hφC q) (by norm_num)
  have hε' : ε ^ (1 / 2 : ℝ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (h | h)
    · exact hε h.1
    · exact absurd h.2 (by norm_num)
  have hC' : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  have hexp := lintegral_mppProdAt (ν := ν) (μ₀ := μ₀) z₀ hψm hε' hC' hψε hψC hμ₀ ht
  set I₁ := ∫ p in Ioc s₀ t ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) with hI₁
  set I₄ := ∫ p in Ioc s₀ t ×ˢ univ, ((ψ p).toReal - 1) ∂(ennvolume.prod ν) with hI₄
  have hI : I₄ + -I₁ * (1 / 2) = -(1 / 2 * ∫ p in Ioc s₀ t ×ˢ univ,
      (√(φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν)) := by
    have h1 := integrableOn_toReal_sub_one (ν := ν) hφ hC hφC s₀ ht
    have h4 := integrableOn_toReal_sub_one (ν := ν) hψm hC' hψC s₀ ht
    have e1 : -I₁ * (1 / 2) = ∫ p in Ioc s₀ t ×ˢ univ,
        (-(1 / 2) : ℝ) * ((φ p).toReal - 1) ∂(ennvolume.prod ν) := by
      rw [integral_const_mul, hI₁]
      ring
    have e2 : -(1 / 2 * ∫ p in Ioc s₀ t ×ˢ univ, (√(φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν)) =
        ∫ p in Ioc s₀ t ×ˢ univ, (-(1 / 2) : ℝ) * (√(φ p).toReal - 1) ^ 2
          ∂(ennvolume.prod ν) := by
      rw [integral_const_mul]
      ring
    rw [e1, e2, hI₄]
    refine Eq.trans (integral_add h4 (h1.const_mul _)).symm ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hsq := Real.sq_sqrt (ENNReal.toReal_nonneg (a := φ p))
    simp only [hψdef, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    linear_combination (1 / 2 : ℝ) * hsq
  calc ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)
      = ∫⁻ ω, mppProdAt ψ t ω * ENNReal.ofReal (Real.exp (-I₁ * (1 / 2)))
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_seqTime_zero_eq z₀ hμ₀] with ω hω
        have hprod : mppProdAt φ t ω = mppProdAt ψ t ω * mppProdAt ψ t ω := by
          rw [← mppProdAt_mul]
          congr 1
          exact (funext fun q => hhalf (φ q)).symm
        rw [poissonPredGirsanovDensityAt_eq_mppProdAt_mul, hω, hprod,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hhalf,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
    _ = ENNReal.ofReal (Real.exp I₄) * ENNReal.ofReal (Real.exp (-I₁ * (1 / 2))) := by
        rw [lintegral_mul_const _ (measurable_mppProdAt hψm t), hexp]
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hI]

/-- If the Hellinger integral `∫_{(s₀, ∞] × E} (√φ - 1)² ds ν(dz)` is infinite, the Hellinger
integrals over `(s₀, n] × E` tend to infinity. -/
theorem tendsto_setIntegral_sqrt_sub_one_sq_atTop [IsFiniteMeasure ν] (hφ : Measurable φ)
    (hC : C ≠ ⊤) (hφC : ∀ q, φ q ≤ C) {s₀ : ℝ≥0∞}
    (hHinf : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2)
      ∂(ennvolume.prod ν) = ⊤) :
    Tendsto (fun n : ℕ => ∫ p in Ioc s₀ (n : ℝ≥0∞) ×ˢ univ, (√(φ p).toReal - 1) ^ 2
      ∂(ennvolume.prod ν)) atTop atTop := by
  set f : ℝ≥0∞ × E → ℝ := fun p => (√(φ p).toReal - 1) ^ 2 with hfdef
  have hf : Measurable f := (hφ.ennreal_toReal.sqrt.sub_const 1).pow_const 2
  set m : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ p in Ioc s₀ (n : ℝ≥0∞) ×ˢ univ, ENNReal.ofReal (f p) ∂(ennvolume.prod ν) with hmdef
  have hmono : Monotone fun n : ℕ => Ioc s₀ (n : ℝ≥0∞) ×ˢ (univ : Set E) := fun i j hij =>
    prod_mono (Ioc_subset_Ioc_right (Nat.cast_le.2 hij)) subset_rfl
  have hU : ⋃ n : ℕ, Ioc s₀ (n : ℝ≥0∞) ×ˢ (univ : Set E) = Ioo s₀ ⊤ ×ˢ univ := by
    rw [← iUnion_prod_const]
    congr 1
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, h2.trans_lt (ENNReal.natCast_lt_top n)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h2.ne
      exact ⟨n, h1, hn.le⟩
  have htop : ∫⁻ p in Ioo s₀ ⊤ ×ˢ univ, ENNReal.ofReal (f p) ∂(ennvolume.prod ν) = ⊤ := by
    refine Eq.trans (setLIntegral_congr (ae_eq_set.2 ⟨?_, ?_⟩)) hHinf
    · exact measure_mono_null (fun p hp => (hp.2 ⟨hp.1.1.1.trans_le le_rfl, mem_univ _⟩).elim)
        measure_empty
    · refine measure_mono_null (t := {⊤} ×ˢ univ) (fun p hp => ⟨?_, mem_univ _⟩) ?_
      · by_contra h
        exact hp.2 ⟨⟨hp.1.1, lt_top_iff_ne_top.2 h⟩, mem_univ _⟩
      · rw [Measure.prod_prod, ennvolume_singleton, zero_mul]
  have hlim : Tendsto m atTop (𝓝 ⊤) := by
    have h := tendsto_measure_iUnion_atTop
      (μ := (ennvolume.prod ν).withDensity fun p => ENNReal.ofReal (f p)) hmono
    rw [hU, withDensity_apply _ (measurableSet_Ioo.prod MeasurableSet.univ), htop] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, hmdef]
    exact withDensity_apply _ (measurableSet_Ioc.prod MeasurableSet.univ)
  have hfin : ∀ n : ℕ, m n ≠ ⊤ := fun n => by
    have hbd : ∀ p, ENNReal.ofReal (f p) ≤ ENNReal.ofReal (C.toReal + 1) := fun p => by
      refine ENNReal.ofReal_le_ofReal ?_
      have ha := ENNReal.toReal_mono hC (hφC p)
      have hsq := Real.sq_sqrt (ENNReal.toReal_nonneg (a := φ p))
      have hs := Real.sqrt_nonneg (φ p).toReal
      simp only [hfdef]
      nlinarith
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (measurableSet_Ioc.prod MeasurableSet.univ)
      fun p _ => hbd p)
    rw [setLIntegral_const, Measure.prod_prod]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ?_ (measure_ne_top ν _))
    exact ne_top_of_le_ne_top (by rw [ennvolume_Iic]; exact ENNReal.natCast_ne_top n)
      (measure_mono Ioc_subset_Iic_self)
  have heq : ∀ n : ℕ, ∫ p in Ioc s₀ (n : ℝ≥0∞) ×ˢ univ, f p ∂(ennvolume.prod ν) = (m n).toReal :=
    fun n => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
      hf.aestronglyMeasurable
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.1 hlim R.toNNReal] with n hn
  rw [heq]
  calc R ≤ R.toNNReal := Real.le_coe_toNNReal R
    _ ≤ (m n).toReal := ((ENNReal.ofReal_lt_iff_lt_toReal (NNReal.coe_nonneg _) (hfin n)).1
        (by rwa [ENNReal.ofReal_coe_nnreal])).le

/-- **Kakutani's dichotomy for the Poisson process, the singular half** (Kakutani 1948; Jacod
1975, §5). For the Poisson process `P` with finite mark intensity `ν` and initial time `T₀ = s₀`
almost surely, and a deterministic factor `ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) with infinite Hellinger
integral `∫_{(s₀, ∞] × E} (√φ - 1)² ds ν(dz) = ∞`, the Girsanov–Poisson law `Pᵠ` and `P` are
mutually singular on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. Indeed `E_P[√Lₙ] → 0`, so `Lₙ → 0` `P`-almost
surely, while `Pᵠ(Lₙ < δ) = E_P[Lₙ; Lₙ < δ] ≤ δ`. -/
theorem girsanovKernel_poissonMPPKernel_mutuallySingular
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hHinf : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2)
      ∂(ennvolume.prod ν) = ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ⟂ₘ
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Pφ := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀
    with hPφ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  have hy : ∀ n, Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => φ x.2 :=
    fun _ => hφ.comp measurable_snd
  have hG : ∀ n x, ∀ᵐ q ∂(poissonMPPKernel ν z₀ n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤ :=
    fun n x => by rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _
  have hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂Pφ, ∃ n, (t : ℝ≥0∞) < seqTime n ω := fun _ =>
    ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel z₀ hφ hε hC hφε hφC
      ENNReal.coe_ne_top
  obtain ⟨L, hL, hmart, -⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    (G := poissonMPPKernel ν z₀) (y := fun _ p => φ p.2) (μ₀ := μ₀) hy hG hexpl
  have hL' : ∀ t : ℝ≥0, L t =ᵐ[P] poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) t :=
    fun t => by
      have h := mppGirsanovDensityAt_poissonMPPKernel (ν := ν) z₀ hy hε hC (fun _ p => hφε p.2)
        (fun _ p => hφC p.2) (ENNReal.coe_lt_top (r := t))
      rw [← h]
      exact hL t
  set M : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ := fun n ω => (L n ω).toReal with hM
  set M' := (natFiltration 𝒢).limitProcess M P with hM'
  have hmartN : Martingale M (natFiltration 𝒢) P :=
    ⟨fun n => hmart.stronglyAdapted n, fun {i j} hij =>
      hmart.condExp_ae_eq (i := (i : ℝ≥0)) (j := (j : ℝ≥0)) (Nat.cast_le.2 hij)⟩
  have hbdd : ⨆ n, eLpNorm (M n) 1 P < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) ENNReal.one_lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hmart.stronglyAdapted n).mono (𝒢.le n)).aestronglyMeasurable]
    calc ∫⁻ ω, ‖M n ω‖ₑ ∂P ≤ ∫⁻ ω, L n ω ∂P := lintegral_mono fun ω => by
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      _ = ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) (n : ℝ≥0) ω ∂P :=
          lintegral_congr_ae (hL' n)
      _ = 1 := lintegral_poissonPredGirsanovDensityAt z₀ hy hε hC (fun _ p => hφε p.2)
          (fun _ p => hφC p.2) ENNReal.coe_lt_top
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (M' ω)) :=
    hmartN.submartingale.ae_tendsto_limitProcess hbdd
  have hsq : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (M n ω) ^ (1 / 2 : ℝ) ∂P) atTop
      (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(1 / 2 *
        ∫ p in Ioc s₀ ((n : ℝ≥0) : ℝ≥0∞) ×ˢ univ, (√(φ p).toReal - 1) ^ 2
          ∂(ennvolume.prod ν))))) atTop (𝓝 0) := by
      have h1 := (tendsto_setIntegral_sqrt_sub_one_sq_atTop hφ hC hφC hHinf).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
      fun n => ?_
    calc ∫⁻ ω, ENNReal.ofReal (M n ω) ^ (1 / 2 : ℝ) ∂P
        ≤ ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun _ p => φ p.2) (n : ℝ≥0) ω ^ (1 / 2 : ℝ) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hL' n] with ω h
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← h]
          exact ENNReal.ofReal_toReal_le
      _ = _ := lintegral_poissonPredGirsanovDensityAt_rpow_half z₀ hφ hε hC hφε hφC hμ₀
          ENNReal.coe_lt_top
  have hM'0 : ∀ᵐ ω ∂P, M' ω = 0 := by
    have hmeas : ∀ n, Measurable fun ω => ENNReal.ofReal (M n ω) ^ (1 / 2 : ℝ) := fun n =>
      ((hmart.stronglyAdapted n).mono (𝒢.le n)).measurable.ennreal_ofReal.pow_const _
    have hfatou := lintegral_liminf_le (μ := P) (u := atTop) hmeas
    rw [hsq.liminf_eq] at hfatou
    have hz := (lintegral_eq_zero_iff (Measurable.liminf hmeas)).1 (le_antisymm hfatou zero_le)
    filter_upwards [hconv, hz] with ω h1 h2
    have h3 : Tendsto (fun n => ENNReal.ofReal (M n ω) ^ (1 / 2 : ℝ)) atTop
        (𝓝 (ENNReal.ofReal (M' ω) ^ (1 / 2 : ℝ))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_ofReal h1)
    have h2' : ENNReal.ofReal (M' ω) ^ (1 / 2 : ℝ) = 0 := by
      rw [← h3.liminf_eq]
      exact h2
    have h4 : ENNReal.ofReal (M' ω) = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.1 h2' with h | h
      · exact h.1
      · exact absurd h.1 ENNReal.ofReal_ne_top
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 h4)
      (ge_of_tendsto' h1 fun n => ENNReal.toReal_nonneg)
  set A : ℕ → ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k N =>
    ⋂ n, ⋂ (_ : N ≤ n), {ω | M n ω < 1 / ((k : ℝ) + 1)} with hA
  set S := ⋂ k, ⋃ N, A k N with hS
  have hMm : ∀ n, Measurable[⨆ t, 𝒢 t] (M n) := fun n =>
    ((hmart.stronglyAdapted n).mono (le_iSup (fun t => (𝒢 t : MeasurableSpace (ℕ → ℝ≥0∞ × E)))
      (n : ℝ≥0))).measurable
  have hSm : MeasurableSet[⨆ t, 𝒢 t] S :=
    MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_lt (hMm n) measurable_const
  refine ⟨S, hSm, ?_, ?_⟩
  · rw [trim_measurableSet_eq _ hSm]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
    have hmonoA : Monotone (A k) := fun N N' hNN' ω hω => by
      simp only [hA, mem_iInter] at hω ⊢
      exact fun n hn => hω n (hNN'.trans hn)
    calc Pφ S ≤ Pφ (⋃ N, A k N) := measure_mono (iInter_subset _ k)
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          refine le_of_tendsto' (tendsto_measure_iUnion_atTop (μ := Pφ) (s := A k) hmonoA)
            fun N => ?_
          have hNm : MeasurableSet[𝒢 N] {ω | M N ω < 1 / ((k : ℝ) + 1)} :=
            measurableSet_lt (hmart.stronglyAdapted N).measurable measurable_const
          calc Pφ (A k N) ≤ Pφ {ω | M N ω < 1 / ((k : ℝ) + 1)} :=
                measure_mono (iInter₂_subset N le_rfl)
            _ = ∫⁻ ω in {ω | M N ω < 1 / ((k : ℝ) + 1)}, ENNReal.ofReal (L N ω).toReal ∂P :=
                mppLaw_girsanovKernel_eq_setLIntegral_ofReal_toReal hy hG hexpl hL N hNm
            _ ≤ ∫⁻ ω in {ω | M N ω < 1 / ((k : ℝ) + 1)}, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∂P :=
                setLIntegral_mono' (𝒢.le N _ hNm) fun ω hω => ENNReal.ofReal_le_ofReal hω.le
            _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
                rw [setLIntegral_const]
                exact mul_le_of_le_one_right' prob_le_one
      _ ≤ 0 + δ := by
          rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hk.le
  · rw [trim_measurableSet_eq _ hSm.compl]
    refine ae_iff.1 ?_
    filter_upwards [hconv, hM'0] with ω h1 h2
    rw [h2] at h1
    simp only [hS, hA, mem_iInter, mem_iUnion, mem_ofPred_eq]
    intro k
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
    exact ⟨N, fun n hn => hN n hn⟩

/-- For `φ ≤ C`, `∫_S (φ - 1)² ≤ (√C + 1)² ∫_S (√φ - 1)²`. -/
theorem setLIntegral_sq_le_of_hellinger {φ : ℝ≥0∞ × E → ℝ≥0∞} (hφ : Measurable φ)
    (hφC : ∀ q, φ q ≤ C) (hC : C ≠ ⊤) (S : Set (ℝ≥0∞ × E)) :
    ∫⁻ q in S, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤
      ENNReal.ofReal ((√C.toReal + 1) ^ 2) *
        ∫⁻ q in S, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) := by
  have hm : Measurable fun q => ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2) :=
    ((hφ.ennreal_toReal.sqrt.sub_const 1).pow_const 2).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun q => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx := Real.sq_sqrt (ENNReal.toReal_nonneg (a := φ q))
  have hle : √(φ q).toReal ≤ √C.toReal := Real.sqrt_le_sqrt (ENNReal.toReal_mono hC (hφC q))
  have hx0 := Real.sqrt_nonneg (φ q).toReal
  calc ((φ q).toReal - 1) ^ 2 = (√(φ q).toReal - 1) ^ 2 * (√(φ q).toReal + 1) ^ 2 := by
        linear_combination (-((φ q).toReal + √(φ q).toReal ^ 2 - 2)) * hx
    _ ≤ (√(φ q).toReal - 1) ^ 2 * (√C.toReal + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- For `φ ≤ C`, `(φ - 1)² ≤ (√C + 1)² (√φ - 1)²`: a finite Hellinger integral over a set gives a
finite `L²` integral over it. -/
theorem setLIntegral_sq_ne_top_of_hellinger (hφ : Measurable φ) (hφC : ∀ q, φ q ≤ C)
    (hC : C ≠ ⊤) {S : Set (ℝ≥0∞ × E)}
    (hHel : ∫⁻ q in S, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤) :
    ∫⁻ q in S, ENNReal.ofReal (((φ q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHel)
    (setLIntegral_sq_le_of_hellinger hφ hφC hC S)

/-- **Kakutani's dichotomy for the Poisson process, the equivalent half** (Kakutani 1948; Jacod
1975, §5). For the Poisson process `P` with finite mark intensity `ν` and initial time `T₀ = s₀`
almost surely, and a deterministic factor `ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) with finite Hellinger
integral `∫_{(s₀, ∞] × E} (√φ - 1)² ds ν(dz) < ∞`, `Pᵠ` and `P` are equivalent on
`𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. Together with
`girsanovKernel_poissonMPPKernel_mutuallySingular` this is the full dichotomy. -/
theorem girsanovKernel_poissonMPPKernel_equivalent_of_hellinger
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2)]
    {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hHel : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2)
      ∂(ennvolume.prod ν) ≠ ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) :=
  trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_lintegral_sq z₀ hφ hε hC hφε
    hφC hμ₀ (setLIntegral_sq_ne_top_of_hellinger hφ hφC hC hHel)

/-- **Kakutani's dichotomy for a change of marks of the Poisson process, the singular half**.
Under the hypotheses of
`trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent_of_lintegral_sq`, but with
infinite Hellinger integral `∫_{(s₀, ∞] × E} (√φ - 1)² ds ν(dz) = ∞`, the law of the changed
process and `P` are mutually singular on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_mutuallySingular
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E} (hg : ∀ n, Measurable (g n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgφ : ∀ n y', (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity φ)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) {s₀ : ℝ≥0∞} (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
    (hHinf : ∫⁻ q in Ioi s₀ ×ˢ univ, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2)
      ∂(ennvolume.prod ν) = ⊤) :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ⟂ₘ
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
    (y := fun p => φ p.2) (hφ.comp measurable_snd)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1
  rw [map_markChangePath_mppLaw_poissonMPPKernel ν z₀ (φ := fun _ p => φ p.2)
    (fun _ => hφ.comp measurable_snd) hg hleft hgφ hgtop]
  exact girsanovKernel_poissonMPPKernel_mutuallySingular z₀ hφ hε hC hφε hφC
    hμ₀ hHinf

end Kakutani

end ProbabilityTheory.MarkedPointProcess
