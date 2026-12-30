/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessCompensatedIntegral
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessWatanabePoisson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# The Lévy–Itô jump part of a Poisson random measure

The jump part of a Lévy process, built from a Poisson random measure `N` on `ℝ≥0 × ℝᵈ` of
intensity `dt ⊗ ν`, `ν` a Lévy measure:

`X_t = ∫_{[0, t] × {|x| ≥ 1}} x N(ds, dx) + ∫_{[0, t] × {|x| < 1}} x (N - λ)(ds, dx)`,

with `λ = dt ⊗ ν`, the small jumps being the coordinatewise `L²` integrals of
`MarkedPointProcessCompensatedIntegral` and the large jumps a path-by-path integral, a finite sum
almost surely.

## Main definitions

* `IsLevyMeasure ν`: `ν {0} = 0` and `∫ min(1, |x|²) dν < ∞`, on any normed space.
* `levySmallJumps P N ν t`, `levyLargeJumps N t`, `levyJumpProcess P N ν t = X_t`, on
  `ℝᵈ = EuclideanSpace ℝ ι`.
* `levyAnnulusJumps N ν ε t`: `∫_{[0, t] × {ε < |x| < 1}} x dN - t ∫_{ε < |x| < 1} x dν`, path by
  path.
* `levyWindow N a b`: the marks of the points of `N` in `(a, b] × ℝᵈ`, a random measure on `ℝᵈ`,
  and `levyWindowJumps ν ε h`, the jump functional of a window of length `h`.

## Main results

* `IsLevyMeasure.measure_le_norm_lt_top`, `IsLevyMeasure.setLIntegral_norm_sq_lt_top`,
  `IsLevyMeasure.sigmaFinite`.
* **The small jumps as an `L²` limit**:
  `IsPoissonRandomMeasure.tendsto_eLpNorm_levyAnnulusJumps_sub`,
  `levyAnnulusJumps N ν ε t → levySmallJumps P N ν t` in `L²(P)` as `ε ↓ 0`; coordinatewise,
  `IsPoissonRandomMeasure.tendsto_eLpNorm_levyAnnulusJumps_apply`.
* **Second moment**: `IsPoissonRandomMeasure.lintegral_enorm_sq_levySmallJumps`,
  `E |X_t^small|² = t ∫_{|x| < 1} |x|² dν`.
* **Martingale**: `IsPoissonRandomMeasure.martingale_levySmallJumps`, each coordinate of the small
  jumps is a square-integrable martingale in every filtration in which `N` is adapted and has the
  intensity `1`.
* **Independent increments**: `IsPoissonRandomMeasure.hasIndepIncrements_levyJumpProcess`
  (Mathlib's `HasIndepIncrements`), and independence of the past,
  `IsPoissonRandomMeasure.indep_levyJumpProcess_sub` (`X_b - X_a` is independent of `𝓖_a` in
  every filtration `𝓖` in which `N` has the intensity `1`).
* **Stationary increments**: `IsPoissonRandomMeasure.identDistrib_levyJumpProcess_sub`,
  `X_b - X_a` has the law of `X_{b - a}`; `IsPoissonRandomMeasure.levyJumpProcess_zero_ae_eq`.
* Tools: `IsPoissonRandomMeasure.levyAnnulusIncrement_ae_eq` (an increment is a function of its
  window), `IsPoissonRandomMeasure.isPoissonRandomMeasure_levyWindow` (the window of `(a, b]` is
  Poisson of intensity `(b - a) ν`), `IsPoissonRandomMeasure.tendstoInMeasure_levyWindowJumps`,
  `exists_stronglyMeasurable_ae_eq_comp` (limits in probability of `Φₙ ∘ ρ` are `L ∘ ρ`, with one
  `L` for all random elements of the law of `ρ`), `integrable_of_isIntegerValued`.

## Proof

The `L²` limit is `HasRandomMeasureIntensity.tendsto_compensatedL2Integral` for the
integrands `xᵢ 1_{[0, t] × {εₙ < |x| < 1}}`, which converge to `xᵢ 1_{[0, t] × {|x| < 1}}` by
dominated convergence; on `{N([0, t] × {εₙ < |x| < 1}) < ∞}` their compensated integrals are the
coordinates of `levyAnnulusJumps`. The second moment is Itô's isometry
(`HasRandomMeasureIntensity.eLpNorm_compensatedL2Integral`) summed over the coordinates. For the
increments, `levyAnnulusIncrement_ae_eq` writes the approximation of `X_b - X_a` as
`levyWindowJumps ν εₙ (b - a)` of the window of `(a, b]`, almost surely: a finite
integer-valued measure integrates every function, so the large jumps add over disjoint time
intervals. The approximations converge in probability, so the increment is `L ∘ window` for a
measurable `L` (`exists_stronglyMeasurable_ae_eq_comp`, through an almost surely convergent
subsequence and `limUnder`). Independence then comes from the independence of the restrictions of
`N` to disjoint sets (Tau Ceti's `IsPoissonRandomMeasure.iIndepFun_restrict`, the Poisson
property), independence of the past from Watanabe's characterisation
(`HasRandomMeasureIntensity.indep_restrict_Ioi`, `MarkedPointProcessWatanabePoisson`), and
stationarity from the equality of the laws of the windows of `(a, b]` and `(0, b - a]`
(`IsPoissonRandomMeasure.identDistrib`), with the same `L`.

## Conventions and differences from Jacod

* `ℝᵈ` is `EuclideanSpace ℝ ι`, `ι` finite; `ℝᵈ ∖ {0}` is replaced by `ℝᵈ` with `ν {0} = 0`.
  Time is `ℝ≥0` with `TauCeti.nnvolume`; integrals run over `[0, t]` rather than `(0, t]`, the
  difference `N({0} × ℝᵈ) = 0` being null.
* The small jumps are `L²` classes read through representatives: `X_t` is defined at every `t`,
  each `X_t` is a random variable, but no càdlàg version of `t ↦ X_t` is built (it needs Doob's
  `L²` maximal inequality), and the martingale is the adapted version `t ↦ E[X_t^small | 𝓖_t]`,
  equal to `X_t^small` almost surely at every `t`.
* The limit `ε ↓ 0` is taken over the annuli `{ε < |x| < 1}` along the filter `𝓝[>] 0`.
* Only the jump part is covered: the drift `bt`, the Brownian part and the filtration they
  generate are not.
* Jacod (1979), §III.3b, characterises the processes with independent increments by their
  deterministic characteristics (Theorem 3.51, with the Lévy–Khintchine exponent (3.49) and the
  conditional characteristic function (3.55)). Here the characteristics `(0, 0, dt ⊗ ν)` of the
  jump part are built in, and the independence and stationarity of the increments are proved
  directly; the characteristic function `E e^{i⟨u, X_t⟩}` of (3.49) is not computed (it needs the
  characteristic functional of a Poisson random measure, which Tau Ceti does not have; only its
  Laplace functional is available).

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Chapter III, §3b, (3.49), Theorem 3.51.
* D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press
  (2009), doi:10.1017/CBO9780511809781, §2.4 (the Lévy–Itô decomposition).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2018),
  doi:10.1017/9781316104477, Chapters 3 and 5 (independence of restrictions, mapping).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Lévy measures -/

section LevyMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}

/-- **A Lévy measure**: a measure on a normed space with no mass at `0` and
`∫ min(1, |x|²) ν(dx) < ∞`. It is often defined on `ℝᵈ ∖ {0}`; here it lives on the whole space
and does not charge `0`. -/
structure IsLevyMeasure (ν : Measure E) : Prop where
  /-- no mass at the origin -/
  measure_zero : ν {0} = 0
  /-- the integrability condition -/
  lintegral_lt_top : ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞

namespace IsLevyMeasure

variable [OpensMeasurableSpace E] (hν : IsLevyMeasure ν)
include hν

/-- A Lévy measure is finite away from the origin: `ν {|x| ≥ ε} < ∞` for `ε > 0`. -/
theorem measure_le_norm_lt_top {ε : ℝ} (hε : 0 < ε) : ν {x | ε ≤ ‖x‖} < ∞ := by
  set c := ENNReal.ofReal (min 1 (ε ^ 2))
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact lt_min one_pos (by positivity)
  have hsub : {x : E | ε ≤ ‖x‖} ⊆ {x | c ≤ ENNReal.ofReal (min 1 (‖x‖ ^ 2))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (min_le_min_left 1 (pow_le_pow_left₀ hε.le hx 2))
  have hle := mul_meas_ge_le_lintegral₀ (μ := ν)
    (f := fun x => ENNReal.ofReal (min 1 (‖x‖ ^ 2))) (by fun_prop) c
  exact (measure_mono hsub).trans_lt
    (ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hν.lintegral_lt_top).ne hc)

/-- The small jumps have a finite second moment: `∫_{|x| < 1} |x|² ν(dx) < ∞`. -/
theorem setLIntegral_norm_sq_lt_top : ∫⁻ x in {x | ‖x‖ < 1}, ‖x‖ₑ ^ 2 ∂ν < ∞ := by
  have hS : MeasurableSet {x : E | ‖x‖ < 1} := measurableSet_lt (by fun_prop) measurable_const
  calc ∫⁻ x in {x | ‖x‖ < 1}, ‖x‖ₑ ^ 2 ∂ν
      = ∫⁻ x in {x | ‖x‖ < 1}, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν := by
        refine setLIntegral_congr_fun hS fun x hx => ?_
        have hx' : ‖x‖ ^ 2 ≤ 1 := by
          have := mul_lt_mul'' hx hx (norm_nonneg x) (norm_nonneg x)
          nlinarith [norm_nonneg x]
        rw [min_eq_right hx', ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]
    _ ≤ ∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν := setLIntegral_le_lintegral _ _
    _ < ∞ := hν.lintegral_lt_top

/-- A Lévy measure is σ-finite (Applebaum, p. 29): `{0}` is null and `{|x| ≥ 1/(n+1)}` has finite
mass. -/
theorem sigmaFinite : SigmaFinite ν := by
  refine Measure.sigmaFinite_of_countable (S := range fun n : ℕ =>
    ({0} ∪ {x : E | 1 / ((n : ℝ) + 1) ≤ ‖x‖})) (countable_range _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    refine (measure_union_le _ _).trans_lt ?_
    rw [hν.measure_zero, zero_add]
    exact hν.measure_le_norm_lt_top (by positivity)
  · refine eq_univ_of_forall fun x => mem_sUnion.2 ?_
    by_cases hx : x = 0
    · exact ⟨_, ⟨0, rfl⟩, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
      exact ⟨_, ⟨n, rfl⟩, Or.inr hn.le⟩

end IsLevyMeasure

end LevyMeasure

/-! ### Tools -/

section Tools

/-- The Bochner integral against a measure is a measurable function of the measure (the identity
kernel). -/
private theorem stronglyMeasurable_integral_againstMeasure {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun m : Measure X => ∫ x, f x ∂m :=
  hf.integral_kernel (κ := ⟨id, measurable_id⟩)

/-- **A finite integer-valued measure integrates every measurable function**: it charges
`{|f| > k}` for finitely many `k` only, so `f` is a.e. bounded. -/
theorem integrable_of_isIntegerValued {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ.IsIntegerValued) {f : X → F}
    (hf : StronglyMeasurable f) : Integrable f μ := by
  set A : ℕ → Set X := fun k => {x | (k : ℝ) < ‖f x‖}
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_lt measurable_const hf.norm.measurable
  have hanti : Antitone A := fun j k hjk x (hx : (k : ℝ) < ‖f x‖) =>
    (show (j : ℝ) ≤ k by exact_mod_cast hjk).trans_lt hx
  have hI : ⋂ k, A k = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖f x‖
    exact absurd (mem_iInter.1 hx k) (not_lt.2 hk)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hA k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  rw [hI, measure_empty] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have h0 : μ (A k) = 0 := by
    by_contra hne
    exact absurd (hμ.one_le_apply hne) (not_le.2 hk)
  refine Integrable.of_bound hf.aestronglyMeasurable k ?_
  rw [ae_iff]
  simpa [A, not_le] using h0

/-- `E[|X|²] = ‖X‖₂²` for vector-valued `X`. -/
private theorem lintegral_enorm_sq_eq_eLpNorm_sq_vec {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] {f : α → F} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at this
  exact this.symm

/-- **Dominated convergence in `L²`** for integrands that eventually agree with the limit at every
point and differ from it by at most its size. -/
private theorem tendsto_eLpNorm_sub_of_eventually_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K : ℕ → α → ℝ} {H : α → ℝ} (hK : ∀ n, Measurable (K n))
    (hH : Measurable H) (hH2 : MemLp H 2 μ) (hdom : ∀ n y, ‖K n y - H y‖ₑ ≤ ‖H y‖ₑ)
    (hconv : ∀ y, ∀ᶠ n in atTop, K n y = H y) :
    Tendsto (fun n => eLpNorm (K n - H) 2 μ) atTop (𝓝 0) := by
  have hH2' : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂μ ≠ ∞ := by
    rw [lintegral_eNorm_sq_eq_eLpNorm_sq hH2.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hH2.eLpNorm_ne_top
  have hsq : Tendsto (fun n => ∫⁻ y, ‖K n y - H y‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (fun y => ‖H y‖ₑ ^ 2) (fun n => ((measurable_eNorm.comp ((hK n).sub hH)).pow_const 2))
      (fun n => Eventually.of_forall fun y => pow_le_pow_left₀ zero_le (hdom n y) 2) hH2'
      (Eventually.of_forall fun y => tendsto_const_nhds.congr' ((hconv y).mono fun n hn => by
        simp [hn]))
    rwa [lintegral_zero] at this
  have e : ∀ n, eLpNorm (K n - H) 2 μ = (∫⁻ y, ‖K n y - H y‖ₑ ^ 2 ∂μ) ^ ((2 : ℕ) : ℝ)⁻¹ := by
    intro n
    have := lintegral_eNorm_sq_eq_eLpNorm_sq (μ := μ) (f := K n - H)
      ((hK n).sub hH).aestronglyMeasurable
    simp only [Pi.sub_apply] at this
    rw [this, ENNReal.pow_rpow_inv_natCast two_ne_zero]
  simp_rw [e]
  have := (ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0 |>.comp hsq
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-- **Limits in measure of functions of identically distributed random elements.** If
`Φₙ ∘ ρ₀ → F₀` and `Φₙ ∘ ρ → G` in measure, with `Φₙ` measurable and `ρ`, `ρ₀` of the same law,
then a single measurable `L` has `F₀ = L ∘ ρ₀` and `G = L ∘ ρ` almost surely: `L` is the limit of
`Φₙ` along a subsequence, which converges on a set of full measure for both laws. -/
theorem exists_stronglyMeasurable_ae_eq_comp {Ω Y F : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Y] [NormedAddCommGroup F] [CompleteSpace F] {P : Measure Ω}
    [IsFiniteMeasure P] {ρ₀ ρ : Ω → Y} (hρ₀ : Measurable ρ₀) (hρ : Measurable ρ)
    (hlaw : P.map ρ = P.map ρ₀) {Φ : ℕ → Y → F} (hΦ : ∀ n, StronglyMeasurable (Φ n))
    {F₀ G : Ω → F} (h₀ : TendstoInMeasure P (fun n => Φ n ∘ ρ₀) atTop F₀)
    (h₁ : TendstoInMeasure P (fun n => Φ n ∘ ρ) atTop G) :
    ∃ L : Y → F, StronglyMeasurable L ∧ F₀ =ᵐ[P] L ∘ ρ₀ ∧ G =ᵐ[P] L ∘ ρ := by
  obtain ⟨ns, hns, hae⟩ := h₀.exists_seq_tendsto_ae
  set L : Y → F := fun y => limUnder atTop fun k => Φ (ns k) y
  have hL : StronglyMeasurable L := StronglyMeasurable.limUnder fun k => hΦ (ns k)
  set C := {y | ∃ c, Tendsto (fun k => Φ (ns k) y) atTop (𝓝 c)}
  have hC : MeasurableSet C := StronglyMeasurable.measurableSet_exists_tendsto fun k => hΦ (ns k)
  have hCL : ∀ y ∈ C, Tendsto (fun k => Φ (ns k) y) atTop (𝓝 (L y)) := fun y hy =>
    tendsto_nhds_limUnder hy
  have h0C : ∀ᵐ ω ∂P, ρ₀ ω ∈ C := hae.mono fun ω hω => ⟨_, hω⟩
  have h1C : ∀ᵐ ω ∂P, ρ ω ∈ C := by
    refine (ae_map_iff hρ.aemeasurable hC).1 ?_
    rw [hlaw]
    exact (ae_map_iff hρ₀.aemeasurable hC).2 h0C
  refine ⟨L, hL, ?_, ?_⟩
  · filter_upwards [hae, h0C] with ω h1 h2
    exact tendsto_nhds_unique h1 (hCL _ h2)
  · have hm : TendstoInMeasure P (fun k => Φ (ns k) ∘ ρ) atTop G := h₁.comp hns.tendsto_atTop
    have ha : TendstoInMeasure P (fun k => Φ (ns k) ∘ ρ) atTop (L ∘ ρ) :=
      tendstoInMeasure_of_tendsto_ae
        (fun k => ((hΦ (ns k)).comp_measurable hρ).aestronglyMeasurable)
        (h1C.mono fun ω hω => hCL _ hω)
    exact tendstoInMeasure_ae_unique hm ha

end Tools

/-! ### Vectors of `ℝᵈ` -/

section Euclidean

variable {ι : Type*} [Fintype ι]

/-- `|v|² = ∑ᵢ vᵢ²` in `[0, ∞]`. -/
theorem enorm_sq_euclideanSpace (v : EuclideanSpace ℝ ι) : ‖v‖ₑ ^ 2 = ∑ i, ‖v i‖ₑ ^ 2 := by
  have h := congrArg (· ^ 2) (EuclideanSpace.nnNorm_eq v)
  simp only [NNReal.sq_sqrt] at h
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_pow, h]
  push_cast
  rfl

/-- The coordinates of a Bochner integral in `ℝᵈ`. -/
theorem integral_euclideanSpace_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → EuclideanSpace ℝ ι} (hf : Integrable f μ) (i : ι) :
    (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ := by
  have := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm hf
  simpa using this.symm

omit [Fintype ι] in
/-- A map into `ℝᵈ` with strongly measurable coordinates is strongly measurable. -/
theorem stronglyMeasurable_toLp [Finite ι] {X : Type*} [MeasurableSpace X] {f : ι → X → ℝ}
    (hf : ∀ i, StronglyMeasurable (f i)) :
    StronglyMeasurable fun x => (WithLp.toLp 2 fun i => f i x : EuclideanSpace ℝ ι) :=
  ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => (hf i).measurable))
    |>.stronglyMeasurable

end Euclidean

/-! ### The jump processes -/

section Definitions

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-- The small-jump integrand of the coordinate `i`: `(s, ω, x) ↦ xᵢ 1{|x| < 1}`. -/
noncomputable def levySmallJumpIntegrand (i : ι) (y : (ℝ≥0 × Ω) × EuclideanSpace ℝ ι) : ℝ :=
  {x : EuclideanSpace ℝ ι | ‖x‖ < 1}.indicator (fun x => x i) y.2

/-- **The small jumps** `∫_{[0, t] × {|x| < 1}} x d(N - λ)`, as coordinatewise `L²` integrals
(`compensatedL2Process`) against the compensated measure `N - ds ν(dx)`. -/
noncomputable def levySmallJumps (P : Measure Ω) (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι))
    (ν : Measure (EuclideanSpace ℝ ι)) [SigmaFinite ν] (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => compensatedL2Process P N ν 1 (levySmallJumpIntegrand i) t ω

/-- **The large jumps** `∫_{[0, t] × {|x| ≥ 1}} x N(ds, dx)`, path by path. -/
noncomputable def levyLargeJumps (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι)) (t : ℝ≥0)
    (ω : Ω) : EuclideanSpace ℝ ι :=
  ∫ p in Iic t ×ˢ {x | 1 ≤ ‖x‖}, p.2 ∂N ω

/-- **The jump part of the Lévy–Itô decomposition** (without the drift `bt` and the Brownian
part): `X_t = ∫_{[0, t] × {|x| ≥ 1}} x dN + ∫_{[0, t] × {|x| < 1}} x d(N - λ)`. -/
noncomputable def levyJumpProcess (P : Measure Ω) (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι))
    (ν : Measure (EuclideanSpace ℝ ι)) [SigmaFinite ν] (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  levyLargeJumps N t ω + levySmallJumps P N ν t ω

/-- The annulus `{ε < |x| < 1}`. -/
def levyAnnulus (ε : ℝ) : Set (EuclideanSpace ℝ ι) := {x | ε < ‖x‖ ∧ ‖x‖ < 1}

/-- **The compensated jumps of size in `(ε, 1)`**, path by path,
`∫_{[0, t] × {ε < |x| < 1}} x N(ds, dx) - t ∫_{ε < |x| < 1} x ν(dx)`: the approximations whose
`L²` limit is the small-jump term of the Lévy–Itô decomposition. -/
noncomputable def levyAnnulusJumps (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι))
    (ν : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  ∫ p in Iic t ×ˢ levyAnnulus ε, p.2 ∂N ω - (t : ℝ) • ∫ x in levyAnnulus ε, x ∂ν

omit [Fintype ι] in
/-- The jumps of `N` in the time window `(a, b]`, as a random measure on `ℝᵈ`. -/
noncomputable def levyWindow (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι)) (a b : ℝ≥0) (ω : Ω) :
    Measure (EuclideanSpace ℝ ι) :=
  ((N ω).restrict (Ioc a b ×ˢ univ)).map Prod.snd

/-- The jump functional of a window of length `h` with jump measure `m`: the large jumps plus the
compensated jumps of size in `(ε, 1)`. -/
noncomputable def levyWindowJumps (ν : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) (h : ℝ≥0)
    (m : Measure (EuclideanSpace ℝ ι)) : EuclideanSpace ℝ ι :=
  ∫ x in {x | 1 ≤ ‖x‖}, x ∂m + ∫ x in levyAnnulus ε, x ∂m - (h : ℝ) • ∫ x in levyAnnulus ε, x ∂ν

theorem measurableSet_levyAnnulus (ε : ℝ) : MeasurableSet (levyAnnulus (ι := ι) ε) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem measurableSet_one_le_norm : MeasurableSet {x : EuclideanSpace ℝ ι | 1 ≤ ‖x‖} :=
  measurableSet_le measurable_const (by fun_prop)

variable {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ ι)}

omit [Fintype ι] in
theorem measurable_levyWindow (hN : Measurable N) (a b : ℝ≥0) : Measurable (levyWindow N a b) :=
  (Measure.measurable_map _ measurable_snd).comp
    ((Measure.measurable_restrict (measurableSet_Ioc.prod MeasurableSet.univ)).comp hN)

theorem stronglyMeasurable_levyWindowJumps (ε : ℝ) (h : ℝ≥0) :
    StronglyMeasurable (levyWindowJumps (ι := ι) ν ε h) := by
  have hI : ∀ {S : Set (EuclideanSpace ℝ ι)}, MeasurableSet S →
      StronglyMeasurable fun m : Measure (EuclideanSpace ℝ ι) => ∫ x in S, x ∂m := fun hS =>
    (stronglyMeasurable_integral_againstMeasure stronglyMeasurable_id).comp_measurable
      (Measure.measurable_restrict hS)
  exact ((hI measurableSet_one_le_norm).add (hI (measurableSet_levyAnnulus ε))).sub
    stronglyMeasurable_const

/-- Set integrals of the jumps against a random measure are measurable. -/
private theorem stronglyMeasurable_setIntegral_snd (hN : Measurable N)
    {S : Set (ℝ≥0 × EuclideanSpace ℝ ι)} (hS : MeasurableSet S) :
    StronglyMeasurable fun ω => ∫ p in S, p.2 ∂N ω :=
  (stronglyMeasurable_integral_againstMeasure measurable_snd.stronglyMeasurable).comp_measurable
    ((Measure.measurable_restrict hS).comp hN)

theorem stronglyMeasurable_levyLargeJumps (hN : Measurable N) (t : ℝ≥0) :
    StronglyMeasurable (levyLargeJumps N t) :=
  stronglyMeasurable_setIntegral_snd hN (measurableSet_Iic.prod measurableSet_one_le_norm)

theorem stronglyMeasurable_levyAnnulusJumps (hN : Measurable N) (ε : ℝ) (t : ℝ≥0) :
    StronglyMeasurable (levyAnnulusJumps N ν ε t) :=
  (stronglyMeasurable_setIntegral_snd hN
    (measurableSet_Iic.prod (measurableSet_levyAnnulus ε))).sub stronglyMeasurable_const

theorem stronglyMeasurable_levySmallJumps (P : Measure Ω) [SigmaFinite ν] (t : ℝ≥0) :
    StronglyMeasurable (levySmallJumps P N ν t) :=
  stronglyMeasurable_toLp fun _ => Lp.stronglyMeasurable _

end Definitions

/-! ### Integrands of time and mark -/

section TimeMark

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ν : Measure E}

/-- A function of time and mark is predictable, for every filtration. -/
theorem measurable_predictable_timeMark (ℱ : Filtration ℝ≥0 mΩ) {g : ℝ≥0 × E → ℝ}
    (hg : Measurable g) :
    Measurable[ℱ.predictable.prod inferInstance] fun y : (ℝ≥0 × Ω) × E => g (y.1.1, y.2) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact hg.comp (((measurable_fst_predictable_nnreal ℱ).comp measurable_fst).prodMk
    measurable_snd)

/-- Integrals of functions of time and mark against `P ⊗ ds ν(dx)`. -/
theorem lintegral_compensatorMeasure_one_timeMark [SFinite ν] {g : ℝ≥0 × E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, g (y.1.1, y.2) ∂compensatorMeasure P ν 1 = P univ * ∫⁻ x, g x ∂(nnvolume.prod ν) := by
  rw [lintegral_compensatorMeasure (ψ := 1) measurable_one (f := fun y => g (y.1.1, y.2))
    (hg.comp (by fun_prop))]
  simp only [intensityMeasure_one, Prod.mk.eta]
  rw [lintegral_const, mul_comm]

/-- `∫⁻ |1_{[0, t] × S}(s, x) f(x)|² ds ν(dx) = t ∫⁻_S |f|² dν`. -/
theorem lintegral_enorm_sq_indicator_Iic_prod [SFinite ν] (t : ℝ≥0) {S : Set E}
    (hS : MeasurableSet S) {f : E → ℝ} (hf : Measurable f) :
    ∫⁻ x, ‖(Iic t ×ˢ S).indicator (fun p => f p.2) x‖ₑ ^ 2 ∂(nnvolume.prod ν) =
      t * ∫⁻ x in S, ‖f x‖ₑ ^ 2 ∂ν := by
  have e : ∀ x : ℝ≥0 × E, ‖(Iic t ×ˢ S).indicator (fun p => f p.2) x‖ₑ ^ 2 =
      (Iic t).indicator 1 x.1 * S.indicator (fun z => ‖f z‖ₑ ^ 2) x.2 := fun x => by
    by_cases h1 : x.1 ∈ Iic t <;> by_cases h2 : x.2 ∈ S <;>
      simp [indicator, mem_prod, h1, h2]
  simp_rw [e]
  rw [lintegral_prod_mul (f := (Iic t).indicator 1) (g := S.indicator fun z => ‖f z‖ₑ ^ 2)
    ((measurable_one.indicator measurableSet_Iic).aemeasurable)
    (((measurable_eNorm.comp hf).pow_const 2).indicator hS).aemeasurable,
    lintegral_indicator_one measurableSet_Iic, nnvolume_Iic, lintegral_indicator hS]

/-- `∫⁻ |1_{[0, t] × S}(s, x) f(x)| ds ν(dx) ≤ t ν(S)` for `|f| ≤ 1` on `S`. -/
theorem lintegral_enorm_indicator_Iic_prod_le [SFinite ν] (t : ℝ≥0) {S : Set E}
    (hS : MeasurableSet S) {f : E → ℝ} (hf1 : ∀ x ∈ S, ‖f x‖ ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x, ‖(Iic t ×ˢ S).indicator (fun p => f p.2) x‖ₑ ^ n ∂(nnvolume.prod ν) ≤ t * ν S := by
  calc ∫⁻ x, ‖(Iic t ×ˢ S).indicator (fun p => f p.2) x‖ₑ ^ n ∂(nnvolume.prod ν)
      ≤ ∫⁻ x, (Iic t ×ˢ S).indicator 1 x ∂(nnvolume.prod ν) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Iic t ×ˢ S
        · simp only [indicator_of_mem hx, Pi.one_apply]
          refine pow_le_one₀ zero_le ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 (hf1 x.2 hx.2)
        · simp [indicator_of_notMem hx, hn]
    _ = t * ν S := by
        rw [lintegral_indicator_one (measurableSet_Iic.prod hS), Measure.prod_prod, nnvolume_Iic]

end TimeMark

/-! ### The Lévy–Itô jump part of a Poisson random measure -/

section Poisson

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω}
  {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ ι)}

/-- The cut small-jump integrand is a function of time and mark. -/
theorem indicator_le_levySmallJumpIntegrand (t : ℝ≥0) (i : ι) :
    {y : (ℝ≥0 × Ω) × EuclideanSpace ℝ ι | y.1.1 ≤ t}.indicator (levySmallJumpIntegrand i) =
      fun y => (Iic t ×ˢ {x : EuclideanSpace ℝ ι | ‖x‖ < 1}).indicator (fun p => p.2 i)
        (y.1.1, y.2) := by
  funext y
  by_cases h1 : y.1.1 ≤ t <;> by_cases h2 : ‖y.2‖ < 1 <;>
    simp [levySmallJumpIntegrand, indicator, mem_prod, h1, h2]

theorem measurableSet_norm_lt_one : MeasurableSet {x : EuclideanSpace ℝ ι | ‖x‖ < 1} :=
  measurableSet_lt measurable_norm measurable_const

omit [Fintype ι] in
theorem measurable_euclideanSpace_apply (i : ι) : Measurable fun x : EuclideanSpace ℝ ι => x i :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

/-- `E ∫_{[0, t] × {|x| < 1}} xᵢ² ds ν(dx) = P(Ω) t ∫_{|x| < 1} xᵢ² dν`. -/
theorem lintegral_enorm_sq_levySmallJumpIntegrand [SFinite ν] (t : ℝ≥0) (i : ι) :
    ∫⁻ y, ‖{y : (ℝ≥0 × Ω) × EuclideanSpace ℝ ι | y.1.1 ≤ t}.indicator
        (levySmallJumpIntegrand i) y‖ₑ ^ 2 ∂compensatorMeasure P ν 1 =
      P univ * (t * ∫⁻ x in {x | ‖x‖ < 1}, ‖x i‖ₑ ^ 2 ∂ν) := by
  rw [indicator_le_levySmallJumpIntegrand,
    lintegral_compensatorMeasure_one_timeMark (g := fun x =>
      ‖(Iic t ×ˢ {x : EuclideanSpace ℝ ι | ‖x‖ < 1}).indicator (fun p => p.2 i) x‖ₑ ^ 2)
      ((measurable_eNorm.comp (((measurable_euclideanSpace_apply i).comp measurable_snd).indicator
          (measurableSet_Iic.prod measurableSet_norm_lt_one))).pow_const 2),
    lintegral_enorm_sq_indicator_Iic_prod t measurableSet_norm_lt_one (f := fun x => x i)
      (measurable_euclideanSpace_apply i)]

theorem measurable_levySmallJumpIntegrand_cut (t : ℝ≥0) (i : ι) :
    Measurable ({y : (ℝ≥0 × Ω) × EuclideanSpace ℝ ι | y.1.1 ≤ t}.indicator
      (levySmallJumpIntegrand i)) := by
  rw [indicator_le_levySmallJumpIntegrand]
  exact (((measurable_euclideanSpace_apply i).comp measurable_snd).indicator
    (measurableSet_Iic.prod measurableSet_norm_lt_one)).comp (by fun_prop)

/-- The cut small-jump integrand is square integrable against `P ⊗ ds ν(dx)`. -/
theorem memLp_levySmallJumpIntegrand [IsFiniteMeasure P] [SFinite ν] (hν : IsLevyMeasure ν)
    (t : ℝ≥0) (i : ι) :
    MemLp ({y : (ℝ≥0 × Ω) × EuclideanSpace ℝ ι | y.1.1 ≤ t}.indicator
      (levySmallJumpIntegrand i)) 2 (compensatorMeasure P ν 1) := by
  have hm := measurable_levySmallJumpIntegrand_cut (mΩ := mΩ) t i
  have h2 := lintegral_enorm_sq_levySmallJumpIntegrand (P := P) (ν := ν) t i
  rw [lintegral_eNorm_sq_eq_eLpNorm_sq hm.aestronglyMeasurable] at h2
  have hlt : eLpNorm ({y : (ℝ≥0 × Ω) × EuclideanSpace ℝ ι | y.1.1 ≤ t}.indicator
      (levySmallJumpIntegrand i)) 2 (compensatorMeasure P ν 1) ^ 2 < ∞ := by
    rw [h2]
    refine ENNReal.mul_lt_top (measure_lt_top P univ) (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
    refine lt_of_le_of_lt (setLIntegral_mono (by fun_prop) fun x _ => ?_)
      hν.setLIntegral_norm_sq_lt_top
    exact pow_le_pow_left₀ zero_le (by
      simpa [eNorm_le_iff_norm_le] using PiLp.norm_apply_le x i) 2
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((ENNReal.pow_lt_top_iff.1 hlt).resolve_right two_ne_zero)

theorem measurable_predictable_levySmallJumpIntegrand (ℱ : Filtration ℝ≥0 mΩ) (i : ι) :
    Measurable[ℱ.predictable.prod inferInstance] (levySmallJumpIntegrand (Ω := Ω) i) :=
  measurable_predictable_timeMark ℱ (g := fun p => {x : EuclideanSpace ℝ ι | ‖x‖ < 1}.indicator
    (fun x => x i) p.2) (((measurable_euclideanSpace_apply i).indicator
      measurableSet_norm_lt_one).comp measurable_snd)

/-- The integrand of the compensated jumps of size in `(ε, 1)`, coordinate `i`, on `[0, t]`. -/
private theorem measurable_annulusIntegrand (ε : ℝ) (t : ℝ≥0) (i : ι) :
    Measurable fun p : ℝ≥0 × EuclideanSpace ℝ ι =>
      (Iic t ×ˢ levyAnnulus ε).indicator (fun p => p.2 i) p :=
  ((measurable_euclideanSpace_apply i).comp measurable_snd).indicator
    (measurableSet_Iic.prod (measurableSet_levyAnnulus ε))

/-- The coordinates of a vector of the annulus are at most `1`. -/
private theorem norm_apply_le_one_of_mem_levyAnnulus {ε : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ levyAnnulus ε) (i : ι) : ‖x i‖ ≤ 1 :=
  (PiLp.norm_apply_le x i).trans hx.2.le

/-- The annulus has finite mass. -/
private theorem measure_levyAnnulus_lt_top (hν : IsLevyMeasure ν) {ε : ℝ} (hε : 0 < ε) :
    ν (levyAnnulus ε) < ∞ :=
  (measure_mono (t := {x | ε ≤ ‖x‖}) fun x (hx : x ∈ levyAnnulus ε) => hx.1.le).trans_lt
    (hν.measure_le_norm_lt_top hε)

/-- The annulus integrand is in `L¹ ∩ L²(P ⊗ ds ν(dx))`. -/
private theorem memLp_annulusIntegrand [IsFiniteMeasure P] [SFinite ν] (hν : IsLevyMeasure ν)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) (i : ι) {p : ℕ} (hp : p ≠ 0) :
    ∫⁻ y, ‖(Iic t ×ˢ levyAnnulus ε).indicator (fun p => p.2 i)
      (y.1.1, y.2)‖ₑ ^ p ∂compensatorMeasure (mΩ := mΩ) P ν 1 < ∞ := by
  rw [lintegral_compensatorMeasure_one_timeMark (g := fun x =>
    ‖(Iic t ×ˢ levyAnnulus ε).indicator (fun p => p.2 i) x‖ₑ ^ p)
    ((measurable_eNorm.comp (measurable_annulusIntegrand ε t i)).pow_const p)]
  refine ENNReal.mul_lt_top (measure_lt_top P univ) (lt_of_le_of_lt
    (lintegral_enorm_indicator_Iic_prod_le t (measurableSet_levyAnnulus ε) (f := fun x => x i)
      (fun x hx => norm_apply_le_one_of_mem_levyAnnulus hx i) hp) ?_)
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_levyAnnulus_lt_top hν hε)

/-- **The pathwise compensated sum is a compensated integral**: where
`N([0, t] × {ε < |x| < 1}) < ∞`, the coordinate `i` of `levyAnnulusJumps` is `∫ K d(N - λ)` for
`K = xᵢ 1_{[0, t] × {ε < |x| < 1}}`. -/
private theorem compensatedIntegral_annulusIntegrand [SFinite ν] (hν : IsLevyMeasure ν) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) (i : ι) {ω : Ω} (hfin : N ω (Iic t ×ˢ levyAnnulus ε) < ∞) :
    compensatedIntegral N ν 1 (fun y => (Iic t ×ˢ levyAnnulus ε).indicator (fun p => p.2 i)
      (y.1.1, y.2)) ω = levyAnnulusJumps N ν ε t ω i := by
  set A := levyAnnulus (ι := ι) ε
  have hA := measurableSet_levyAnnulus (ι := ι) ε
  have hS : MeasurableSet (Iic t ×ˢ A) := measurableSet_Iic.prod hA
  have hint : IntegrableOn Prod.snd (Iic t ×ˢ A) (N ω) := by
    have : IsFiniteMeasure ((N ω).restrict (Iic t ×ˢ A)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1
      ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => hx.2.2.le))
  have hνA : IntegrableOn (fun x => x) A ν := by
    have : IsFiniteMeasure (ν.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_levyAnnulus_lt_top hν hε⟩
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1
      ((ae_restrict_iff' hA).2 (Eventually.of_forall fun x hx => hx.2.le))
  have e : ∀ x : ℝ≥0 × EuclideanSpace ℝ ι, (Iic t ×ˢ A).indicator (fun p => p.2 i) x =
      (Iic t).indicator 1 x.1 * A.indicator (fun z => z i) x.2 := fun x => by
    by_cases h1 : x.1 ∈ Iic t <;> by_cases h2 : x.2 ∈ A <;> simp [indicator, mem_prod, h1, h2]
  simp only [compensatedIntegral, intensityMeasure_one, Prod.mk.eta]
  rw [integral_indicator hS, ← integral_euclideanSpace_apply hint]
  simp_rw [e]
  rw [integral_prod_mul (f := (Iic t).indicator 1) (g := A.indicator fun z => z i),
    integral_indicator_one measurableSet_Iic, integral_indicator hA,
    ← integral_euclideanSpace_apply hνA]
  simp [levyAnnulusJumps, Measure.real, nnvolume_Iic, A]

/-- **The small jumps are the `L²` limit of the compensated jumps of size in `(εₙ, 1)`**,
coordinate by coordinate, for every sequence `εₙ ↓ 0`. -/
theorem IsPoissonRandomMeasure.tendsto_eLpNorm_levyAnnulusJumps_apply [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) (t : ℝ≥0) (i : ι)
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => levyAnnulusJumps N ν (ε n) t ω i -
      levySmallJumps P N ν t ω i) 2 P) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  set 𝓖 := poissonFiltration N h.measurable
  have h1 := IsPoissonRandomMeasure.hasRandomMeasureIntensity h
  have hξ := IsPoissonRandomMeasure.isAdaptedRandomMeasure h
    (IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h)
  have hs := IsPoissonRandomMeasure.ae_isTimeSimple h
  set H := {y : (ℝ≥0 × Ω) × EuclideanSpace ℝ ι | y.1.1 ≤ t}.indicator (levySmallJumpIntegrand i)
  set K : ℕ → (ℝ≥0 × Ω) × EuclideanSpace ℝ ι → ℝ := fun n y =>
    (Iic t ×ˢ levyAnnulus (ε n)).indicator (fun p => p.2 i) (y.1.1, y.2)
  have hHp : Measurable[𝓖.predictable.prod inferInstance] H := by
    rw [show H = _ from indicator_le_levySmallJumpIntegrand t i]
    exact measurable_predictable_timeMark 𝓖 (((measurable_euclideanSpace_apply i).comp
      measurable_snd).indicator (measurableSet_Iic.prod measurableSet_norm_lt_one))
  have hKp : ∀ n, Measurable[𝓖.predictable.prod inferInstance] (K n) := fun n =>
    measurable_predictable_timeMark 𝓖 (measurable_annulusIntegrand (ε n) t i)
  have hKm : ∀ n, Measurable (K n) := fun n =>
    (measurable_annulusIntegrand (ε n) t i).comp (by fun_prop)
  have hKi : ∀ n, Integrable (K n) (compensatorMeasure P ν 1) := fun n =>
    ⟨(hKm n).aestronglyMeasurable, by
      simpa [HasFiniteIntegral] using memLp_annulusIntegrand hν (hε0 n) t i one_ne_zero⟩
  have hK2 : ∀ n, MemLp (K n) 2 (compensatorMeasure P ν 1) := fun n => by
    have h2 := memLp_annulusIntegrand (P := P) hν (hε0 n) t i two_ne_zero
    rw [lintegral_eNorm_sq_eq_eLpNorm_sq (hKm n).aestronglyMeasurable] at h2
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero)
  have hKH : Tendsto (fun n => eLpNorm (K n - H) 2 (compensatorMeasure P ν 1)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_eventually_eq hKm
      (measurable_levySmallJumpIntegrand_cut t i) (memLp_levySmallJumpIntegrand hν t i)
      (fun n y => ?_) (fun y => ?_)
    · rw [show H = _ from indicator_le_levySmallJumpIntegrand t i]
      by_cases h1 : y.1.1 ≤ t <;> by_cases h2 : ε n < ‖y.2‖ <;> by_cases h3 : ‖y.2‖ < 1 <;>
        simp [K, levyAnnulus, indicator, mem_prod, h1, h2, h3]
    · rw [show H = _ from indicator_le_levySmallJumpIntegrand t i]
      by_cases hy : y.2 = 0
      · exact Eventually.of_forall fun n => by simp [K, indicator, hy]
      · filter_upwards [hε.eventually (gt_mem_nhds (norm_pos_iff.2 hy))] with n hn
        by_cases h1 : y.1.1 ≤ t <;> by_cases h3 : ‖y.2‖ < 1 <;>
          simp [K, levyAnnulus, indicator, mem_prod, h1, hn, h3]
  have hconv := h1.tendsto_compensatedL2Integral hξ hs hHp (memLp_levySmallJumpIntegrand hν t i)
    hKp hKi hK2 hKH
  refine hconv.congr fun n => eLpNorm_congr_ae ?_
  have hfin : ∀ᵐ ω ∂P, N ω (Iic t ×ˢ levyAnnulus (ε n)) < ∞ :=
    h.ae_lt_top (measurableSet_Iic.prod (measurableSet_levyAnnulus _)) (by
      rw [Measure.prod_prod, nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_levyAnnulus_lt_top hν (hε0 n)))
  filter_upwards [hfin] with ω hω
  simp only [Pi.sub_apply, K, compensatedIntegral_annulusIntegrand hν (hε0 n) t i hω,
    levySmallJumps, PiLp.toLp_apply, compensatedL2Process, H]

/-- `‖X‖₂² = ∑ᵢ ‖Xᵢ‖₂²` for a random vector of `ℝᵈ`. -/
theorem eLpNorm_sq_euclideanSpace {X : Ω → EuclideanSpace ℝ ι}
    (hX : AEStronglyMeasurable X P) :
    eLpNorm X 2 P ^ 2 = ∑ i, eLpNorm (fun ω => X ω i) 2 P ^ 2 := by
  have hXi : ∀ i, AEStronglyMeasurable (fun ω => X ω i) P := fun i =>
    ((measurable_euclideanSpace_apply i).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  rw [← lintegral_enorm_sq_eq_eLpNorm_sq_vec hX]
  simp_rw [enorm_sq_euclideanSpace]
  rw [lintegral_finsetSum' _ fun i _ => ((hXi i).aemeasurable.eNorm).pow_const 2]
  exact Finset.sum_congr rfl fun i _ => lintegral_enorm_sq_eq_eLpNorm_sq_vec (hXi i)

/-- **The Lévy–Itô limit**: the small jumps `∫_{[0, t] × {|x| < 1}} x d(N - λ)` are the `L²`
limit, as `ε ↓ 0`, of the pathwise compensated sums
`∫_{[0, t] × {ε < |x| < 1}} x dN - t ∫_{ε < |x| < 1} x dν`. -/
theorem IsPoissonRandomMeasure.tendsto_eLpNorm_levyAnnulusJumps_sub [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) (t : ℝ≥0) :
    Tendsto (fun ε => eLpNorm (levyAnnulusJumps N ν ε t - levySmallJumps P N ν t) 2 P)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun ε hε => ?_
  obtain ⟨hε1, hε2⟩ := tendsto_nhdsWithin_iff.1 hε
  obtain ⟨k, hk⟩ := eventually_atTop.1 hε2
  rw [← tendsto_add_atTop_iff_nat k]
  have hpos : ∀ n, 0 < ε (n + k) := fun n => hk _ (Nat.le_add_left k n)
  have hlim : Tendsto (fun n => ε (n + k)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat k).2 hε1
  have hm : ∀ n, AEStronglyMeasurable (levyAnnulusJumps N ν (ε (n + k)) t -
      levySmallJumps P N ν t) P := fun n =>
    ((stronglyMeasurable_levyAnnulusJumps h.measurable _ t).sub
      (stronglyMeasurable_levySmallJumps P t)).aestronglyMeasurable
  have hsum : Tendsto (fun n => ∑ i, eLpNorm (fun ω => levyAnnulusJumps N ν (ε (n + k)) t ω i -
      levySmallJumps P N ν t ω i) 2 P ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      ((ENNReal.continuous_pow 2).tendsto 0).comp
        (IsPoissonRandomMeasure.tendsto_eLpNorm_levyAnnulusJumps_apply h hν t i hpos hlim)
  have e : ∀ n, eLpNorm (levyAnnulusJumps N ν (ε (n + k)) t - levySmallJumps P N ν t) 2 P =
      (∑ i, eLpNorm (fun ω => levyAnnulusJumps N ν (ε (n + k)) t ω i -
        levySmallJumps P N ν t ω i) 2 P ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ := fun n => by
    rw [← ENNReal.pow_rpow_inv_natCast two_ne_zero (eLpNorm _ 2 P),
      eLpNorm_sq_euclideanSpace (hm n)]
    rfl
  simp only [Function.comp_def, e]
  have := (ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0 |>.comp hsum
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-- **The second moment of the small jumps**: `E |∫_{[0, t] × {|x| < 1}} x d(N - λ)|² =
t ∫_{|x| < 1} |x|² ν(dx)` (Itô's isometry, coordinate by coordinate). -/
theorem IsPoissonRandomMeasure.lintegral_enorm_sq_levySmallJumps [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) (t : ℝ≥0) :
    ∫⁻ ω, ‖levySmallJumps P N ν t ω‖ₑ ^ 2 ∂P = t * ∫⁻ x in {x | ‖x‖ < 1}, ‖x‖ₑ ^ 2 ∂ν := by
  have := h.isProbabilityMeasure
  have h1 := IsPoissonRandomMeasure.hasRandomMeasureIntensity h
  have hξ := IsPoissonRandomMeasure.isAdaptedRandomMeasure h
    (IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h)
  have hs := IsPoissonRandomMeasure.ae_isTimeSimple h
  have hi : ∀ i, ∫⁻ ω, ‖levySmallJumps P N ν t ω i‖ₑ ^ 2 ∂P =
      t * ∫⁻ x in {x | ‖x‖ < 1}, ‖x i‖ₑ ^ 2 ∂ν := fun i => by
    simp only [levySmallJumps, PiLp.toLp_apply]
    rw [lintegral_eNorm_sq_eq_eLpNorm_sq (Lp.aestronglyMeasurable _), compensatedL2Process,
      h1.eLpNorm_compensatedL2Integral hξ hs (by
        rw [indicator_le_levySmallJumpIntegrand]
        exact measurable_predictable_timeMark _ (((measurable_euclideanSpace_apply i).comp
          measurable_snd).indicator (measurableSet_Iic.prod measurableSet_norm_lt_one)))
        (memLp_levySmallJumpIntegrand hν t i),
      ← lintegral_eNorm_sq_eq_eLpNorm_sq (measurable_levySmallJumpIntegrand_cut t i
        ).aestronglyMeasurable, lintegral_enorm_sq_levySmallJumpIntegrand, measure_univ,
      one_mul]
  simp_rw [enorm_sq_euclideanSpace]
  rw [lintegral_finsetSum' (f := fun i ω => ‖levySmallJumps P N ν t ω i‖ₑ ^ 2) _
    fun i _ => ((measurable_euclideanSpace_apply i).comp
      (stronglyMeasurable_levySmallJumps (N := N) P t).measurable).eNorm.pow_const 2
      |>.aemeasurable]
  simp_rw [hi]
  rw [← Finset.mul_sum, lintegral_finsetSum' (f := fun i (x : EuclideanSpace ℝ ι) => ‖x i‖ₑ ^ 2)
    _ fun i _ => ((measurable_euclideanSpace_apply i).eNorm.pow_const 2).aemeasurable]

/-- **The small jumps are a square-integrable martingale** (coordinate by coordinate), in every
filtration `𝓖` to which `N` is adapted and in which it has the intensity `1` (for instance its
natural filtration, or `𝓕^B_∞ ∨ 𝓕^N_t` for `B` independent of `N`): the adapted version
`t ↦ E[Xᵢ^small(t) | 𝓖_t]` is a martingale and equals `Xᵢ^small(t)` almost surely. -/
theorem IsPoissonRandomMeasure.martingale_levySmallJumps [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν)
    {𝓖 : Filtration ℝ≥0 mΩ} (h𝓖 : HasRandomMeasureIntensity P 𝓖 N ν 1)
    (hadapt : ∀ t, Measurable[𝓖 t] fun ω => (N ω).restrict (Iic t ×ˢ univ)) (i : ι) :
    Martingale (fun t => P[fun ω => levySmallJumps P N ν t ω i | 𝓖 t]) 𝓖 P ∧
      ∀ t, P[fun ω => levySmallJumps P N ν t ω i | 𝓖 t] =ᵐ[P]
        fun ω => levySmallJumps P N ν t ω i := by
  have := h.isProbabilityMeasure
  simp only [levySmallJumps, PiLp.toLp_apply]
  exact h𝓖.martingale_compensatedL2Process (IsPoissonRandomMeasure.isAdaptedRandomMeasure h hadapt)
    (IsPoissonRandomMeasure.ae_isTimeSimple h) (measurable_predictable_levySmallJumpIntegrand 𝓖 i)
    fun t => memLp_levySmallJumpIntegrand hν t i

end Poisson

/-! ### Independent and stationary increments -/

section Increments

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω}
  {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ ι)}

/-- The increment of a set integral over `(a, b]` is the integral against the window. -/
private theorem setIntegral_Iic_prod_sub_eq_levyWindow {a b : ℝ≥0} (hab : a ≤ b)
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S) {ω : Ω}
    (hint : IntegrableOn Prod.snd (Iic b ×ˢ S) (N ω)) :
    ∫ p in Iic b ×ˢ S, p.2 ∂N ω - ∫ p in Iic a ×ˢ S, p.2 ∂N ω =
      ∫ x in S, x ∂levyWindow N a b ω := by
  have hU : Iic b ×ˢ S = Iic a ×ˢ S ∪ Ioc a b ×ˢ S := by
    rw [← union_prod, Iic_union_Ioc_eq_Iic hab]
  have hD : Disjoint (Iic a ×ˢ S) (Ioc a b ×ˢ S) := (Iic_disjoint_Ioc le_rfl).set_prod_left _ _
  rw [hU] at hint ⊢
  rw [setIntegral_union hD (measurableSet_Ioc.prod hS) (hint.mono_set subset_union_left)
    (hint.mono_set subset_union_right), add_sub_cancel_left, levyWindow,
    setIntegral_map (f := fun x : EuclideanSpace ℝ ι => x) hS
      measurable_id.aestronglyMeasurable measurable_snd.aemeasurable,
    Measure.restrict_restrict (measurable_snd hS)]
  congr 2
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
  exact and_comm

/-- **The increments are functions of the windows**: almost surely, the increment over `(a, b]`
of the large jumps plus the compensated jumps of size in `(ε, 1)` is the jump functional of the
window, `levyWindowJumps ν ε (b - a) (levyWindow N a b)`. -/
theorem IsPoissonRandomMeasure.levyAnnulusIncrement_ae_eq [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) {a b : ℝ≥0}
    (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    (fun ω => (levyLargeJumps N b ω + levyAnnulusJumps N ν ε b ω) -
      (levyLargeJumps N a ω + levyAnnulusJumps N ν ε a ω)) =ᵐ[P]
      fun ω => levyWindowJumps ν ε (b - a) (levyWindow N a b ω) := by
  have hLm := measurableSet_Iic (a := b).prod (measurableSet_one_le_norm (ι := ι))
  have hAm := measurableSet_Iic (a := b).prod (measurableSet_levyAnnulus (ι := ι) ε)
  have hL : (nnvolume.prod ν) (Iic b ×ˢ {x | 1 ≤ ‖x‖}) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hν.measure_le_norm_lt_top one_pos)
  have hA : (nnvolume.prod ν) (Iic b ×ˢ levyAnnulus ε) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_levyAnnulus_lt_top hν hε)
  filter_upwards [h.ae_lt_top hLm hL, h.ae_lt_top hAm hA, h.ae_isIntegerValued] with ω h1 h2 h3
  have hi : ∀ {S : Set (ℝ≥0 × EuclideanSpace ℝ ι)}, N ω S < ∞ → IntegrableOn Prod.snd S (N ω) :=
    fun {S} hS => by
      have : IsFiniteMeasure ((N ω).restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
      exact integrable_of_isIntegerValued h3.restrict measurable_snd.stronglyMeasurable
  simp only [levyLargeJumps, levyAnnulusJumps, levyWindowJumps]
  rw [← setIntegral_Iic_prod_sub_eq_levyWindow hab measurableSet_one_le_norm (hi h1),
    ← setIntegral_Iic_prod_sub_eq_levyWindow hab (measurableSet_levyAnnulus ε) (hi h2),
    NNReal.coe_sub hab, sub_smul]
  abel

/-- **The jump process starts at `0`** almost surely. -/
theorem IsPoissonRandomMeasure.levyJumpProcess_zero_ae_eq [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) :
    levyJumpProcess P N ν 0 =ᵐ[P] 0 := by
  have h0 : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0 :=
    h.ae_eq_zero (by rw [Measure.prod_prod, measure_singleton, zero_mul])
  have hsm := (stronglyMeasurable_levySmallJumps (N := N) (ν := ν) P 0).measurable
  have hs : (fun ω => ‖levySmallJumps P N ν 0 ω‖ₑ ^ 2) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff' (hsm.eNorm.pow_const 2).aemeasurable).1 (by
      rw [IsPoissonRandomMeasure.lintegral_enorm_sq_levySmallJumps h hν 0]
      simp)
  filter_upwards [h0, hs] with ω hω hsω
  have hL : levyLargeJumps N 0 ω = 0 := by
    refine setIntegral_measure_zero _ (measure_mono_null (prod_mono (fun x hx => ?_)
      (subset_univ _)) hω)
    exact nonpos_iff_eq_zero.1 hx
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at hsω
  simp [levyJumpProcess, hL, hsω]

/-- The jump process is strongly measurable at every time. -/
theorem stronglyMeasurable_levyJumpProcess (hN : Measurable N) (P : Measure Ω) [SigmaFinite ν]
    (t : ℝ≥0) : StronglyMeasurable (levyJumpProcess P N ν t) :=
  (stronglyMeasurable_levyLargeJumps hN t).add (stronglyMeasurable_levySmallJumps P t)

/-- **The increments are limits in probability of functions of the windows**: with
`εₙ = 1/(n + 1)`, `levyWindowJumps ν εₙ (b - a) (levyWindow N a b) → X_b - X_a` in probability. -/
theorem IsPoissonRandomMeasure.tendstoInMeasure_levyWindowJumps [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) {a b : ℝ≥0}
    (hab : a ≤ b) :
    TendstoInMeasure P (fun n : ℕ => levyWindowJumps ν (1 / ((n : ℝ) + 1)) (b - a) ∘
      levyWindow N a b) atTop
      (fun ω => levyJumpProcess P N ν b ω - levyJumpProcess P N ν a ω) := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hε : Tendsto ε (atTop : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hε0⟩
  have hL2 : ∀ t, Tendsto (fun n => eLpNorm (levyAnnulusJumps N ν (ε n) t -
      levySmallJumps P N ν t) 2 P) atTop (𝓝 0) := fun t =>
    (IsPoissonRandomMeasure.tendsto_eLpNorm_levyAnnulusJumps_sub h hν t).comp hε
  set F : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω =>
    (levyLargeJumps N b ω + levyAnnulusJumps N ν (ε n) b ω) -
      (levyLargeJumps N a ω + levyAnnulusJumps N ν (ε n) a ω)
  have hF : TendstoInMeasure P F atTop
      (fun ω => levyJumpProcess P N ν b ω - levyJumpProcess P N ν a ω) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
    have e : ∀ n, F n - (fun ω => levyJumpProcess P N ν b ω - levyJumpProcess P N ν a ω) =
        (levyAnnulusJumps N ν (ε n) b - levySmallJumps P N ν b) -
          (levyAnnulusJumps N ν (ε n) a - levySmallJumps P N ν a) := fun n => by
      funext ω
      simp only [F, Pi.sub_apply, levyJumpProcess]
      abel
    simp_rw [e]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hL2 b).add (hL2 a)) (fun n => zero_le) fun n => eLpNorm_sub_le one_le_two
  exact hF.congr' (Eventually.of_forall fun n =>
    IsPoissonRandomMeasure.levyAnnulusIncrement_ae_eq h hν hab (hε0 n)) EventuallyEq.rfl

omit [Fintype ι] in
/-- **The window of `(a, b]` is a Poisson random measure on `ℝᵈ` of intensity `(b - a) ν`.** -/
theorem IsPoissonRandomMeasure.isPoissonRandomMeasure_levyWindow [SFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (a b : ℝ≥0) :
    IsPoissonRandomMeasure P (levyWindow N a b) (((b - a : ℝ≥0) : ℝ≥0∞) • ν) := by
  have := (h.restrict (measurableSet_Ioc (a := a) (b := b).prod MeasurableSet.univ)).map
    measurable_snd
  rwa [← Measure.prod_restrict, Measure.restrict_univ, Measure.map_snd_prod,
    Measure.restrict_apply_univ, nnvolume_Ioc] at this

/-- **Independent increments**: the jump part `X` of the Lévy–Itô decomposition has independent
increments (Mathlib's `HasIndepIncrements`). Each increment is almost surely a measurable
function of the window `N|_{(tᵢ, tᵢ₊₁] × ℝᵈ}`, and these restrictions are independent
(Tau Ceti's `IsPoissonRandomMeasure.iIndepFun_restrict`). -/
theorem IsPoissonRandomMeasure.hasIndepIncrements_levyJumpProcess [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) :
    HasIndepIncrements (levyJumpProcess P N ν) P := by
  have := h.isProbabilityMeasure
  intro n t ht
  have hmono : ∀ j : Fin n, t j.castSucc ≤ t j.succ := fun j => ht (Fin.castSucc_le_succ j)
  have hL : ∀ j : Fin n, ∃ L : Measure (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι,
      StronglyMeasurable L ∧ (fun ω => levyJumpProcess P N ν (t j.succ) ω -
        levyJumpProcess P N ν (t j.castSucc) ω) =ᵐ[P]
        L ∘ levyWindow N (t j.castSucc) (t j.succ) := fun j => by
    have hc := IsPoissonRandomMeasure.tendstoInMeasure_levyWindowJumps h hν (hmono j)
    obtain ⟨L, hLm, _, hL2⟩ := exists_stronglyMeasurable_ae_eq_comp
      (measurable_levyWindow h.measurable _ _) (measurable_levyWindow h.measurable _ _) rfl
      (fun n => stronglyMeasurable_levyWindowJumps _ _) hc hc
    exact ⟨L, hLm, hL2⟩
  choose L hLm hLae using hL
  have hd : Pairwise (Function.onFun Disjoint fun j : Fin n =>
      Ioc (t j.castSucc) (t j.succ) ×ˢ (univ : Set (EuclideanSpace ℝ ι))) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact (Ioc_disjoint_Ioc_of_le (ht (Fin.succ_le_castSucc_iff.2 hlt))).set_prod_left _ _
    · exact (Ioc_disjoint_Ioc_of_le (ht (Fin.succ_le_castSucc_iff.2 hlt))).symm.set_prod_left _ _
  have hind : iIndepFun (fun j : Fin n => levyWindow N (t j.castSucc) (t j.succ)) P :=
    (h.iIndepFun_restrict (fun j => measurableSet_Ioc.prod MeasurableSet.univ) hd).comp
      (fun _ μ => μ.map Prod.snd) fun _ => Measure.measurable_map _ measurable_snd
  exact (hind.comp L fun j => (hLm j).measurable).congr fun j => (hLae j).symm

/-- **Independence of the past**: in every filtration `𝓖` to which `N` is adapted and in which it
has the intensity `1` (its natural filtration, or `𝓕^B_∞ ∨ 𝓕^N_t` for `B` independent of `N`), the
increment `X_b - X_a` is independent of `𝓖_a`. The increment is a function of the window of
`(a, b]`, hence of `N|_{(a, ∞) × ℝᵈ}`, which is independent of `𝓖_a` by Watanabe's
characterisation (`HasRandomMeasureIntensity.indep_restrict_Ioi`). -/
theorem IsPoissonRandomMeasure.indep_levyJumpProcess_sub [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν)
    {𝓖 : Filtration ℝ≥0 mΩ} (h𝓖 : HasRandomMeasureIntensity P 𝓖 N ν 1) {a b : ℝ≥0}
    (hab : a ≤ b) :
    Indep (𝓖 a) (MeasurableSpace.comap
      (fun ω => levyJumpProcess P N ν b ω - levyJumpProcess P N ν a ω) inferInstance) P := by
  have := h.isProbabilityMeasure
  have hind := h𝓖.indep_restrict_Ioi h.measurable h.ae_isIntegerValued
    (IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one h) a
  have hc := IsPoissonRandomMeasure.tendstoInMeasure_levyWindowJumps h hν hab
  obtain ⟨L, hLm, _, hL⟩ := exists_stronglyMeasurable_ae_eq_comp
    (measurable_levyWindow h.measurable a b) (measurable_levyWindow h.measurable a b) rfl
    (fun n => stronglyMeasurable_levyWindowJumps _ _) hc hc
  set R : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι) := fun ω => (N ω).restrict (Ioi a ×ˢ univ)
  set w : Measure (ℝ≥0 × EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι) :=
    fun μ => (μ.restrict (Ioc a b ×ˢ univ)).map Prod.snd
  have hw : Measurable w := (Measure.measurable_map _ measurable_snd).comp
    (Measure.measurable_restrict (measurableSet_Ioc.prod MeasurableSet.univ))
  have hwin : levyWindow N a b = w ∘ R := by
    funext ω
    simp only [levyWindow, Function.comp_apply, w, R]
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
      inter_eq_left.2 (prod_mono Ioc_subset_Ioi_self subset_rfl)]
  have hle : MeasurableSpace.comap (L ∘ levyWindow N a b) inferInstance ≤
      MeasurableSpace.comap R inferInstance := by
    rw [hwin, ← Function.comp_assoc, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hLm.measurable.comp hw).comap_le
  rw [Indep_iff] at hind ⊢
  rintro t₁ _ ht₁ ⟨B, hB, rfl⟩
  have hset : ((fun ω => levyJumpProcess P N ν b ω - levyJumpProcess P N ν a ω) ⁻¹' B : Set Ω)
      =ᵐ[P] ((L ∘ levyWindow N a b) ⁻¹' B : Set Ω) :=
    hL.mono fun ω hω => by simp only [mem_preimage, hω]
  have hset' : (t₁ ∩ (fun ω => levyJumpProcess P N ν b ω - levyJumpProcess P N ν a ω) ⁻¹' B :
      Set Ω) =ᵐ[P] (t₁ ∩ (L ∘ levyWindow N a b) ⁻¹' B : Set Ω) :=
    hset.mono fun ω hω => Iff.rfl.and hω
  rw [measure_congr hset', measure_congr hset]
  exact hind _ _ ht₁ (hle _ ⟨B, hB, rfl⟩)

/-- **Stationary increments**: `X_b - X_a` has the law of `X_{b - a}`. The windows of `(a, b]`
and `(0, b - a]` are Poisson random measures of the same intensity `(b - a) ν`, and both
increments are the same measurable function of them. -/
theorem IsPoissonRandomMeasure.identDistrib_levyJumpProcess_sub [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : IsLevyMeasure ν) {a b : ℝ≥0}
    (hab : a ≤ b) :
    IdentDistrib (fun ω => levyJumpProcess P N ν b ω - levyJumpProcess P N ν a ω)
      (levyJumpProcess P N ν (b - a)) P P := by
  have := h.isProbabilityMeasure
  have hρ := measurable_levyWindow h.measurable a b
  have hρ₀ := measurable_levyWindow h.measurable 0 (b - a)
  have hlaw : P.map (levyWindow N a b) = P.map (levyWindow N 0 (b - a)) := by
    have h1 := IsPoissonRandomMeasure.isPoissonRandomMeasure_levyWindow h a b
    have h2 := IsPoissonRandomMeasure.isPoissonRandomMeasure_levyWindow h 0 (b - a)
    rw [tsub_zero] at h2
    exact (h1.identDistrib h2).map_eq
  have hc₀ := IsPoissonRandomMeasure.tendstoInMeasure_levyWindowJumps h hν (zero_le : 0 ≤ b - a)
  rw [tsub_zero] at hc₀
  have hc := IsPoissonRandomMeasure.tendstoInMeasure_levyWindowJumps h hν hab
  obtain ⟨L, hLm, hL0, hL1⟩ := exists_stronglyMeasurable_ae_eq_comp hρ₀ hρ hlaw
    (fun n => stronglyMeasurable_levyWindowJumps _ _) hc₀ hc
  have hX0 := IsPoissonRandomMeasure.levyJumpProcess_zero_ae_eq h hν
  have hXm : ∀ t, StronglyMeasurable (levyJumpProcess P N ν t) := fun t =>
    stronglyMeasurable_levyJumpProcess h.measurable P t
  have hid : IdentDistrib (L ∘ levyWindow N a b) (L ∘ levyWindow N 0 (b - a)) P P :=
    ⟨(hLm.measurable.comp hρ).aemeasurable, (hLm.measurable.comp hρ₀).aemeasurable, by
      rw [← Measure.map_map hLm.measurable hρ, ← Measure.map_map hLm.measurable hρ₀, hlaw]⟩
  have h0 : L ∘ levyWindow N 0 (b - a) =ᵐ[P] levyJumpProcess P N ν (b - a) := by
    filter_upwards [hL0, hX0] with ω h1 h2
    rw [← h1, h2, Pi.zero_apply, sub_zero]
  exact ((IdentDistrib.of_ae_eq ((hXm b).sub (hXm a)).measurable.aemeasurable hL1).trans
    hid).trans (IdentDistrib.of_ae_eq (hLm.measurable.comp hρ₀).aemeasurable h0)

end Increments

end ProbabilityTheory.MarkedPointProcess
