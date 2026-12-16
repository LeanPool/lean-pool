/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionL2
public import LeanPool.StochasticAnalysisToolkit.LocalDensityMartingale
public import LeanPool.StochasticAnalysisToolkit.PoissonChangeOfIntensity
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Kakutani's dichotomy for infinite products

Let `μ_i`, `ν_i` (`i ∈ ℕ`) be probability measures on measurable spaces `X_i`, with `ν_i ≪ μ_i`,
and let `H_i = H(μ_i, ν_i) = ∫ √(dν_i/dμ_i) dμ_i` be their Hellinger affinity (Tau Ceti's
`TauCeti.hellingerAffinity`). Kakutani's theorem says that the product measures
`P = ⊗ μ_i` and `Q = ⊗ ν_i` (`Measure.infinitePi`) satisfy `Q ≪ P` iff `∏ H_i > 0`, and are
mutually singular otherwise. When moreover `μ_i ≪ ν_i`, this is the dichotomy: `P` and `Q` are
either equivalent or mutually singular.

## Main results

* `infinitePi_absolutelyContinuous_of_hellinger`: if the partial products `∏_{i<n} H_i` stay
  above some `c > 0`, then `Q ≪ P`.
* `infinitePi_mutuallySingular_of_hellinger`: if they tend to `0`, then `P ⟂ Q`.
* `infinitePi_absolutelyContinuous_iff`, `infinitePi_mutuallySingular_iff`,
  `infinitePi_equivalent_iff`, `infinitePi_equivalent_or_mutuallySingular`: the same with the
  infimum `⨅ n, ∏_{i<n} H_i`, and Kakutani's dichotomy.
* `infinitePi_absolutelyContinuous_iff_summable`, `infinitePi_mutuallySingular_iff_not_summable`,
  `infinitePi_equivalent_iff_summable`: the series form, `Q ≪ P` iff `∑ (1 - H_i) < ∞`.
* `kakutani_rnDeriv`: the series form with `H_i` written as `∫ √(dν_i/dμ_i) dμ_i`, a statement
  in Mathlib's terms.
* `hellingerAffinity_pi`: the affinity is multiplicative on finite products;
  `hellingerAffinity_poissonMeasure`: `H(Po(a), Po(b)) = exp (-(√a - √b)² / 2)`.
* `infinitePi_poissonMeasure_absolutelyContinuous_iff`,
  `infinitePi_poissonMeasure_mutuallySingular_iff`: for `m_i ≠ 0`, `⊗ Po(r_i) ≪ ⊗ Po(m_i)` iff
  `∑ (√m_i - √r_i)² < ∞`, and the two laws are mutually singular otherwise.
* `hellingerIncrement`, `hellingerProcess`: the discrete-time Hellinger process of a density
  process, `h_∞ = ∑_k (1 - E_P[√(Z_{k+1}/Z_k) | ℱ_k])` (Jacod). For products it is deterministic
  under `Q` (`hellingerIncrement_kakutaniDensity`, `ae_hellingerProcess_kakutaniDensity`), and
  `infinitePi_hellingerProcess_criterion` is the product case of Kabanov, Liptser and
  Shiryaev's Theorem 1: `Q ≪ P` iff `Q {h_∞ = ∞} = 0`, and `P ⟂ Q` iff `Q {h_∞ = ∞} = 1`.

General tools: `integral_prod_infinitePi` (the integral of a product of functions of distinct
coordinates), `pi_eq_withDensity_prod_rnDeriv` (density of a finite product), and
`unifIntegrable_of_eLpNorm_sub_le` (an `L¹` Cauchy condition gives uniform integrability).

## Proof

The density of `Q` with respect to `P` on the σ-algebra of the first `n + 1` coordinates is
`M_n(x) = ∏_{i ≤ n} dν_i/dμ_i (x_i)` (`infinitePi_eq_lintegral_kakutaniDensity`). By
independence, `E_P[√M_m √M_n] = ∏_{m < i ≤ n} H_i` for `m ≤ n`, so
`E_P (√M_n - √M_m)² = 2 - 2 ∏_{m < i ≤ n} H_i`, and the elementary inequality
`|a² - b²| ≤ (a - b)²/(2ε) + ε(a² + b²)` gives `E_P|M_n - M_m| ≤ (1 - ∏_{m < i ≤ n} H_i)/ε + 2ε`
(`integral_abs_kakutaniDensity_sub_le`). If `∏ H_i > 0`, the right side is small for large `m`,
so `(M_n)` is Cauchy in `L¹`, hence uniformly integrable, and `Q ≪ P` by the martingale criterion
`ProbabilityTheory.absolutelyContinuous_of_uniformIntegrable`. If `∏ H_i → 0`,
choose `n_k` with `∏_{i ≤ n_k} H_i ≤ 2^{-k}`; Markov's inequality for `√M_{n_k}` gives
`P(M_{n_k} ≥ 1) ≤ 2^{-k}` and `Q(M_{n_k} < 1) ≤ E_P √M_{n_k} ≤ 2^{-k}`, and the Borel–Cantelli
lemma makes `limsup_k {M_{n_k} ≥ 1}` a `P`-null set of full `Q`-measure. This avoids Doob's
maximal inequality, used in the textbook proof of uniform integrability.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224,
  doi:10.2307/1969123.
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer, 1979, doi:10.1007/BFb0064907 (Hellinger processes).
* Yu. M. Kabanov, R. Sh. Liptser and A. N. Shiryaev, *On the question of absolute continuity and
  singularity of probability measures*, Math. USSR-Sb. 33 (1977), 203–221,
  doi:10.1070/SM1977v033n02ABEH002421, Theorem 1 (predictable criterion).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory.Kakutani

variable {X : ℕ → Type*} {mX : ∀ i, MeasurableSpace (X i)}

section Product

variable {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem integral_prod_infinitePi (s : Finset ℕ) {g : ∀ i, X i → ℝ}
    (hg : ∀ i, Measurable (g i)) :
    ∫ x, ∏ i ∈ s, g i (x i) ∂Measure.infinitePi μ = ∏ i ∈ s, ∫ y, g i y ∂μ i := by
  have h := integral_restrict_infinitePi (μ := μ) (s := s)
    (f := fun y : (Π i : s, X i) ↦ ∏ i : s, g i (y i))
    (show Measurable fun y : (Π i : s, X i) ↦ ∏ i : s, g i (y i) from
      Finset.measurable_prod _ fun i _ ↦ (hg i).comp (measurable_pi_apply i)).aestronglyMeasurable
  rw [integral_fintype_prod_eq_prod] at h
  rw [← Finset.prod_coe_sort s, ← h]
  exact integral_congr_ae (.of_forall fun x ↦ (Finset.prod_coe_sort s fun i ↦ g i (x i)).symm)

theorem integrable_prod_infinitePi (s : Finset ℕ) {g : ∀ i, X i → ℝ}
    (hi : ∀ i, Integrable (g i) (μ i)) :
    Integrable (fun x ↦ ∏ i ∈ s, g i (x i)) (Measure.infinitePi μ) := by
  have h : Integrable (fun y : (Π i : s, X i) ↦ ∏ i : s, g i (y i))
      ((Measure.infinitePi μ).map s.restrict) := by
    rw [Measure.infinitePi_map_restrict]
    exact Integrable.fintype_prod_dep fun i ↦ hi i
  refine (h.comp_measurable (measurable_restrict _)).congr (.of_forall fun x ↦ ?_)
  exact Finset.prod_coe_sort s fun i ↦ g i (x i)

end Product

/-- On a finite product, `⊗ ν_i` has density `∏_i dν_i/dμ_i (y_i)` with respect to `⊗ μ_i`. -/
theorem pi_eq_withDensity_prod_rnDeriv {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {μ ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (hac : ∀ i, ν i ≪ μ i) :
    Measure.pi ν = (Measure.pi μ).withDensity
      (fun y ↦ ENNReal.ofReal (∏ i, ((ν i).rnDeriv (μ i) (y i)).toReal)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hpt : (Set.univ.pi s).indicator
      (fun y ↦ ENNReal.ofReal (∏ i, ((ν i).rnDeriv (μ i) (y i)).toReal)) =
      fun y ↦ ENNReal.ofReal
        (∏ i, (s i).indicator (fun x ↦ ((ν i).rnDeriv (μ i) x).toReal) (y i)) := by
    ext y
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hy i (Set.mem_univ i))
        (fun x ↦ ((ν i).rnDeriv (μ i) x).toReal)).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : Integrable (fun y ↦ ∏ i, (s i).indicator
      (fun x ↦ ((ν i).rnDeriv (μ i) x).toReal) (y i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep fun i ↦ Measure.integrable_toReal_rnDeriv.indicator (hs i)
  rw [withDensity_apply _ hmeas, ← lintegral_indicator hmeas, hpt,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun y ↦ Finset.prod_nonneg fun i _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ ENNReal.toReal_nonneg) _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      fun i _ ↦ integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hs i), Measure.setIntegral_toReal_rnDeriv (hac i),
    ofReal_measureReal]

variable {μ ν : ∀ i, Measure (X i)}

/-- The density martingale of Kakutani's theorem, `M_n(x) = ∏_{i ≤ n} dν_i/dμ_i (x_i)`. -/
noncomputable def kakutaniDensity (μ ν : ∀ i, Measure (X i)) (n : ℕ) (x : Π i, X i) : ℝ :=
  ∏ i ∈ Iic n, ((ν i).rnDeriv (μ i) (x i)).toReal

lemma kakutaniDensity_nonneg (n : ℕ) (x : Π i, X i) : 0 ≤ kakutaniDensity μ ν n x :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

lemma stronglyMeasurable_kakutaniDensity (n : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := X) n] (kakutaniDensity μ ν n) := by
  have h : kakutaniDensity μ ν n =
      (fun y : (Π i : Iic n, X i) ↦ ∏ i : Iic n, ((ν i).rnDeriv (μ i) (y i)).toReal) ∘
        Preorder.frestrictLe n := by
    ext x
    exact (prod_coe_sort (Iic n) fun i ↦ ((ν i).rnDeriv (μ i) (x i)).toReal).symm
  rw [h, Filtration.piLE_eq_comap_frestrictLe]
  refine (Measurable.stronglyMeasurable ?_)
  exact (Finset.measurable_prod _ fun i _ ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp
    (measurable_pi_apply i)).comp (comap_measurable _)

variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

/-- **Local densities.** On the σ-algebra of the first `n + 1` coordinates,
`⊗ ν_i = M_n · ⊗ μ_i`. -/
theorem infinitePi_eq_lintegral_kakutaniDensity (hac : ∀ i, ν i ≪ μ i) (n : ℕ)
    (s : Set (Π i, X i)) (hs : MeasurableSet[Filtration.piLE (X := X) n] s) :
    Measure.infinitePi ν s =
      ∫⁻ x in s, ENNReal.ofReal (kakutaniDensity μ ν n x) ∂Measure.infinitePi μ := by
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨B, hB, rfl⟩ := hs
  set D : (Π i : Iic n, X i) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (∏ i : Iic n, ((ν i).rnDeriv (μ i) (y i)).toReal)
  have hD (x : Π i, X i) :
      ENNReal.ofReal (kakutaniDensity μ ν n x) = D (Preorder.frestrictLe n x) := by
    simp only [D, kakutaniDensity]
    congr 1
    exact (prod_coe_sort (Iic n) fun i ↦ ((ν i).rnDeriv (μ i) (x i)).toReal).symm
  have hDm : Measurable D := (Finset.measurable_prod _ fun i _ ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp (measurable_pi_apply i)).ennreal_ofReal
  have hmeas : Measurable (Preorder.frestrictLe (π := X) n) := Preorder.measurable_frestrictLe n
  rw [← Measure.map_apply hmeas hB, Preorder.frestrictLe, Measure.infinitePi_map_restrict,
    pi_eq_withDensity_prod_rnDeriv (ι := Iic n) (μ := fun i ↦ μ i) (ν := fun i ↦ ν i)
      (fun i ↦ hac i), withDensity_apply _ hB,
    ← lintegral_indicator hB,
    ← lintegral_restrict_infinitePi (μ := μ) (s := Iic n) (f := B.indicator D)
      (hDm.indicator hB), ← lintegral_indicator ((measurable_restrict (Iic n)) hB)]
  congr 1
  ext x
  simp only [Set.indicator, Set.mem_preimage, hD]
  rfl

/-! ### The Hellinger affinity and the square root of the density -/

section Hellinger

variable {Y : Type*} [MeasurableSpace Y]

/-- If `Q ≪ P`, the Hellinger affinity is `∫ √(dQ/dP) dP`. -/
theorem hellingerAffinity_eq_integral_sqrt_rnDeriv {P Q : Measure Y} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hac : Q ≪ P) :
    TauCeti.hellingerAffinity P Q = ∫ x, √((Q.rnDeriv P x).toReal) ∂P := by
  rw [TauCeti.hellingerAffinity_eq_integral .rfl hac]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_self P] with x hx
  simp [hx]

lemma integrable_sqrt_toReal_rnDeriv {P Q : Measure Y} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : Integrable (fun x ↦ √((Q.rnDeriv P x).toReal)) P := by
  refine ((integrable_const (1 : ℝ)).add
    (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := P))).mono'
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  have h0 : 0 ≤ (Q.rnDeriv P x).toReal := ENNReal.toReal_nonneg
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (Q.rnDeriv P x).toReal]

/-- The Hellinger affinity is multiplicative on finite products. -/
theorem hellingerAffinity_pi {ι : Type*} [Fintype ι] {Z : ι → Type*}
    [∀ i, MeasurableSpace (Z i)] {P Q : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (hac : ∀ i, Q i ≪ P i) :
    TauCeti.hellingerAffinity (Measure.pi P) (Measure.pi Q) =
      ∏ i, TauCeti.hellingerAffinity (P i) (Q i) := by
  have hm : Measurable fun y : (Π i, Z i) ↦
      ENNReal.ofReal (∏ i, ((Q i).rnDeriv (P i) (y i)).toReal) :=
    (Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp (measurable_pi_apply i)).ennreal_ofReal
  have hpi : Measure.pi Q ≪ Measure.pi P := by
    rw [pi_eq_withDensity_prod_rnDeriv hac]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (Measure.pi Q).rnDeriv (Measure.pi P) =ᵐ[Measure.pi P]
      fun y ↦ ENNReal.ofReal (∏ i, ((Q i).rnDeriv (P i) (y i)).toReal) := by
    rw [pi_eq_withDensity_prod_rnDeriv hac]
    exact Measure.rnDeriv_withDensity _ hm
  rw [hellingerAffinity_eq_integral_sqrt_rnDeriv hpi]
  calc ∫ y, √((Measure.pi Q).rnDeriv (Measure.pi P) y).toReal ∂Measure.pi P
      = ∫ y, ∏ i, √((Q i).rnDeriv (P i) (y i)).toReal ∂Measure.pi P := by
        refine integral_congr_ae (hrn.mono fun y hy ↦ ?_)
        dsimp only
        rw [hy, ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
          Real.sqrt_prod _ fun _ _ ↦ ENNReal.toReal_nonneg]
    _ = ∏ i, TauCeti.hellingerAffinity (P i) (Q i) := by
        rw [integral_fintype_prod_eq_prod (fun i x ↦ √((Q i).rnDeriv (P i) x).toReal)]
        exact Finset.prod_congr rfl fun i _ ↦
          (hellingerAffinity_eq_integral_sqrt_rnDeriv (hac i)).symm

/-- **The Hellinger affinity of two Poisson laws**:
`H(Po(a), Po(b)) = ∑_k √(Po(a){k} Po(b){k}) = exp (-(√a - √b)² / 2)`. -/
theorem hellingerAffinity_poissonMeasure {a : ℝ≥0} (ha : a ≠ 0) (b : ℝ≥0) :
    TauCeti.hellingerAffinity (poissonMeasure a) (poissonMeasure b) =
      Real.exp (-(√(a : ℝ) - √(b : ℝ)) ^ 2 / 2) := by
  have hac : poissonMeasure b ≪ poissonMeasure a := by
    rw [poissonMeasure_eq_withDensity ha b]
    exact withDensity_absolutelyContinuous _ _
  have ha' : (0 : ℝ) < a := by positivity
  set z : ℝ := √((b : ℝ) / a)
  have hz : z = √(b : ℝ) / √(a : ℝ) := Real.sqrt_div' _ ha'.le
  have hsa : 0 < √(a : ℝ) := Real.sqrt_pos.2 ha'
  have hsq (k : ℕ) : √(poissonLR a b k) = Real.exp (((a : ℝ) - b) / 2) * z ^ k := by
    rw [poissonLR, Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half,
      show ((b : ℝ) / a) ^ k = (z ^ k) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)],
      Real.sqrt_sq (by positivity)]
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / k.factorial *
      √(poissonLR a b k)) (Real.exp (-(√(a : ℝ) - √(b : ℝ)) ^ 2 / 2)) := by
    have h := (TauCeti.Probability.hasSum_pow_poissonMeasure a z).mul_left
      (Real.exp (((a : ℝ) - b) / 2))
    convert h using 1
    · ext k
      rw [hsq]
      ring
    · rw [← Real.exp_add]
      congr 1
      have e1 : √(b : ℝ) / √(a : ℝ) * a = √(b : ℝ) * √(a : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hsa.ne', mul_assoc, Real.mul_self_sqrt ha'.le]
      have hsa2 : √(a : ℝ) ^ 2 = a := Real.sq_sqrt ha'.le
      have hsb2 : √(b : ℝ) ^ 2 = b := Real.sq_sqrt (by positivity)
      rw [hz, sub_mul, e1, one_mul]
      linear_combination (-1 / 2 : ℝ) * hsa2 + (-1 / 2 : ℝ) * hsb2
  rw [hellingerAffinity_eq_integral_sqrt_rnDeriv hac]
  have hrn := rnDeriv_poissonMeasure ha b
  rw [integral_congr_ae (g := fun k ↦ √(poissonLR a b k)) (hrn.mono fun k hk ↦ by
      dsimp only
      rw [hk, ENNReal.toReal_ofReal (poissonLR_nonneg _ _ _)]),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.sqrt_nonneg _)
      Measurable.of_discrete.aestronglyMeasurable,
    TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ Real.sqrt_nonneg _) a hsum,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- `∫ √(dPo(b)/dPo(a)) dPo(a) = exp (-(√a - √b)² / 2)`, `hellingerAffinity_poissonMeasure` in
Mathlib's terms. -/
theorem integral_sqrt_rnDeriv_poissonMeasure {a : ℝ≥0} (ha : a ≠ 0) (b : ℝ≥0) :
    ∫ k, √((poissonMeasure b).rnDeriv (poissonMeasure a) k).toReal ∂poissonMeasure a =
      Real.exp (-(√(a : ℝ) - √(b : ℝ)) ^ 2 / 2) := by
  have hac : poissonMeasure b ≪ poissonMeasure a := by
    rw [poissonMeasure_eq_withDensity ha b]
    exact withDensity_absolutelyContinuous _ _
  rw [← hellingerAffinity_eq_integral_sqrt_rnDeriv hac, hellingerAffinity_poissonMeasure ha]

end Hellinger

/-! ### The square-root martingale -/

section Estimates

variable {μ ν : ∀ i, Measure (X i)}

/-- `√M_n(x) = ∏_{i ≤ n} √(dν_i/dμ_i (x_i))`. -/
noncomputable def kakutaniSqrt (μ ν : ∀ i, Measure (X i)) (n : ℕ) (x : Π i, X i) : ℝ :=
  ∏ i ∈ Iic n, √((ν i).rnDeriv (μ i) (x i)).toReal

lemma kakutaniSqrt_nonneg (n : ℕ) (x : Π i, X i) : 0 ≤ kakutaniSqrt μ ν n x :=
  Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _

lemma kakutaniSqrt_sq (n : ℕ) (x : Π i, X i) :
    kakutaniSqrt μ ν n x ^ 2 = kakutaniDensity μ ν n x := by
  rw [kakutaniSqrt, kakutaniDensity, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg

lemma measurable_kakutaniSqrt (n : ℕ) : Measurable (kakutaniSqrt μ ν n) :=
  Finset.measurable_prod _ fun i _ ↦
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt).comp (measurable_pi_apply i)

lemma measurable_kakutaniDensity (n : ℕ) : Measurable (kakutaniDensity μ ν n) :=
  Finset.measurable_prod _ fun i _ ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp (measurable_pi_apply i)

variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

lemma integrable_kakutaniDensity (n : ℕ) :
    Integrable (kakutaniDensity μ ν n) (Measure.infinitePi μ) :=
  integrable_prod_infinitePi _ fun _ ↦ Measure.integrable_toReal_rnDeriv

lemma integrable_kakutaniSqrt (n : ℕ) :
    Integrable (kakutaniSqrt μ ν n) (Measure.infinitePi μ) :=
  integrable_prod_infinitePi _ fun _ ↦ integrable_sqrt_toReal_rnDeriv

lemma integral_kakutaniDensity (hac : ∀ i, ν i ≪ μ i) (n : ℕ) :
    ∫ x, kakutaniDensity μ ν n x ∂Measure.infinitePi μ = 1 := by
  unfold kakutaniDensity
  rw [integral_prod_infinitePi _ fun i ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Measure.integral_toReal_rnDeriv (hac i), probReal_univ]

lemma integral_kakutaniSqrt (hac : ∀ i, ν i ≪ μ i) (n : ℕ) :
    ∫ x, kakutaniSqrt μ ν n x ∂Measure.infinitePi μ =
      ∏ i ∈ Iic n, TauCeti.hellingerAffinity (μ i) (ν i) := by
  unfold kakutaniSqrt
  rw [integral_prod_infinitePi _ fun i ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt]
  exact Finset.prod_congr rfl fun i _ ↦ (hellingerAffinity_eq_integral_sqrt_rnDeriv (hac i)).symm

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
omit mX in
lemma prod_Iic_ite {M : Type*} [CommMonoid M] (g : ℕ → M) {m n : ℕ} (h : m ≤ n) :
    ∏ i ∈ Iic n, (if i ≤ m then g i else 1) = ∏ i ∈ Iic m, g i := by
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_Iic]
  omega

/-- `E[√M_m √M_n] = ∏_{m < i ≤ n} H_i` for `m ≤ n`. -/
lemma integral_kakutaniSqrt_mul (hac : ∀ i, ν i ≪ μ i) {m n : ℕ} (h : m ≤ n) :
    ∫ x, kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x ∂Measure.infinitePi μ =
      ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) := by
  set c : ∀ i, X i → ℝ := fun i ↦ if i ≤ m then fun y ↦ ((ν i).rnDeriv (μ i) y).toReal
    else fun y ↦ √((ν i).rnDeriv (μ i) y).toReal with hc
  have hpt (x : Π i, X i) :
      kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x = ∏ i ∈ Iic n, c i (x i) := by
    have : ∀ i, c i (x i) = (if i ≤ m then √((ν i).rnDeriv (μ i) (x i)).toReal else 1) *
        √((ν i).rnDeriv (μ i) (x i)).toReal := fun i ↦ by
      simp only [hc]
      split_ifs
      · rw [← sq, Real.sq_sqrt ENNReal.toReal_nonneg]
      · rw [one_mul]
    simp_rw [this, Finset.prod_mul_distrib, kakutaniSqrt,
      prod_Iic_ite (fun i ↦ √((ν i).rnDeriv (μ i) (x i)).toReal) h]
  have hcm : ∀ i, Measurable (c i) := fun i ↦ by
    simp only [hc]
    split_ifs
    · exact (Measure.measurable_rnDeriv _ _).ennreal_toReal
    · exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt
  simp_rw [hpt]
  rw [integral_prod_infinitePi _ hcm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [hc]
  split_ifs
  · rw [Measure.integral_toReal_rnDeriv (hac i), probReal_univ]
  · exact (hellingerAffinity_eq_integral_sqrt_rnDeriv (hac i)).symm

lemma integrable_kakutaniSqrt_mul {m n : ℕ} (h : m ≤ n) :
    Integrable (fun x ↦ kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x)
      (Measure.infinitePi μ) := by
  set c : ∀ i, X i → ℝ := fun i ↦ if i ≤ m then fun y ↦ ((ν i).rnDeriv (μ i) y).toReal
    else fun y ↦ √((ν i).rnDeriv (μ i) y).toReal with hc
  have hpt (x : Π i, X i) :
      kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x = ∏ i ∈ Iic n, c i (x i) := by
    have : ∀ i, c i (x i) = (if i ≤ m then √((ν i).rnDeriv (μ i) (x i)).toReal else 1) *
        √((ν i).rnDeriv (μ i) (x i)).toReal := fun i ↦ by
      simp only [hc]
      split_ifs
      · rw [← sq, Real.sq_sqrt ENNReal.toReal_nonneg]
      · rw [one_mul]
    simp_rw [this, Finset.prod_mul_distrib, kakutaniSqrt,
      prod_Iic_ite (fun i ↦ √((ν i).rnDeriv (μ i) (x i)).toReal) h]
  simp_rw [hpt]
  refine integrable_prod_infinitePi _ fun i ↦ ?_
  simp only [hc]
  split_ifs
  · exact Measure.integrable_toReal_rnDeriv
  · exact integrable_sqrt_toReal_rnDeriv

/-- The elementary inequality `|a² - b²| ≤ (a - b)² / (2ε) + ε (a² + b²)`. -/
lemma abs_sq_sub_sq_le {a b ε : ℝ} (hε : 0 < ε) :
    |a ^ 2 - b ^ 2| ≤ (a ^ 2 - 2 * (b * a) + b ^ 2) / (2 * ε) + ε * (a ^ 2 + b ^ 2) := by
  have h1 : (a ^ 2 - 2 * (b * a) + b ^ 2) / (2 * ε) + ε * (a ^ 2 + b ^ 2) - (a ^ 2 - b ^ 2) =
      (((a - b) - ε * (a + b)) ^ 2 + ε ^ 2 * (a - b) ^ 2) / (2 * ε) := by
    field_simp
    ring
  have h2 : (a ^ 2 - 2 * (b * a) + b ^ 2) / (2 * ε) + ε * (a ^ 2 + b ^ 2) + (a ^ 2 - b ^ 2) =
      (((a - b) + ε * (a + b)) ^ 2 + ε ^ 2 * (a - b) ^ 2) / (2 * ε) := by
    field_simp
    ring
  have h3 : 0 ≤ (((a - b) - ε * (a + b)) ^ 2 + ε ^ 2 * (a - b) ^ 2) / (2 * ε) := by positivity
  have h4 : 0 ≤ (((a - b) + ε * (a + b)) ^ 2 + ε ^ 2 * (a - b) ^ 2) / (2 * ε) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **The `L¹` estimate.** For `m ≤ n` and `ε > 0`,
`E|M_n - M_m| ≤ (1 - ∏_{m < i ≤ n} H_i) / ε + 2ε`. -/
lemma integral_abs_kakutaniDensity_sub_le (hac : ∀ i, ν i ≪ μ i) {m n : ℕ} (h : m ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x, |kakutaniDensity μ ν n x - kakutaniDensity μ ν m x| ∂Measure.infinitePi μ ≤
      (1 - ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i))) / ε +
        2 * ε := by
  have hM : ∀ k, Integrable (kakutaniDensity μ ν k) (Measure.infinitePi μ) :=
    integrable_kakutaniDensity
  have hS : Integrable (fun x ↦ kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x)
      (Measure.infinitePi μ) := integrable_kakutaniSqrt_mul h
  have h2S : Integrable (fun x ↦ 2 * (kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x))
      (Measure.infinitePi μ) := hS.const_mul 2
  have h1 : Integrable (fun x ↦ kakutaniDensity μ ν n x -
      2 * (kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x)) (Measure.infinitePi μ) :=
    (hM n).sub h2S
  have hint : Integrable (fun x ↦ kakutaniDensity μ ν n x -
      2 * (kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x) + kakutaniDensity μ ν m x)
      (Measure.infinitePi μ) := h1.add (hM m)
  have hsum : Integrable (fun x ↦ kakutaniDensity μ ν n x + kakutaniDensity μ ν m x)
      (Measure.infinitePi μ) := (hM n).add (hM m)
  calc ∫ x, |kakutaniDensity μ ν n x - kakutaniDensity μ ν m x| ∂Measure.infinitePi μ
      ≤ ∫ x, ((kakutaniDensity μ ν n x - 2 * (kakutaniSqrt μ ν m x * kakutaniSqrt μ ν n x) +
          kakutaniDensity μ ν m x) / (2 * ε) +
          ε * (kakutaniDensity μ ν n x + kakutaniDensity μ ν m x)) ∂Measure.infinitePi μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          ((hint.div_const _).add (hsum.const_mul ε)) (.of_forall fun x ↦ ?_)
        simp only [← kakutaniSqrt_sq]
        exact abs_sq_sub_sq_le hε
    _ = (1 - ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i))) / ε +
          2 * ε := by
        rw [integral_add (hint.div_const _) (hsum.const_mul ε), integral_div,
          integral_const_mul, integral_add (hM n) (hM m), integral_add h1 (hM m),
          integral_sub (hM n) h2S, integral_const_mul,
          integral_kakutaniSqrt_mul hac h, integral_kakutaniDensity hac,
          integral_kakutaniDensity hac]
        field_simp
        ring

end Estimates

/-! ### Uniform integrability from an `L¹` Cauchy condition -/

/-- A sequence that is Cauchy in `L¹`, in the form "for every `ε` there is `m` with
`‖f n - f m‖₁ ≤ ε` for `n ≥ m`", is uniformly integrable in the measure-theoretic sense. -/
theorem unifIntegrable_of_eLpNorm_sub_le {α : Type*} {mα : MeasurableSpace α} {P : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 1 P)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ m, ∀ n, m ≤ n → eLpNorm (f n - f m) 1 P ≤ ε) :
    UnifIntegrable f 1 P := by
  refine unifIntegrable_iff.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨m, hm⟩ := hc (ε / 2) hε2
  have hG : UnifIntegrable (fun n ↦ f (min n m)) 1 P :=
    (unifIntegrable_finite le_rfl ENNReal.one_ne_top (f := fun k : Fin (m + 1) ↦ f k)
      fun k ↦ hf k).comp (fun n ↦ (⟨min n m, by omega⟩ : Fin (m + 1)))
  obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff.1 hG (ε / 2) hε2
  refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
  have hsplit : f i = f (min i m) + (f i - f (min i m)) := (add_sub_cancel _ _).symm
  calc eLpNorm (f i) 1 (P.restrict s)
      ≤ eLpNorm (f (min i m)) 1 (P.restrict s) +
          eLpNorm (f i - f (min i m)) 1 (P.restrict s) := by
        conv_lhs => rw [hsplit]
        exact eLpNorm_add_le le_rfl
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        · exact hδ' i s hs
        · refine (eLpNorm_restrict_le _ _ _ _).trans ?_
          rcases le_or_gt m i with h | h
          · rw [min_eq_right h]
            exact hm i h
          · rw [min_eq_left h.le, sub_self, eLpNorm_zero]
            exact bot_le
    _ = ε := ENNReal.add_halves ε

/-! ### Kakutani's theorem -/

section Kakutani

variable {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)]

omit mX in
lemma Iic_eq_range (n : ℕ) : Iic n = range (n + 1) := by
  ext i
  simp only [mem_Iic, mem_range]
  omega

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
lemma prod_Iic_hellinger_eq_mul {m n : ℕ} (h : m ≤ n) :
    ∏ i ∈ Iic n, TauCeti.hellingerAffinity (μ i) (ν i) =
      (∏ i ∈ Iic m, TauCeti.hellingerAffinity (μ i) (ν i)) *
        ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) := by
  rw [← prod_Iic_ite _ h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

lemma prod_Iic_ite_hellinger_mem (m n : ℕ) :
    0 ≤ ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) ∧
      ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) ≤ 1 := by
  have h0 : ∀ i ∈ Iic n, 0 ≤ (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) :=
    fun i _ ↦ by split_ifs <;> simp [TauCeti.hellingerAffinity_nonneg]
  refine ⟨Finset.prod_nonneg h0, Finset.prod_le_one₀ h0 fun i _ ↦ ?_⟩
  split_ifs
  · exact le_rfl
  · exact TauCeti.hellingerAffinity_le_one _ _

lemma antitone_prod_Iic_hellinger :
    Antitone fun n ↦ ∏ i ∈ Iic n, TauCeti.hellingerAffinity (μ i) (ν i) := by
  intro m n h
  simp only
  rw [prod_Iic_hellinger_eq_mul h]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ TauCeti.hellingerAffinity_nonneg _ _)
    (prod_Iic_ite_hellinger_mem m n).2

/-- **Kakutani's theorem, absolute continuity.** If `ν_i ≪ μ_i` for every `i` and the partial
products of the Hellinger affinities `H(μ_i, ν_i)` stay above a positive constant, then
`⊗ ν_i ≪ ⊗ μ_i`. -/
theorem infinitePi_absolutelyContinuous_of_hellinger (hac : ∀ i, ν i ≪ μ i)
    (hpos : ∃ c > 0, ∀ n, c ≤ ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i)) :
    Measure.infinitePi ν ≪ Measure.infinitePi μ := by
  obtain ⟨c, hc, hcn⟩ := hpos
  set A : ℕ → ℝ := fun n ↦ ∏ i ∈ Iic n, TauCeti.hellingerAffinity (μ i) (ν i) with hAdef
  have hcA : ∀ n, c ≤ A n := fun n ↦ by
    simp only [hAdef]
    rw [Iic_eq_range]
    exact hcn _
  set L := ⨅ n, A n
  have hL : c ≤ L := le_ciInf hcA
  have hLA : ∀ n, L ≤ A n := fun n ↦ ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hc.le.trans (hcA k)⟩ n
  have hAt : Tendsto A atTop (𝓝 L) := tendsto_atTop_ciInf antitone_prod_Iic_hellinger
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hc.le.trans (hcA k)⟩
  have hLpos : 0 < L := hc.trans_le hL
  -- the `L¹` Cauchy condition
  have hM : ∀ k, Integrable (kakutaniDensity μ ν k) (Measure.infinitePi μ) :=
    integrable_kakutaniDensity
  have hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ m, ∀ n, m ≤ n →
      eLpNorm (kakutaniDensity μ ν n - kakutaniDensity μ ν m) 1 (Measure.infinitePi μ) ≤ ε := by
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨0, fun _ _ ↦ le_top⟩
    set η := ε.toReal
    have hη : 0 < η := ENNReal.toReal_pos hε.ne' hεtop
    have hlim : Tendsto (fun m ↦ (1 - L / A m) / (η / 4)) atTop (𝓝 ((1 - L / L) / (η / 4))) :=
      ((tendsto_const_nhds.div hAt hLpos.ne').const_sub 1).div_const _
    rw [div_self hLpos.ne', sub_self, zero_div] at hlim
    obtain ⟨m, hm⟩ := (hlim.eventually (ge_mem_nhds (half_pos hη))).exists_forall_of_atTop
    refine ⟨m, fun n hn ↦ ?_⟩
    have hAm : 0 < A m := hLpos.trans_le (hLA m)
    have hB : 1 - ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) ≤
        1 - L / A m := by
      have hmul : A n = A m *
          ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) :=
        prod_Iic_hellinger_eq_mul hn
      have : L / A m ≤
          ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i)) := by
        rw [div_le_iff₀ hAm, mul_comm, ← hmul]
        exact hLA n
      linarith
    have hint := integral_abs_kakutaniDensity_sub_le hac hn (show 0 < η / 4 by positivity)
    rw [eLpNorm_one_eq_lintegral_eNorm ((hM n).sub (hM m)).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hM n).sub (hM m)), ← ENNReal.ofReal_toReal hεtop]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    have h1 : (1 - ∏ i ∈ Iic n, (if i ≤ m then 1 else TauCeti.hellingerAffinity (μ i) (ν i))) /
        (η / 4) ≤ (1 - L / A m) / (η / 4) := by gcongr
    linarith [hm m le_rfl, hm n hn]
  have hUI : UniformIntegrable (kakutaniDensity μ ν) 1 (Measure.infinitePi μ) := by
    refine ⟨unifIntegrable_of_eLpNorm_sub_le (fun n ↦ memLp_one_iff_integrable.2 (hM n))
      hcauchy, lt_of_le_of_lt (iSup_le fun n ↦ ?_) ENNReal.one_lt_top⟩
    rw [eLpNorm_one_eq_lintegral_eNorm (hM n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hM n)]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (kakutaniDensity_nonneg _ _),
      integral_kakutaniDensity hac, ENNReal.ofReal_one, le_rfl]
  exact absolutelyContinuous_of_uniformIntegrable
    ProbabilityTheory.ProductMalliavin.iSup_piLE_eq_pi
    stronglyMeasurable_kakutaniDensity kakutaniDensity_nonneg
    (infinitePi_eq_lintegral_kakutaniDensity hac) hUI

/-- **Kakutani's theorem, singularity.** If `ν_i ≪ μ_i` for every `i` and the partial products
of the Hellinger affinities `H(μ_i, ν_i)` tend to `0`, then `⊗ μ_i` and `⊗ ν_i` are mutually
singular. -/
theorem infinitePi_mutuallySingular_of_hellinger (hac : ∀ i, ν i ≪ μ i)
    (hzero : Tendsto (fun n ↦ ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i)) atTop
      (𝓝 0)) :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν := by
  set A : ℕ → ℝ := fun n ↦ ∏ i ∈ Iic n, TauCeti.hellingerAffinity (μ i) (ν i) with hAdef
  have hA : Tendsto A atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 hzero
    simpa only [hAdef, Iic_eq_range] using this
  have hN : ∀ k : ℕ, ∃ n, A n ≤ (1 / 2 : ℝ) ^ k := fun k ↦
    (hA.eventually (ge_mem_nhds (by positivity))).exists
  choose N hN using hN
  set P := Measure.infinitePi μ
  set Q := Measure.infinitePi ν
  set S : ℕ → Set (Π i, X i) := fun k ↦ {x | 1 ≤ kakutaniDensity μ ν (N k) x} with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦
    measurableSet_le measurable_const (measurable_kakutaniDensity _)
  -- Markov's inequality under `P` for `√M_n`
  have hPS : ∀ k, P (S k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hsub : S k ⊆ {x | 1 ≤ kakutaniSqrt μ ν (N k) x} := by
      intro x hx
      simp only [hSdef, Set.mem_ofPred_eq, ← kakutaniSqrt_sq] at hx ⊢
      nlinarith [kakutaniSqrt_nonneg (μ := μ) (ν := ν) (N k) x]
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (.of_forall (kakutaniSqrt_nonneg (μ := μ) (ν := ν) (N k)))
      (integrable_kakutaniSqrt (N k)) 1
    rw [one_mul, integral_kakutaniSqrt hac] at hmk
    calc P (S k) ≤ P {x | 1 ≤ kakutaniSqrt μ ν (N k) x} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {x | 1 ≤ kakutaniSqrt μ ν (N k) x}) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal (hmk.trans (hN k))
  -- the complement under `Q`
  have hQS : ∀ k, Q (S k)ᶜ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hc : (S k)ᶜ = {x | kakutaniDensity μ ν (N k) x < 1} := by
      ext x
      simp [hSdef]
    have hcm : MeasurableSet[Filtration.piLE (X := X) (N k)]
        {x | kakutaniDensity μ ν (N k) x < 1} :=
      measurableSet_lt (stronglyMeasurable_kakutaniDensity (N k)).measurable measurable_const
    rw [hc, infinitePi_eq_lintegral_kakutaniDensity hac _ _ hcm]
    calc ∫⁻ x in {x | kakutaniDensity μ ν (N k) x < 1},
          ENNReal.ofReal (kakutaniDensity μ ν (N k) x) ∂P
        ≤ ∫⁻ x in {x | kakutaniDensity μ ν (N k) x < 1},
          ENNReal.ofReal (kakutaniSqrt μ ν (N k) x) ∂P := by
          refine setLIntegral_mono (measurable_kakutaniSqrt _).ennreal_ofReal fun x hx ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Set.mem_ofPred_eq, ← kakutaniSqrt_sq] at hx ⊢
          nlinarith [kakutaniSqrt_nonneg (μ := μ) (ν := ν) (N k) x]
      _ ≤ ∫⁻ x, ENNReal.ofReal (kakutaniSqrt μ ν (N k) x) ∂P := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (A (N k)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kakutaniSqrt _)
            (.of_forall (kakutaniSqrt_nonneg _)), integral_kakutaniSqrt hac]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal (hN k)
  -- Borel–Cantelli
  set T := ⋂ K, ⋃ k ≥ K, S k
  have hT : T = limsup S atTop := (limsup_eq_iInf_iSup_of_nat).symm
  refine ⟨T, MeasurableSet.iInter fun K ↦ MeasurableSet.biUnion (Set.to_countable _)
    fun k _ ↦ hSm k, ?_, ?_⟩
  · rw [hT]
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (tsum_le_tsum hPS))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  · simp only [T, Set.compl_iInter, Set.compl_iUnion]
    refine measure_iUnion_null fun K ↦ le_antisymm ?_ bot_le
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num))
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩)
    exact (measure_mono (Set.iInter₂_subset k hk)).trans (hQS k)

/-- The partial products of the Hellinger affinities decrease to their infimum. -/
theorem tendsto_prod_hellingerAffinity :
    Tendsto (fun n ↦ ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i)) atTop
      (𝓝 (⨅ n, ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i))) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ ?_) ⟨0, ?_⟩
  · rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦
      TauCeti.hellingerAffinity_nonneg _ _) (TauCeti.hellingerAffinity_le_one _ _)
  · rintro _ ⟨n, rfl⟩
    exact Finset.prod_nonneg fun i _ ↦ TauCeti.hellingerAffinity_nonneg _ _

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
lemma iInf_prod_hellingerAffinity_nonneg :
    0 ≤ ⨅ n, ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i) :=
  le_ciInf fun _ ↦ Finset.prod_nonneg fun _ _ ↦ TauCeti.hellingerAffinity_nonneg _ _

/-- **Kakutani's theorem.** If `ν_i ≪ μ_i` for every `i`, then `⊗ ν_i ≪ ⊗ μ_i` iff the
partial products of the Hellinger affinities have a positive limit. -/
theorem infinitePi_absolutelyContinuous_iff (hac : ∀ i, ν i ≪ μ i) :
    Measure.infinitePi ν ≪ Measure.infinitePi μ ↔
      0 < ⨅ n, ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i) := by
  refine ⟨fun h ↦ (iInf_prod_hellingerAffinity_nonneg).lt_of_ne fun h0 ↦ ?_, fun h ↦
    infinitePi_absolutelyContinuous_of_hellinger hac ⟨_, h, fun n ↦ ciInf_le ⟨0, ?_⟩ n⟩⟩
  · have hs := infinitePi_mutuallySingular_of_hellinger hac
      (h0 ▸ tendsto_prod_hellingerAffinity)
    exact IsProbabilityMeasure.ne_zero _
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h hs.symm)
  · rintro _ ⟨n, rfl⟩
    exact Finset.prod_nonneg fun i _ ↦ TauCeti.hellingerAffinity_nonneg _ _

/-- **Kakutani's theorem, singular case.** If `ν_i ≪ μ_i` for every `i`, then `⊗ μ_i` and
`⊗ ν_i` are mutually singular iff the partial products of the Hellinger affinities tend to
`0`. -/
theorem infinitePi_mutuallySingular_iff (hac : ∀ i, ν i ≪ μ i) :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔
      ⨅ n, ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i) = 0 := by
  refine ⟨fun hs ↦ ?_, fun h0 ↦ infinitePi_mutuallySingular_of_hellinger hac
    (h0 ▸ tendsto_prod_hellingerAffinity)⟩
  by_contra hne
  have h := (infinitePi_absolutelyContinuous_iff hac).2
    ((iInf_prod_hellingerAffinity_nonneg).lt_of_ne (Ne.symm hne))
  exact IsProbabilityMeasure.ne_zero _
    (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h hs.symm)

/-- **Kakutani's dichotomy.** If `μ_i` and `ν_i` are equivalent for every `i`, then `⊗ μ_i` and
`⊗ ν_i` are equivalent iff `∏ H(μ_i, ν_i) > 0`, and mutually singular otherwise. -/
theorem infinitePi_equivalent_iff (hac : ∀ i, ν i ≪ μ i) (hac' : ∀ i, μ i ≪ ν i) :
    (Measure.infinitePi ν ≪ Measure.infinitePi μ ∧
      Measure.infinitePi μ ≪ Measure.infinitePi ν) ↔
      0 < ⨅ n, ∏ i ∈ range n, TauCeti.hellingerAffinity (μ i) (ν i) := by
  refine ⟨fun h ↦ (infinitePi_absolutelyContinuous_iff hac).1 h.1, fun h ↦
    ⟨(infinitePi_absolutelyContinuous_iff hac).2 h,
      (infinitePi_absolutelyContinuous_iff hac').2 ?_⟩⟩
  simp_rw [TauCeti.hellingerAffinity_comm (ν _)]
  exact h

theorem infinitePi_equivalent_or_mutuallySingular (hac : ∀ i, ν i ≪ μ i)
    (hac' : ∀ i, μ i ≪ ν i) :
    (Measure.infinitePi ν ≪ Measure.infinitePi μ ∧
      Measure.infinitePi μ ≪ Measure.infinitePi ν) ∨
      Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν := by
  rcases (iInf_prod_hellingerAffinity_nonneg (μ := μ) (ν := ν)).lt_or_eq with h | h
  · exact .inl ((infinitePi_equivalent_iff hac hac').2 h)
  · exact .inr ((infinitePi_mutuallySingular_iff hac).2 h.symm)

end Kakutani

/-! ### Products and series -/

/-- For `0 < a_i ≤ 1`, the partial products `∏_{i < n} a_i` have a positive infimum iff
`∑ (1 - a_i) < ∞`. -/
theorem iInf_prod_pos_iff_summable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (ha1 : ∀ i, a i ≤ 1) :
    0 < ⨅ n, ∏ i ∈ range n, a i ↔ Summable fun i ↦ 1 - a i := by
  have hbdd : BddBelow (Set.range fun n ↦ ∏ i ∈ range n, a i) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Finset.prod_nonneg fun i _ ↦ (ha i).le⟩
  constructor
  · intro hpos
    refine summable_of_sum_range_le (c := -Real.log (⨅ n, ∏ i ∈ range n, a i))
      (fun i ↦ sub_nonneg.2 (ha1 i)) fun n ↦ ?_
    have h1 : ∏ i ∈ range n, a i ≤ Real.exp (-∑ i ∈ range n, (1 - a i)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ ↦ (ha i).le) fun i _ ↦ by
        linarith [Real.add_one_le_exp (-(1 - a i))]
    have h2 : ⨅ n, ∏ i ∈ range n, a i ≤ Real.exp (-∑ i ∈ range n, (1 - a i)) :=
      (ciInf_le hbdd n).trans h1
    have h3 := Real.log_le_log hpos h2
    rw [Real.log_exp] at h3
    linarith
  · intro hs
    have hev : ∀ᶠ i in atTop, 1 / 2 ≤ a i := by
      have := hs.tendsto_atTop_zero.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
      filter_upwards [this] with i hi
      linarith
    have hlog : Summable fun i ↦ -Real.log (a i) := by
      refine (hs.mul_left 2).of_norm_bounded_eventually_nat ?_
      filter_upwards [hev] with i hi
      have hl : Real.log (a i) ≤ 0 := Real.log_nonpos (ha i).le (ha1 i)
      have hl' := Real.one_sub_inv_le_log_of_pos (ha i)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have : 1 - (a i)⁻¹ ≥ -(2 * (1 - a i)) := by
        have hai : 0 < a i := ha i
        have : 1 - (a i)⁻¹ - -(2 * (1 - a i)) = (1 - a i) * (2 * a i - 1) / a i := by
          field_simp
          ring
        have h0 : 0 ≤ (1 - a i) * (2 * a i - 1) / a i :=
          div_nonneg (mul_nonneg (by linarith [ha1 i]) (by linarith)) hai.le
        linarith
      linarith
    refine lt_of_lt_of_le (Real.exp_pos (-∑' i, -Real.log (a i))) (le_ciInf fun n ↦ ?_)
    calc Real.exp (-∑' i, -Real.log (a i))
        ≤ Real.exp (-∑ i ∈ range n, -Real.log (a i)) := by
          gcongr
          exact hlog.sum_le_tsum _ fun i _ ↦ by
            linarith [Real.log_nonpos (ha i).le (ha1 i)]
      _ = ∏ i ∈ range n, a i := by
          rw [Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
          exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (ha i)

/-- If `D_i ≥ 0`, the partial products of `exp (-D_i / 2)` have a positive infimum iff
`∑ D_i < ∞`. -/
theorem iInf_prod_exp_pos_iff_summable {D : ℕ → ℝ} (hD : ∀ i, 0 ≤ D i) :
    0 < ⨅ n, ∏ i ∈ range n, Real.exp (-D i / 2) ↔ Summable D := by
  have hprod (n : ℕ) : ∏ i ∈ range n, Real.exp (-D i / 2) =
      Real.exp (-(∑ i ∈ range n, D i) / 2) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  simp_rw [hprod]
  have hbdd : BddBelow (Set.range fun n ↦ Real.exp (-(∑ i ∈ range n, D i) / 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (Real.exp_pos _).le⟩
  constructor
  · intro hpos
    refine summable_of_sum_range_le
      (c := -2 * Real.log (⨅ n, Real.exp (-(∑ i ∈ range n, D i) / 2))) hD fun n ↦ ?_
    have h := Real.log_le_log hpos (ciInf_le hbdd n)
    rw [Real.log_exp] at h
    linarith
  · intro hs
    refine lt_of_lt_of_le (Real.exp_pos (-(∑' i, D i) / 2)) (le_ciInf fun n ↦ ?_)
    gcongr
    exact hs.sum_le_tsum _ fun i _ ↦ hD i

section Summable

variable {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)]

omit mX in
/-- If `Q ≪ P` for probability measures, their Hellinger affinity is positive. -/
lemma hellingerAffinity_pos {Y : Type*} [MeasurableSpace Y] {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : Q ≪ P) :
    0 < TauCeti.hellingerAffinity P Q := by
  refine (TauCeti.hellingerAffinity_nonneg P Q).lt_of_ne fun h ↦ ?_
  have hs := TauCeti.hellingerAffinity_eq_zero_iff.1 h.symm
  exact IsProbabilityMeasure.ne_zero _
    (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hs.symm)

/-- **Kakutani's theorem, series form.** If `ν_i ≪ μ_i` for every `i`, then
`⊗ ν_i ≪ ⊗ μ_i` iff `∑ (1 - H(μ_i, ν_i)) < ∞`. -/
theorem infinitePi_absolutelyContinuous_iff_summable (hac : ∀ i, ν i ≪ μ i) :
    Measure.infinitePi ν ≪ Measure.infinitePi μ ↔
      Summable fun i ↦ 1 - TauCeti.hellingerAffinity (μ i) (ν i) := by
  rw [infinitePi_absolutelyContinuous_iff hac]
  exact iInf_prod_pos_iff_summable (fun i ↦ hellingerAffinity_pos (hac i))
    fun i ↦ TauCeti.hellingerAffinity_le_one _ _

/-- **Kakutani's theorem, series form, singular case.** If `ν_i ≪ μ_i` for every `i`, then
`⊗ μ_i ⟂ ⊗ ν_i` iff `∑ (1 - H(μ_i, ν_i)) = ∞`. -/
theorem infinitePi_mutuallySingular_iff_not_summable (hac : ∀ i, ν i ≪ μ i) :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔
      ¬ Summable fun i ↦ 1 - TauCeti.hellingerAffinity (μ i) (ν i) := by
  rw [infinitePi_mutuallySingular_iff hac, ← infinitePi_absolutelyContinuous_iff_summable hac,
    infinitePi_absolutelyContinuous_iff hac, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ h.antisymm iInf_prod_hellingerAffinity_nonneg⟩

/-- **Kakutani's dichotomy, series form.** If `μ_i` and `ν_i` are equivalent for every `i`,
then `⊗ μ_i` and `⊗ ν_i` are equivalent iff `∑ (1 - H(μ_i, ν_i)) < ∞`. -/
theorem infinitePi_equivalent_iff_summable (hac : ∀ i, ν i ≪ μ i) (hac' : ∀ i, μ i ≪ ν i) :
    (Measure.infinitePi ν ≪ Measure.infinitePi μ ∧
      Measure.infinitePi μ ≪ Measure.infinitePi ν) ↔
      Summable fun i ↦ 1 - TauCeti.hellingerAffinity (μ i) (ν i) := by
  rw [infinitePi_equivalent_iff hac hac']
  exact iInf_prod_pos_iff_summable (fun i ↦ hellingerAffinity_pos (hac i))
    fun i ↦ TauCeti.hellingerAffinity_le_one _ _

/-- **Kakutani's theorem with the affinity written through `rnDeriv`** (a statement in Mathlib's
terms): if `ν_i ≪ μ_i` for every `i`, with `H_i = ∫ √(dν_i/dμ_i) dμ_i`, then `⊗ ν_i ≪ ⊗ μ_i`
iff `∑ (1 - H_i) < ∞`, and `⊗ μ_i ⟂ ⊗ ν_i` otherwise. -/
theorem kakutani_rnDeriv (hac : ∀ i, ν i ≪ μ i) :
    (Measure.infinitePi ν ≪ Measure.infinitePi μ ↔
      Summable fun i ↦ 1 - ∫ x, √((ν i).rnDeriv (μ i) x).toReal ∂μ i) ∧
    (Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔
      ¬ Summable fun i ↦ 1 - ∫ x, √((ν i).rnDeriv (μ i) x).toReal ∂μ i) := by
  simp_rw [← hellingerAffinity_eq_integral_sqrt_rnDeriv (hac _)]
  exact ⟨infinitePi_absolutelyContinuous_iff_summable hac,
    infinitePi_mutuallySingular_iff_not_summable hac⟩

/-- **Kakutani's theorem for Poisson laws**: for `m_i ≠ 0`, `⊗ Po(r_i) ≪ ⊗ Po(m_i)` iff
`∑ (√m_i - √r_i)² < ∞`. -/
theorem infinitePi_poissonMeasure_absolutelyContinuous_iff {m r : ℕ → ℝ≥0}
    (hm : ∀ i, m i ≠ 0) :
    Measure.infinitePi (fun i ↦ poissonMeasure (r i)) ≪
        Measure.infinitePi (fun i ↦ poissonMeasure (m i)) ↔
      Summable fun i ↦ (√(m i : ℝ) - √(r i : ℝ)) ^ 2 := by
  have hac : ∀ i, poissonMeasure (r i) ≪ poissonMeasure (m i) := fun i ↦ by
    rw [poissonMeasure_eq_withDensity (hm i) (r i)]
    exact withDensity_absolutelyContinuous _ _
  have hH : ∀ i, TauCeti.hellingerAffinity (poissonMeasure (m i)) (poissonMeasure (r i)) =
      Real.exp (-(√(m i : ℝ) - √(r i : ℝ)) ^ 2 / 2) :=
    fun i ↦ hellingerAffinity_poissonMeasure (hm i) _
  rw [infinitePi_absolutelyContinuous_iff hac]
  simp_rw [hH]
  exact iInf_prod_exp_pos_iff_summable fun _ ↦ sq_nonneg _

/-- **Kakutani's theorem for Poisson laws, singular case**: for `m_i ≠ 0`,
`⊗ Po(m_i) ⟂ ⊗ Po(r_i)` iff `∑ (√m_i - √r_i)² = ∞`. -/
theorem infinitePi_poissonMeasure_mutuallySingular_iff {m r : ℕ → ℝ≥0}
    (hm : ∀ i, m i ≠ 0) :
    Measure.infinitePi (fun i ↦ poissonMeasure (m i)) ⟂ₘ
        Measure.infinitePi (fun i ↦ poissonMeasure (r i)) ↔
      ¬ Summable fun i ↦ (√(m i : ℝ) - √(r i : ℝ)) ^ 2 := by
  have hac : ∀ i, poissonMeasure (r i) ≪ poissonMeasure (m i) := fun i ↦ by
    rw [poissonMeasure_eq_withDensity (hm i) (r i)]
    exact withDensity_absolutelyContinuous _ _
  rw [infinitePi_mutuallySingular_iff_not_summable hac,
    ← infinitePi_absolutelyContinuous_iff_summable hac,
    infinitePi_poissonMeasure_absolutelyContinuous_iff hm]

end Summable

/-! ### The discrete Hellinger process -/

section HellingerProcess

/-- The increments of the discrete-time Hellinger process of a density process `Z` (Jacod):
`ρ_k = E_P[√(Z_{k+1} / Z_k) | ℱ_k]`, with `Z_{k+1} / 0 = 0`. -/
noncomputable def hellingerIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  P[fun ω ↦ √(Z (k + 1) ω / Z k ω) | ℱ k]

/-- The discrete-time Hellinger process at infinity, `h_∞ = ∑_k (1 - ρ_k) ∈ [0, ∞]`. -/
noncomputable def hellingerProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (1 - hellingerIncrement P ℱ Z k ω)

variable {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)]

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
lemma kakutaniDensity_succ (k : ℕ) (x : Π i, X i) :
    kakutaniDensity μ ν (k + 1) x =
      kakutaniDensity μ ν k x * ((ν (k + 1)).rnDeriv (μ (k + 1)) (x (k + 1))).toReal := by
  simp only [kakutaniDensity, Iic_eq_range, Finset.prod_range_succ]

/-- For a product measure the coordinate `k + 1` is independent of the first `k + 1`
coordinates. -/
lemma indep_comap_eval_piLE (k : ℕ) :
    Indep (MeasurableSpace.comap (fun x : Π i, X i ↦ x (k + 1)) (mX (k + 1)))
      (Filtration.piLE (X := X) k) (Measure.infinitePi μ) := by
  have h := (iIndepFun_infinitePi (P := μ) (X := fun i (x : X i) ↦ x)
    fun _ ↦ measurable_id).indepFun_finset {k + 1} (Iic k)
    (Finset.disjoint_singleton_left.2 (by simp)) fun i ↦ measurable_pi_apply i
  rw [IndepFun_iff_Indep] at h
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine indep_of_indep_of_le_left h ?_
  exact Measurable.comap_le ((measurable_pi_apply (⟨k + 1, Finset.mem_singleton_self _⟩ :
    ({k + 1} : Finset ℕ))).comp
      (comap_measurable (fun (a : Π i, X i) (i : ({k + 1} : Finset ℕ)) ↦ a i)))

/-- **The Hellinger process of a product is deterministic**: `ρ_k = H(μ_{k+1}, ν_{k+1})` on
`{M_k > 0}` and `0` elsewhere, `P`-a.s. -/
theorem hellingerIncrement_kakutaniDensity (hac : ∀ i, ν i ≪ μ i) (k : ℕ) :
    hellingerIncrement (Measure.infinitePi μ) Filtration.piLE (kakutaniDensity μ ν) k
      =ᵐ[Measure.infinitePi μ] fun x ↦ {x | 0 < kakutaniDensity μ ν k x}.indicator 1 x *
        TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1)) := by
  set e : (Π i, X i) → ℝ := {x | 0 < kakutaniDensity μ ν k x}.indicator 1
  set g : (Π i, X i) → ℝ := fun x ↦ √((ν (k + 1)).rnDeriv (μ (k + 1)) (x (k + 1))).toReal
  have hpt : (fun x ↦ √(kakutaniDensity μ ν (k + 1) x / kakutaniDensity μ ν k x)) = e * g := by
    ext x
    simp only [Pi.mul_apply, e, g, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs with hx
    · rw [kakutaniDensity_succ, mul_div_cancel_left₀ _ hx.ne', one_mul]
    · have : kakutaniDensity μ ν k x = 0 :=
        le_antisymm (not_lt.1 hx) (kakutaniDensity_nonneg _ _)
      rw [this, div_zero, Real.sqrt_zero, zero_mul]
  have hem : StronglyMeasurable[Filtration.piLE (X := X) k] e :=
    (stronglyMeasurable_const.indicator
      (measurableSet_lt measurable_const (stronglyMeasurable_kakutaniDensity k).measurable))
  have hgi : Integrable g (Measure.infinitePi μ) := by
    have := integrable_prod_infinitePi (μ := μ) {k + 1}
      (g := fun i y ↦ √((ν i).rnDeriv (μ i) y).toReal) fun _ ↦ integrable_sqrt_toReal_rnDeriv
    simpa only [Finset.prod_singleton] using this
  have heg : Integrable (e * g) (Measure.infinitePi μ) := by
    refine hgi.mono ((hem.mono (Filtration.piLE.le k)).aestronglyMeasurable.mul
      hgi.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, e, Set.indicator, Pi.one_apply, norm_mul]
    split_ifs <;> simp
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := Filtration.piLE (X := X) k)
    (μ := Measure.infinitePi μ) hem heg hgi
  have h2 := condExp_indep_eq (μ := Measure.infinitePi μ) (f := g)
    (m₁ := MeasurableSpace.comap (fun x : Π i, X i ↦ x (k + 1)) (mX (k + 1)))
    (measurable_pi_apply (k + 1)).comap_le (Filtration.piLE.le k)
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt.comp
      (comap_measurable (fun x : Π i, X i ↦ x (k + 1)))).stronglyMeasurable
    (indep_comap_eval_piLE k)
  have hint : ∫ x, g x ∂Measure.infinitePi μ =
      TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1)) := by
    have := integral_prod_infinitePi (μ := μ) {k + 1}
      (g := fun i y ↦ √((ν i).rnDeriv (μ i) y).toReal)
      fun _ ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt
    simp only [Finset.prod_singleton] at this
    rw [this, hellingerAffinity_eq_integral_sqrt_rnDeriv (hac _)]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hellingerIncrement, hpt, hx1, Pi.mul_apply, hx2, hint]

/-- Under `Q = ⊗ ν_i`, the Hellinger process of the product density process is deterministic:
`h_∞ = ∑_k (1 - H(μ_{k+1}, ν_{k+1}))`, `Q`-a.s. -/
theorem ae_hellingerProcess_kakutaniDensity (hac : ∀ i, ν i ≪ μ i) :
    ∀ᵐ x ∂Measure.infinitePi ν,
      hellingerProcess (Measure.infinitePi μ) Filtration.piLE (kakutaniDensity μ ν) x =
        ∑' k, ENNReal.ofReal (1 - TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1))) := by
  have hk : ∀ k, ∀ᵐ x ∂Measure.infinitePi ν,
      hellingerIncrement (Measure.infinitePi μ) Filtration.piLE (kakutaniDensity μ ν) k x =
        TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1)) := by
    intro k
    set A := {x | hellingerIncrement (Measure.infinitePi μ) Filtration.piLE
      (kakutaniDensity μ ν) k x = {x | 0 < kakutaniDensity μ ν k x}.indicator 1 x *
        TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1))}
    have hAm : MeasurableSet[Filtration.piLE (X := X) k] A := by
      refine measurableSet_eq_fun (stronglyMeasurable_condExp (m := Filtration.piLE (X := X) k)
        (μ := Measure.infinitePi μ)).measurable ?_
      exact (stronglyMeasurable_const.indicator (measurableSet_lt measurable_const
        (stronglyMeasurable_kakutaniDensity k).measurable)).measurable.mul_const _
    have hPA : Measure.infinitePi μ Aᶜ = 0 :=
      ae_iff.1 (hellingerIncrement_kakutaniDensity hac k)
    have hQA : Measure.infinitePi ν Aᶜ = 0 := by
      rw [infinitePi_eq_lintegral_kakutaniDensity hac k _ hAm.compl]
      exact setLIntegral_measure_zero _ _ hPA
    have hBm : MeasurableSet[Filtration.piLE (X := X) k] {x | kakutaniDensity μ ν k x ≤ 0} :=
      measurableSet_le (stronglyMeasurable_kakutaniDensity k).measurable measurable_const
    have hQB : Measure.infinitePi ν {x | kakutaniDensity μ ν k x ≤ 0} = 0 := by
      rw [infinitePi_eq_lintegral_kakutaniDensity hac k _ hBm,
        setLIntegral_congr_fun (Filtration.piLE.le k _ hBm) (g := fun _ ↦ 0)
          fun x hx ↦ ENNReal.ofReal_eq_zero.2 hx, lintegral_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hQA,
      measure_eq_zero_iff_ae_notMem.1 hQB] with x hxA hxB
    simp only [Set.mem_compl_iff, not_not, A, Set.mem_ofPred_eq] at hxA
    simp only [not_le] at hxB
    rw [hxA, Set.indicator_of_mem (show x ∈ {x | 0 < kakutaniDensity μ ν k x} from hxB),
      Pi.one_apply, one_mul]
  filter_upwards [ae_all_iff.2 hk] with x hx
  simp only [hellingerProcess, hx]

/-- The product case of Kabanov, Liptser and Shiryaev's predictable criterion (Theorem 1).
For `P = ⊗ μ_i`, `Q = ⊗ ν_i` with `ν_i ≪ μ_i`, use the coordinate filtration and the density
process `M_n`. With `h_∞ = ∑_k (1 - ρ_k)`, `Q ≪ P` iff `Q {h_∞ = ∞} = 0`, and `P ⟂ Q` iff
`Q {h_∞ = ∞} = 1`. -/
theorem infinitePi_hellingerProcess_criterion (hac : ∀ i, ν i ≪ μ i) :
    (Measure.infinitePi ν ≪ Measure.infinitePi μ ↔ Measure.infinitePi ν
        {x | hellingerProcess (Measure.infinitePi μ) Filtration.piLE (kakutaniDensity μ ν) x = ∞}
          = 0) ∧
    (Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔ Measure.infinitePi ν
        {x | hellingerProcess (Measure.infinitePi μ) Filtration.piLE (kakutaniDensity μ ν) x = ∞}
          = 1) := by
  set c := ∑' k, ENNReal.ofReal (1 - TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1)))
  have hQ : Measure.infinitePi ν
      {x | hellingerProcess (Measure.infinitePi μ) Filtration.piLE (kakutaniDensity μ ν) x = ∞} =
      Measure.infinitePi ν {_x | c = ∞} :=
    measure_congr ((ae_hellingerProcess_kakutaniDensity hac).mono fun x hx ↦ by
      change (_ = ∞ ↔ c = ∞)
      rw [hx])
  have hnn : ∀ k, 0 ≤ 1 - TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1)) :=
    fun k ↦ sub_nonneg.2 (TauCeti.hellingerAffinity_le_one _ _)
  rw [hQ, infinitePi_absolutelyContinuous_iff_summable hac,
    infinitePi_mutuallySingular_iff_not_summable hac,
    ← summable_nat_add_iff 1]
  by_cases hs : Summable fun k ↦ 1 - TauCeti.hellingerAffinity (μ (k + 1)) (ν (k + 1))
  · have hc : c ≠ ∞ := hs.tsum_ofReal_ne_top
    simp only [hc, Set.ofPred_false, measure_empty]
    exact ⟨iff_of_true hs trivial, iff_of_false (not_not.2 hs) zero_ne_one⟩
  · have hc : c = ∞ := by
      by_contra hc
      refine hs ((ENNReal.summable_toReal hc).congr fun k ↦ ?_)
      exact ENNReal.toReal_ofReal (hnn k)
    simp only [hc, Set.ofPred_true, measure_univ]
    exact ⟨iff_of_false hs one_ne_zero, iff_of_true hs trivial⟩

end HellingerProcess

end ProbabilityTheory.Kakutani
