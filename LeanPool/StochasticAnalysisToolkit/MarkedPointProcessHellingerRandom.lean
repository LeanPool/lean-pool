/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoissonStopping

/-!
# Uniform bounds for Poisson equivalence with a random predictable factor

Let `P` be the Poisson process with finite mark intensity `ν` on the canonical space and `Pʸ`
the law with compensator `φ(t, z) dt ν(dz)`, where `φ = mppPredFactor y` is a bounded random
predictable factor, `ε ≤ yₙ ≤ C`, `0 < ε`, `C < ∞`. The explicit density on `𝓕_t` specializes
Jacod's likelihood formula (1975, equation (14) and Theorem 5.1).
`L^y_t = ∏_{k ≥ 1, Tₖ ≤ t} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, t] × E} (φ - 1) ds ν(dz))`.

For a random factor the exponential formula is not available, but the identity is pathwise:

* `(L^y_t)² = L^{y²}_t · exp(∫_{(T₀, t] × E} (φ - 1)²)`,
* `(L^y_t)⁻¹ = L^{y⁻¹}_t · exp(∫_{(T₀, t] × E} (φ - 1)² / φ)` (on the strata),

and `E_P[L^{y²}_t] = E_P[L^{y⁻¹}_t] = 1` because `y²` and `y⁻¹` are again bounded random
predictable factors. Hence, **if the `L²` integral `∫_{(T₀, ∞] × E} (φ - 1)² ds ν(dz)` is bounded
by a deterministic constant `K` almost surely**, then `E_P[L_t²] ≤ e^K` and
`E_P[L_t⁻¹] ≤ e^{K / ε}` for all `t`: the density martingale is bounded in `L²`, hence uniformly
integrable, so `Pʸ ≪ P` on `𝓕_∞`, and its limit is positive (Fatou), so `P ≪ Pʸ` on `𝓕_∞`. Since
`(φ - 1)² ≤ (√C + 1)² (√φ - 1)²`, the same holds when the **Hellinger integral**
`∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` is bounded by a deterministic constant almost surely.

These uniform bounds give sufficient conditions for equivalence in the setting of the
Hellinger criterion of Kabanov–Liptser–Shiryaev (1980, equation (155) and Theorem 20).

## Main results

* `poissonPredGirsanovDensityAt_sq_eq`, `poissonPredGirsanovDensityAt_inv_eq`: the pathwise
  identities above.
* `lintegral_poissonPredGirsanovDensityAt_sq_le`, `lintegral_inv_poissonPredGirsanovDensityAt_le`:
  `E_P[L_t²] ≤ e^K`, `E_P[L_t⁻¹] ≤ e^{K / ε}`.
* `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_lintegral_sq_le`:
  **`Pʸ ~ P` on `𝓕_∞` under a uniform `L²` bound on the random factor**.
* `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_hellinger_le`:
  **`Pʸ ~ P` on `𝓕_∞` under a uniform Hellinger bound on the random factor**.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
* Yu. M. Kabanov, R. Sh. Liptser, A. N. Shiryaev, *Absolute continuity and singularity of
  locally absolutely continuous probability distributions. II*, Math. USSR-Sb. 36 (1980),
  31–58, doi:10.1070/SM1980v036n01ABEH001760.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}

/-! ### Pathwise identities -/

section Pathwise

/-- Off the strata `{Tₙ ≤ t < Tₙ₊₁}`, the explicit density vanishes. -/
theorem poissonPredGirsanovDensityAt_of_notMem {t : ℝ≥0∞} {ω : ℕ → ℝ≥0∞ × E}
    (h : ω ∉ ⋃ n, mppStratum seqTime n t) : poissonPredGirsanovDensityAt ν y t ω = 0 :=
  tsum_eq_zero_iff.2 fun n => indicator_of_notMem (fun h' => h (mem_iUnion.2 ⟨n, h'⟩)) _

/-- With a bounded random factor, the explicit density is finite. -/
theorem poissonPredGirsanovDensityAt_ne_top_of_le (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C)
    (t : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) : poissonPredGirsanovDensityAt ν y t ω ≠ ⊤ := by
  by_cases h : ω ∈ ⋃ n, mppStratum seqTime n t
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    rw [poissonPredGirsanovDensityAt_of_mem hn]
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun k _ => ne_top_of_le_ne_top hC (hyC _ _))
      ENNReal.ofReal_ne_top
  · rw [poissonPredGirsanovDensityAt_of_notMem h]
    exact ENNReal.zero_ne_top

/-- **The square of the density** for a random factor: for `t < ∞`,
`(L^y_t)² = L^{y²}_t · exp(∫_{(T₀, t] × E} (φ - 1)² ds ν(dz))`, `φ = mppPredFactor y`. -/
theorem poissonPredGirsanovDensityAt_sq_eq [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞} (ht : t < ⊤) (ω : ℕ → ℝ≥0∞ × E) :
    poissonPredGirsanovDensityAt ν y t ω ^ 2 =
      poissonPredGirsanovDensityAt ν (fun n p => y n p * y n p) t ω *
        ENNReal.ofReal (Real.exp (∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          ((mppPredFactor y ω p).toReal - 1) ^ 2 ∂(ennvolume.prod ν))) := by
  by_cases h : ω ∈ ⋃ n, mppStratum seqTime n t
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    rw [poissonPredGirsanovDensityAt_of_mem hn, poissonPredGirsanovDensityAt_of_mem hn]
    set φ := mppPredFactor y ω
    have hφ : Measurable φ := measurable_mppPredFactor hy ω
    have hφC : ∀ q, φ q ≤ C := fun q => hyC _ _
    have hφ2 : Measurable fun q => φ q * φ q := hφ.mul hφ
    have hCC : C * C ≠ ⊤ := ENNReal.mul_ne_top hC hC
    set I₁ := ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν)
    set I₂ := ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((φ p * φ p).toReal - 1) ∂(ennvolume.prod ν)
    set J := ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν)
    have hI : I₂ + (-I₁ + -I₁) = J := by
      have h1 := integrableOn_toReal_sub_one (ν := ν) hφ hC hφC (seqTime 0 ω) ht
      have h2 := integrableOn_toReal_sub_one (ν := ν) hφ2 hCC
        (fun q => mul_le_mul' (hφC q) (hφC q)) (seqTime 0 ω) ht
      rw [← neg_add, ← integral_add h1 h1, ← integral_neg]
      refine Eq.trans (integral_add h2 (h1.add h1).neg).symm ?_
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Pi.add_apply, Pi.neg_apply, ENNReal.toReal_mul]
      ring
    change (_ * ENNReal.ofReal (Real.exp (-I₁))) ^ 2 =
      _ * ENNReal.ofReal (Real.exp (-I₂)) * ENNReal.ofReal (Real.exp J)
    have he : ENNReal.ofReal (Real.exp (-I₁)) ^ 2 =
        ENNReal.ofReal (Real.exp (-I₂)) * ENNReal.ofReal (Real.exp J) := by
      rw [sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add, ← hI]
      congr 2
      ring
    rw [mul_pow, he, Finset.prod_mul_distrib, sq]
    ring
  · rw [poissonPredGirsanovDensityAt_of_notMem h, poissonPredGirsanovDensityAt_of_notMem h,
      zero_mul, sq, zero_mul]

/-- **The inverse of the density** for a random factor `ε ≤ y ≤ C`: for `t < ∞`, on the strata,
`(L^y_t)⁻¹ = L^{y⁻¹}_t · exp(∫_{(T₀, t] × E} (φ - 1)² / φ ds ν(dz))`, `φ = mppPredFactor y`. -/
theorem poissonPredGirsanovDensityAt_inv_eq [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞}
    (ht : t < ⊤) {ω : ℕ → ℝ≥0∞ × E} (h : ω ∈ ⋃ n, mppStratum seqTime n t) :
    (poissonPredGirsanovDensityAt ν y t ω)⁻¹ =
      poissonPredGirsanovDensityAt ν (fun n p => (y n p)⁻¹) t ω *
        ENNReal.ofReal (Real.exp (∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          ((mppPredFactor y ω p).toReal - 1) ^ 2 / (mppPredFactor y ω p).toReal
            ∂(ennvolume.prod ν))) := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  refine (ENNReal.eq_inv_of_mul_eq_one_left ?_).symm
  rw [poissonPredGirsanovDensityAt_of_mem hn, poissonPredGirsanovDensityAt_of_mem hn]
  set φ := mppPredFactor y ω
  have hφ : Measurable φ := measurable_mppPredFactor hy ω
  have hφC : ∀ q, φ q ≤ C := fun q => hyC _ _
  have hφ0 : ∀ q, φ q ≠ 0 := fun q => (lt_of_lt_of_le (pos_iff_ne_zero.2 hε) (hyε _ _)).ne'
  have hφt : ∀ q, φ q ≠ ⊤ := fun q => ne_top_of_le_ne_top hC (hφC q)
  have hφi : Measurable fun q => (φ q)⁻¹ := hφ.inv
  set I₁ := ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν)
  set I₃ := ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, (((φ p)⁻¹).toReal - 1) ∂(ennvolume.prod ν)
  set J := ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
    ((φ p).toReal - 1) ^ 2 / (φ p).toReal ∂(ennvolume.prod ν)
  have hI : I₃ + I₁ = J := by
    have h1 := integrableOn_toReal_sub_one (ν := ν) hφ hC hφC (seqTime 0 ω) ht
    have h3 := integrableOn_toReal_sub_one (ν := ν) hφi (ENNReal.inv_ne_top.2 hε)
      (fun q => ENNReal.inv_le_inv.2 (hyε _ _)) (seqTime 0 ω) ht
    refine Eq.trans (integral_add h3 h1).symm ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have ha : (φ p).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hφ0 p, hφt p⟩
    simp only [ENNReal.toReal_inv]
    field_simp
    ring
  change _ * ENNReal.ofReal (Real.exp (-I₃)) * ENNReal.ofReal (Real.exp J) *
    (_ * ENNReal.ofReal (Real.exp (-I₁))) = 1
  have hprod : (∏ k ∈ Finset.range n, (y k (mppHist seqTime seqMark k ω, ω (k + 1)))⁻¹) *
      ∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ENNReal.inv_mul_cancel ?_ ?_
    · exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hε) (hyε _ _)).ne'
    · exact ne_top_of_le_ne_top hC (hyC _ _)
  have hexp : ENNReal.ofReal (Real.exp (-I₃)) * ENNReal.ofReal (Real.exp J) *
      ENNReal.ofReal (Real.exp (-I₁)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add, ← hI]
    simp
  calc _ = ((∏ k ∈ Finset.range n, (y k (mppHist seqTime seqMark k ω, ω (k + 1)))⁻¹) *
        ∏ k ∈ Finset.range n, y k (mppHist seqTime seqMark k ω, ω (k + 1))) *
        (ENNReal.ofReal (Real.exp (-I₃)) * ENNReal.ofReal (Real.exp J) *
          ENNReal.ofReal (Real.exp (-I₁))) := by ring
    _ = 1 := by rw [hprod, hexp, one_mul]

/-- A pathwise bound `∫_{(T₀, ∞] × E} (φ - 1)² ≤ K < ∞` bounds the exponent of the square on
`(T₀, t] × E` by `K`. -/
theorem setIntegral_mppPredFactor_sub_one_sq_le (hy : ∀ n, Measurable (y n))
    {ω : ℕ → ℝ≥0∞ × E} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hω : ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤ K)
    (t : ℝ≥0∞) :
    ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((mppPredFactor y ω p).toReal - 1) ^ 2
      ∂(ennvolume.prod ν) ≤ K.toReal :=
  (setIntegral_toReal_sub_one_sq_le (measurable_mppPredFactor hy ω)
    (ne_top_of_le_ne_top hK hω) t).trans (ENNReal.toReal_mono hK hω)

/-- A pathwise bound `∫_{(T₀, ∞] × E} (φ - 1)² ≤ K < ∞` bounds the exponent of the inverse on
`(T₀, t] × E` by `K / ε`. -/
theorem setIntegral_mppPredFactor_sub_one_sq_div_le (hy : ∀ n, Measurable (y n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {ω : ℕ → ℝ≥0∞ × E} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hω : ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤ K)
    (t : ℝ≥0∞) :
    ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ, ((mppPredFactor y ω p).toReal - 1) ^ 2 /
      (mppPredFactor y ω p).toReal ∂(ennvolume.prod ν) ≤ K.toReal * ε.toReal⁻¹ :=
  (setIntegral_toReal_sub_one_sq_div_le (measurable_mppPredFactor hy ω) hε hC
    (fun _ => hyε _ _) (fun _ => hyC _ _) (ne_top_of_le_ne_top hK hω) t).trans
    (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hK hω) (inv_nonneg.2 ENNReal.toReal_nonneg))

end Pathwise

/-! ### Moments and equivalence on `𝓕_∞` -/

section Infinity

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀] {K : ℝ≥0∞}

/-- **Second moment bound for a random factor.** If `ε ≤ y ≤ C` and, almost surely,
`∫_{(T₀, ∞] × E} (φ - 1)² ds ν(dz) ≤ K < ∞` along the path (`φ = mppPredFactor y`), then
`E_P[L_t²] ≤ e^K` for every `t < ∞`. -/
theorem lintegral_poissonPredGirsanovDensityAt_sq_le (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) (hK : K ≠ ⊤)
    (hKω : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤ K)
    {t : ℝ≥0∞} (ht : t < ⊤) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ^ 2 ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≤
      ENNReal.ofReal (Real.exp K.toReal) := by
  calc ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ^ 2 ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)
      = ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun n p => y n p * y n p) t ω *
          ENNReal.ofReal (Real.exp (∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
            ((mppPredFactor y ω p).toReal - 1) ^ 2 ∂(ennvolume.prod ν)))
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) :=
        lintegral_congr fun ω => poissonPredGirsanovDensityAt_sq_eq hy hC hyC ht ω
    _ ≤ ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun n p => y n p * y n p) t ω *
          ENNReal.ofReal (Real.exp K.toReal) ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hKω] with ω hω
        gcongr
        exact setIntegral_mppPredFactor_sub_one_sq_le hy hK hω t
    _ = ENNReal.ofReal (Real.exp K.toReal) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_poissonPredGirsanovDensityAt (y := fun n p => y n p * y n p) z₀
            (fun n => (hy n).mul (hy n))
            (mul_ne_zero hε hε) (ENNReal.mul_ne_top hC hC)
            (fun n p => mul_le_mul' (hyε n p) (hyε n p))
            (fun n p => mul_le_mul' (hyC n p) (hyC n p)) ht, one_mul]

/-- **Inverse moment bound for a random factor.** Under the hypotheses of
`lintegral_poissonPredGirsanovDensityAt_sq_le`, `E_P[L_t⁻¹] ≤ e^{K / ε}` for every `t < ∞`. -/
theorem lintegral_inv_poissonPredGirsanovDensityAt_le (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) (hK : K ≠ ⊤)
    (hKω : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤ K)
    {t : ℝ≥0∞} (ht : t < ⊤) :
    ∫⁻ ω, (poissonPredGirsanovDensityAt ν y t ω)⁻¹ ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≤
      ENNReal.ofReal (Real.exp (K.toReal * ε.toReal⁻¹)) := by
  calc ∫⁻ ω, (poissonPredGirsanovDensityAt ν y t ω)⁻¹ ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)
      ≤ ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun n p => (y n p)⁻¹) t ω *
          ENNReal.ofReal (Real.exp (K.toReal * ε.toReal⁻¹))
          ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hKω, ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ht.ne] with ω hω hS
        rw [poissonPredGirsanovDensityAt_inv_eq hy hε hC hyε hyC ht hS]
        gcongr
        exact setIntegral_mppPredFactor_sub_one_sq_div_le hy hε hC hyε hyC hK hω t
    _ = ENNReal.ofReal (Real.exp (K.toReal * ε.toReal⁻¹)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_poissonPredGirsanovDensityAt (y := fun n p => (y n p)⁻¹) z₀
            (fun n => (hy n).inv)
            (ENNReal.inv_ne_zero.2 hC) (ENNReal.inv_ne_top.2 hε)
            (fun n p => ENNReal.inv_le_inv.2 (hyC n p))
            (fun n p => ENNReal.inv_le_inv.2 (hyε n p)) ht, one_mul]

/-- **Equivalence on `𝓕_∞` for the Poisson process with a random predictable factor, under a
uniform `L²` bound**. Let `P` be the Poisson process with
finite mark intensity `ν` and `Pʸ` its Girsanov transform with compensator `φ(t, z) dt ν(dz)`,
`φ = mppPredFactor y`, `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`). If, `P`-almost surely,
`∫_{(T₀, ∞] × E} (φ - 1)² ds ν(dz) ≤ K` for a deterministic `K < ∞`, then `Pʸ` and `P` are
equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. The proof bounds the second and inverse moments of the
finite-time likelihood (Jacod 1975, equation (14) and Theorem 5.1). This gives a sufficient
condition in the setting of Kabanov–Liptser–Shiryaev (1980, equation (155) and Theorem 20). -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_lintegral_sq_le
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (hK : K ≠ ⊤)
    (hKω : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤ K) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  have hle := iSup_le 𝒢.le
  have hG : ∀ n x, ∀ᵐ q ∂(poissonMPPKernel ν z₀ n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤ :=
    ae_poissonMPPKernel_lt_or_eq_top z₀
  have hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
      (y n)) μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω := fun _ =>
    ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy hε hC hyε hyC
      ENNReal.coe_lt_top
  obtain ⟨L, hL, hmart, hiff⟩ := exists_martingale_mppGirsanovDensityAt_uniformIntegrable_iff
    (G := poissonMPPKernel ν z₀) (y := y) (μ₀ := μ₀) hy hG hexpl
  have hL' : ∀ t : ℝ≥0, L t =ᵐ[P] poissonPredGirsanovDensityAt ν y t := fun t => by
    rw [← mppGirsanovDensityAt_poissonMPPKernel z₀ hy hε hC hyε hyC
      (ENNReal.coe_lt_top (r := t))]
    exact hL t
  have hUI : UniformIntegrable (fun t ω => (L t ω).toReal) 1 P := by
    refine uniformIntegrable_of_lintegral_enorm_sq_le (K := ENNReal.ofReal (Real.exp K.toReal))
      (fun t => (hmart.1 t).mono (𝒢.le t)) ENNReal.ofReal_ne_top fun t => ?_
    calc ∫⁻ ω, ‖(L t ω).toReal‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, L t ω ^ 2 ∂P := by
          refine lintegral_mono fun ω => ?_
          gcongr
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      _ = ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ^ 2 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hL' t] with ω h
          rw [h]
      _ ≤ _ := lintegral_poissonPredGirsanovDensityAt_sq_le z₀ hy hε hC hyε hyC hK hKω
          ENNReal.coe_lt_top
  refine ⟨hiff.1 hUI, ?_⟩
  have heq := trim_mppLaw_girsanovKernel_iSup_eq_withDensity_limitProcess hy hG hexpl
    (fun t => hmart.1 t) hL hUI
  set M : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ := fun n ω => (L n ω).toReal with hM
  set M' := (natFiltration 𝒢).limitProcess M P with hM'
  have hmartN : Martingale M (natFiltration 𝒢) P :=
    ⟨fun n => hmart.1 n, fun i j hij => hmart.2 i j (Nat.cast_le.2 hij)⟩
  have hbdd : ⨆ n, eLpNorm (M n) 1 P < ⊤ :=
    (iSup_comp_le (fun t => eLpNorm ((fun t ω => (L t ω).toReal) t) 1 P) _).trans_lt
      hUI.iSup_eLpNorm_lt
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (M' ω)) :=
    hmartN.submartingale.ae_tendsto_limitProcess hbdd
  have hinv : ∀ n : ℕ, ∫⁻ ω, (ENNReal.ofReal (M n ω))⁻¹ ∂P ≤
      ENNReal.ofReal (Real.exp (K.toReal * ε.toReal⁻¹)) := fun n => by
    calc ∫⁻ ω, (ENNReal.ofReal (M n ω))⁻¹ ∂P
        = ∫⁻ ω, (poissonPredGirsanovDensityAt ν y (n : ℝ≥0) ω)⁻¹ ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hL' n] with ω h
          change (ENNReal.ofReal (L n ω).toReal)⁻¹ = _
          rw [h, ENNReal.ofReal_toReal (poissonPredGirsanovDensityAt_ne_top_of_le hC hyC _ _)]
      _ ≤ _ := lintegral_inv_poissonPredGirsanovDensityAt_le z₀ hy hε hC hyε hyC hK hKω
          ENNReal.coe_lt_top
  have hmeas : ∀ n, Measurable fun ω => (ENNReal.ofReal (M n ω))⁻¹ := fun n =>
    ((hmart.1 n).mono (𝒢.le n)).measurable.ennreal_ofReal.inv
  have hliminf : ∫⁻ ω, liminf (fun n => (ENNReal.ofReal (M n ω))⁻¹) atTop ∂P ≠ ⊤ :=
    ((lintegral_liminf_le hmeas).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall hinv))).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hpos : ∀ᵐ ω ∂P, 0 < M' ω := by
    filter_upwards [hconv, ae_lt_top (Measurable.liminf hmeas) hliminf] with ω h1 h2
    have h0 : 0 ≤ M' ω := ge_of_tendsto' h1 fun n => ENNReal.toReal_nonneg
    refine lt_of_le_of_ne h0 fun h => ?_
    rw [← h] at h1
    have h3 : Tendsto (fun n => (ENNReal.ofReal (M n ω))⁻¹) atTop (𝓝 ⊤) := by
      have := (tendsto_inv_iff (G := ℝ≥0∞)).2 (ENNReal.tendsto_ofReal h1)
      simpa using this
    rw [h3.liminf_eq] at h2
    exact lt_irrefl _ h2
  rw [heq]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [trim_measurableSet_eq _ hs, withDensity_apply _ (hle s hs)] at h0
  rw [trim_measurableSet_eq _ hs]
  have h1 : ∀ᵐ ω ∂(P.restrict s), ENNReal.ofReal (M' ω) = 0 :=
    (lintegral_eq_zero_iff Filtration.stronglyMeasurable_limit_process'.measurable.ennreal_ofReal).1
      h0
  have h2 : ∀ᵐ ω ∂(P.restrict s), False := by
    filter_upwards [h1, ae_restrict_of_ae hpos] with ω h h'
    exact (ENNReal.ofReal_eq_zero.1 h).not_gt h'
  have h3 := ae_iff.1 h2
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h3
  exact h3

omit [IsFiniteMeasure ν] [MeasurableSingletonClass E] in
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

/-- **Equivalence on `𝓕_∞` for the Poisson process with a random predictable factor, under a
uniform Hellinger bound**. Let `P` be the Poisson process
with finite mark intensity `ν` and `Pʸ` its Girsanov transform with compensator
`φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`, `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`). If, `P`-almost
surely, the Hellinger integral `∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` is at most a deterministic
`K < ∞`, then `Pʸ` and `P` are equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. The proof reduces the
bound to the uniform `L²` case. For the general Hellinger criterion, see
Kabanov–Liptser–Shiryaev (1980, equation (155) and Theorem 20). -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_hellinger_le
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (hK : K ≠ ⊤)
    (hKω : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
      ENNReal.ofReal ((√(mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤ K) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  refine trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_lintegral_sq_le z₀
    hy hε hC hyε hyC (K := ENNReal.ofReal ((√C.toReal + 1) ^ 2) * K)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) ?_
  filter_upwards [hKω] with ω hω
  exact (setLIntegral_sq_le_of_hellinger (measurable_mppPredFactor hy ω) (fun _ => hyC _ _) hC
    _).trans (mul_le_mul_right hω _)

end Infinity

end ProbabilityTheory.MarkedPointProcess
