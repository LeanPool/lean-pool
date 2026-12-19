/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHellingerRandom
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovConstruction

/-!
# Random factors equal to one after a deterministic time

Let `P` be the Poisson process with finite mark intensity `ν` on the canonical space and `y` a
bounded random predictable factor, `ε ≤ yₙ ≤ C` (`0 < ε`, `C < ∞`), which equals `1` after a
deterministic time `a < ∞`: `yₙ(Yₙ, t, z) = 1` for `t ≥ a`, for instance a factor defined by time
cases with random pieces whose last piece is `1`. Then the path integral
`∫_{(T₀, ∞] × E} (φ - 1)² ds ν(dz)` is bounded by the deterministic constant `(C + 1)² a ν(E)`, so
`MarkedPointProcessHellingerRandom` gives `Pʸ ~ P` on `𝓕_∞`. For a Girsanov change of marks `γ_φ`
with a left inverse (in particular the constructed `γ_φ = r⁻¹ ∘ γ^ρ_φ` on real marks), the dual
factor `φ† = 1 / φ(γ*_φ)` inherits the bounds and the value `1` after `a`, so the law `Γ_# P` of the
process with changed marks is equivalent to `P` on `𝓕_∞`.

This extends `trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent` (deterministic
factor) to random predictable factors.

## Main results

* `setLIntegral_mppPredFactor_sub_one_sq_le_of_eq_one`: the deterministic bound
  `(C + 1)² a ν(E)` on the path `L²` integral.
* `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_eq_one_of_le`: `Pʸ ~ P` on
  `𝓕_∞` for a random factor equal to `1` after `a`.
* `IsMPPGirsanovMarkChange.trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent`:
  `Γ_# P ~ P` on `𝓕_∞` for a Girsanov change of marks with a left inverse.
* `trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_quantile_equivalent`: **equivalence
  on `𝓕_∞`** for the constructed change of marks `γ_φ` on real marks.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C a : ℝ≥0∞}

/-- **The path `L²` integral of a factor equal to `1` after `a`**: if `y ≤ C` and
`yₙ(Yₙ, t, z) = 1` for `t ≥ a`, then for every path and every set `S`,
`∫_S (φ - 1)² ds ν(dz) ≤ (C + 1)² a ν(E)`, `φ = mppPredFactor y`. -/
theorem setLIntegral_mppPredFactor_sub_one_sq_le_of_eq_one [SFinite ν] (hC : C ≠ ⊤)
    (hyC : ∀ n p, y n p ≤ C) (hya : ∀ n x (q : ℝ≥0∞ × E), a ≤ q.1 → y n (x, q) = 1)
    (ω : ℕ → ℝ≥0∞ × E) (S : Set (ℝ≥0∞ × E)) :
    ∫⁻ q in S, ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) ≤
      ENNReal.ofReal ((C.toReal + 1) ^ 2) * (a * ν univ) := by
  set c := ENNReal.ofReal ((C.toReal + 1) ^ 2)
  have hle : ∀ q, ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ≤
      (Iio a ×ˢ (univ : Set E)).indicator (fun _ => c) q := by
    intro q
    by_cases hq : q.1 < a
    · rw [indicator_of_mem (show q ∈ Iio a ×ˢ (univ : Set E) from ⟨hq, mem_univ _⟩)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := norm_toReal_sub_one_le hC (hyC _ (mppHist seqTime seqMark
        (mppIndex seqTime ω q.1) ω, q))
      rw [Real.norm_eq_abs] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    · have h1 : mppPredFactor y ω q = 1 := hya _ _ q (not_lt.1 hq)
      rw [h1, ENNReal.toReal_one, sub_self, sq, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  calc ∫⁻ q in S, ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν)
      ≤ ∫⁻ q, ENNReal.ofReal (((mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν) :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ q, (Iio a ×ˢ (univ : Set E)).indicator (fun _ => c) q ∂(ennvolume.prod ν) :=
        lintegral_mono hle
    _ = c * (a * ν univ) := by
        rw [lintegral_indicator_const (measurableSet_Iio.prod MeasurableSet.univ),
          Measure.prod_prod, ennvolume_Iio]

/-- **`Pʸ ~ P` on `𝓕_∞` for a random factor equal to `1` after a deterministic time.** Let `P`
be the Poisson process with finite mark intensity `ν` and `y` a random predictable factor with
`ε ≤ y ≤ C` (`0 < ε`, `C < ∞`) and `yₙ(Yₙ, t, z) = 1` for `t ≥ a`, `a < ∞`. Then `Pʸ` and `P`
are equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_eq_one_of_le
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (ha : a ≠ ⊤)
    (hya : ∀ n x (q : ℝ≥0∞ × E), a ≤ q.1 → y n (x, q) = 1)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) :=
  trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_lintegral_sq_le z₀ hy hε hC
    hyε hyC (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ha (measure_ne_top ν univ)))
    (ae_of_all _ fun ω => setLIntegral_mppPredFactor_sub_one_sq_le_of_eq_one hC hyC hya ω _)

/-- **Equivalence on `𝓕_∞` for a Girsanov change of marks with a piecewise random factor.** Let `P`
be the Poisson process with finite mark intensity `ν`, `φ` a random predictable factor with
`ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`) and `φₙ(y, t, z) = 1` for `t ≥ a`, `a < ∞`, and `g` a Girsanov
change of marks for `φ` with a measurable left inverse `g*`, keeping the mark `z₀` at `t = ∞`.
Then the law `Γ_# P` of the process with changed marks and `P` are equivalent on
`𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem IsMPPGirsanovMarkChange.trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent
    [IsFiniteMeasure ν] [MeasurableSingletonClass E]
    {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
    {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
    (h : IsMPPGirsanovMarkChange ν φ g) (z₀ : E) (hφ : ∀ n, Measurable (φ n)) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hφε : ∀ n x, ε ≤ φ n x) (hφC : ∀ n x, φ n x ≤ C) (ha : a ≠ ⊤)
    (hφa : ∀ n x (q : ℝ≥0∞ × E), a ≤ q.1 → φ n (x, q) = 1)
    (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g)).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  have hφ0 : ∀ n x, φ n x ≠ 0 := fun n x => (lt_of_lt_of_le (pos_iff_ne_zero.2 hε) (hφε n x)).ne'
  have hφt : ∀ n x, φ n x ≠ ⊤ := fun n x => ne_top_of_le_ne_top hC (hφC n x)
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
    (measurable_mppGirsanovDagger hφ hginv n)
    fun y' => girsanovAdmissible_poissonNextKernel_of_eq_map z₀
      (measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)) (fun _ => rfl)
      (h.map_eq_withDensity_dagger hφ hφ0 hφt hg hginv hleft n y')
  rw [h.map_markChangePath_mppLaw_poissonMPPKernel z₀ hφ hφ0 hφt hg hginv hleft hgtop]
  exact trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_eq_one_of_le z₀
    (measurable_mppGirsanovDagger hφ hginv) (ENNReal.inv_ne_zero.2 hC)
    (ENNReal.inv_ne_top.2 hε) (fun n x => ENNReal.inv_le_inv.2 (hφC _ _))
    (fun n x => ENNReal.inv_le_inv.2 (hφε _ _)) ha
    (fun n x q hq => by
      change (φ n (markChangeHistInv ginv n x, (q.1, ginv n (markChangeHistInv ginv n x, q))))⁻¹ = 1
      rw [hφa n _ (q.1, ginv n (markChangeHistInv ginv n x, q)) hq, inv_one])

/-- **Equivalence on `𝓕_∞` for the constructed change of marks** `γ_φ = r⁻¹ ∘ γ^ρ_φ`. Let `P`
be the Poisson process with finite atomless mark intensity `ν` on `ℝ` whose cumulative
distribution function is strictly increasing, and `φ` a random predictable factor with
`ε ≤ φ ≤ C` (`0 < ε`, `C < ∞`), the mass condition `∫ φₙ(y, t, z) ν(dz) = ν(ℝ)` and
`φₙ(y, t, z) = 1` for `t ≥ a`, `a < ∞` (a factor defined by time cases with random pieces, the
last one `1`). Then the law `Γ_# P` of the process with marks changed by `γ_φ` and `P` are
equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_quantile_equivalent
    {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × ℝ) × (ℝ≥0∞ × ℝ) → ℝ≥0∞} (z₀ : ℝ)
    (hφ : ∀ n, Measurable (φ n)) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ n x, ε ≤ φ n x)
    (hφC : ∀ n x, φ n x ≤ C) (ha : a ≠ ⊤)
    (hφa : ∀ n x (q : ℝ≥0∞ × ℝ), a ≤ q.1 → φ n (x, q) = 1) (hν : ν ≠ 0)
    (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν)))
    (hmass : ∀ n y t, ∫⁻ z, φ n (y, (t, z)) ∂ν = ν univ) {μ₀ : Measure (ℝ≥0∞ × ℝ)}
    [IsProbabilityMeasure μ₀] :
    ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath (mppQuantileMarkMap ν φ))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := ℝ)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := ℝ)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := ℝ)) measurable_seqMark).le) ≪
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath (mppQuantileMarkMap ν φ))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := ℝ)) measurable_seqMark).le) :=
  (isMPPGirsanovMarkChange_mppQuantileMarkMap hφ fun n y t _ => hmass n y t)
    |>.trim_iSup_map_markChangePath_mppLaw_poissonMPPKernel_equivalent z₀ hφ hε hC hφε hφC ha
      hφa (measurable_mppQuantileMarkMap hφ) (measurable_mppQuantileMarkMapInv hφ hν hmono hmass)
      (mppQuantileMarkMapInv_mppQuantileMarkMap hφ hν hmono hmass
        fun n x => (lt_of_lt_of_le (pos_iff_ne_zero.2 hε) (hφε n x)).ne')
      (fun n y => mppMarkMapOf_top _ n y z₀)

end ProbabilityTheory.MarkedPointProcess
