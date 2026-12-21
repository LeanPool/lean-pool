/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovEntropy
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovConverse
public import LeanPool.StochasticAnalysisToolkit.DonskerVaradhan
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Variational representation of the entropy with random predictable factors

Let `P = mppLaw (poissonMPPKernel ν z₀) δ_{x₀}` be the Poisson process with finite mark
intensity `ν` on the canonical space `ℕ → [0, ∞] × E`, and `Pʸ` the law with compensator
`φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`, for a random predictable factor `y`.
`MarkedPointProcessGirsanovEntropy` proves the entropy formula
`H(Pʸ | P) = Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]` for `ε ≤ y ≤ C` and the upper bound
`E_{Pʸ}[f] - H(Pʸ | P) ≤ log E_P[e^f]`. This file proves the equality case, a variational
formula of Donsker–Varadhan type for marked point processes, with random predictable
factors acting through a change of the compensator (a Girsanov transform), not through a change
of marks:

`log E_P[e^f] = max_y (E_{Pʸ}[f] - Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)])`

for bounded measurable `f`, the maximum being over the measurable predictable factors
`ε ≤ y ≤ C`, `0 < ε`, `C < ∞`, of finite entropy. With changes of marks the formula is false
when `ν` is finite (`integral_comp_markChange_sub_lt_log_integral_exp`); with Girsanov
transforms it holds, and the maximum is attained.

**Proof.** By Donsker–Varadhan the maximiser is the tilted law `Q = e^f P / E_P[e^f]`. Since
`|f| ≤ B`, `Q ≤ e^{2B} P` and `P ≤ e^{2B} Q`. A law comparable to `P` in this sense is itself a
Girsanov transform of `P` with a bounded factor (`exists_mem_Icc_eq_mppLaw_girsanovKernel`): the
conditional laws `Kₙ(h)` of the next point under `Q` and `Gₙ(h)` under `P` satisfy
`c⁻² Gₙ(h) ≤ Kₙ(h) ≤ c² Gₙ(h)` for almost every history `h`
(`ae_kernel_rnDeriv_mem_Icc_of_compProd_le_smul`), so their hazard ratio
`(dKₙ(h)/dGₙ(h))(t, z) Gₙ(h)([t, ∞] × E) / Kₙ(h)([t, ∞] × E)` lies in `[c⁻⁴, c⁴]` almost
everywhere (`ae_hazardRnDeriv_mem_Icc`). Clipping it to `[c⁻⁴, c⁴]` changes it on a null set only,
which does not change the Girsanov kernel (`girsanovKernel_apply_congr_ae`). Then
`Q = Pʸ` with `c⁻⁴ ≤ y ≤ c⁴`, the entropy formula applies to `y`, and
`E_Q[f] - H(Q | P) = log E_P[e^f]`.

## Main results

* `ae_rnDeriv_mem_Icc_of_le_smul`: `A ≤ c B` and `B ≤ c A` give `c⁻¹ ≤ dA/dB ≤ c` a.e.
* `ae_kernel_rnDeriv_mem_Icc_of_compProd_le_smul`: the same for kernels, from bounds on the
  composition products `μ ⊗ κ` and `μ ⊗ η`.
* `ae_hazardRnDeriv_mem_Icc`: bounds on the hazard ratio of two comparable laws.
* `girsanovKernel_apply_congr_ae`: the Girsanov kernel does not see null changes of the factor.
* `GirsanovAdmissible.of_mem_Icc`: a factor bounded above and away from `0` is admissible.
* `exists_mem_Icc_eq_mppLaw_girsanovKernel`: **a law `Q` with `c⁻¹ P ≤ Q ≤ c P` and the same
  initial law is a Girsanov transform `Pʸ` with a factor `c⁻⁴ ≤ y ≤ c⁴`** (for any marked point
  process law `P` whose hazard measures have no atoms in time).
* `tilted_le_smul_and_le_smul_tilted`: `e^{-2B} P ≤ e^f P / E_P[e^f] ≤ e^{2B} P` for `|f| ≤ B`.
* `exists_integral_sub_lintegral_klFun_eq_log_integral_exp`: the tilted law is `Pʸ` for a
  bounded factor `y` of finite entropy, at which the variational formula is an equality.
* `isGreatest_integral_sub_lintegral_klFun`: **the variational formula, Girsanov form, with
  random predictable factors**: `log E_P[e^f]` is the greatest value of
  `E_{Pʸ}[f] - Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`.

Not done here: unbounded `f`, whose tilted law has an unbounded
density, so that its factor need not be bounded and the entropy formula, proved for bounded
factors, does not apply directly (see `MarkedPointProcessEntropyVariationalGeneral`); the form of
the formula with changes of points `Γ_φ` and the dual factor `φ†`, which is false for finite `ν`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§5: the converse of Girsanov's theorem).
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907.
* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, I*, Comm. Pure Appl. Math. 28 (1975), 1–47,
  doi:10.1002/cpa.3160280102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Two-sided bounds on Radon–Nikodym derivatives -/

section Bounds

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- If `A ≤ c • B` and `B ≤ c • A` for finite measures and `0 < c < ∞`, then
`c⁻¹ ≤ dA/dB ≤ c` almost everywhere. -/
theorem ae_rnDeriv_mem_Icc_of_le_smul {A B : Measure α} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (hAB : A ≤ c • B) (hBA : B ≤ c • A) :
    ∀ᵐ p ∂B, c⁻¹ ≤ A.rnDeriv B p ∧ A.rnDeriv B p ≤ c := by
  have hac : A ≪ B := fun s hs => by
    have := Measure.le_iff'.1 hAB s
    rw [smul_apply, hs, smul_eq_mul, mul_zero] at this
    exact le_antisymm this zero_le
  have hup : A.rnDeriv B ≤ᵐ[B] fun _ => c :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv A B)
      fun s _ _ => by
        rw [setLIntegral_const]
        exact (Measure.setLIntegral_rnDeriv_le s).trans (by
          simpa only [smul_apply, smul_eq_mul] using Measure.le_iff'.1 hAB s)
  have hlow : (fun _ => c⁻¹) ≤ᵐ[B] A.rnDeriv B :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s _ _ => by
      rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hac s]
      calc c⁻¹ * B s ≤ c⁻¹ * (c * A s) := by
            gcongr
            simpa only [smul_apply, smul_eq_mul] using Measure.le_iff'.1 hBA s
        _ = A s := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
  filter_upwards [hup, hlow] with p h1 h2
  exact ⟨h2, h1⟩

/-- The composition product is monotone in the measure. -/
theorem compProd_mono_left {μ μ' : Measure α} (κ : Kernel α β) [IsSFiniteKernel κ] [SFinite μ]
    [SFinite μ'] (h : μ ≤ μ') : μ ⊗ₘ κ ≤ μ' ⊗ₘ κ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
  exact lintegral_mono' h le_rfl

/-- **Two-sided bounds on the kernels from bounds on the composition products.** If
`μ ⊗ κ ≤ c • (μ ⊗ η)` and `μ ⊗ η ≤ c • (μ ⊗ κ)` with `0 < c < ∞`, then for `μ`-almost every `a`,
`κ(a) ≪ η(a)`, `c⁻¹ ≤ dκ(a)/dη(a) ≤ c` `η(a)`-almost everywhere, and
`c⁻¹ η(a) ≤ κ(a) ≤ c η(a)`. -/
theorem ae_kernel_rnDeriv_mem_Icc_of_compProd_le_smul
    [MeasurableSpace.CountableOrCountablyGenerated α β] {μ : Measure α} [IsFiniteMeasure μ]
    {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) (h1 : μ ⊗ₘ κ ≤ c • (μ ⊗ₘ η)) (h2 : μ ⊗ₘ η ≤ c • (μ ⊗ₘ κ)) :
    ∀ᵐ a ∂μ, κ a ≪ η a ∧ (∀ᵐ b ∂η a, c⁻¹ ≤ κ.rnDeriv η a b ∧ κ.rnDeriv η a b ≤ c) ∧
      ∀ s, MeasurableSet s → c⁻¹ * η a s ≤ κ a s ∧ κ a s ≤ c * η a s := by
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η := fun s hs => by
    have := Measure.le_iff'.1 h1 s
    rw [smul_apply, hs, smul_eq_mul, mul_zero] at this
    exact le_antisymm this zero_le
  have hb : ∀ᵐ p ∂(μ ⊗ₘ η), c⁻¹ ≤ κ.rnDeriv η p.1 p.2 ∧ κ.rnDeriv η p.1 p.2 ≤ c := by
    filter_upwards [ae_rnDeriv_mem_Icc_of_le_smul hc0 hc h1 h2,
      rnDeriv_measure_compProd_right μ κ η] with p hp hq
    rwa [hq] at hp
  filter_upwards [hac.kernel_of_compProd, Measure.ae_ae_of_ae_compProd hb] with a ha hba
  refine ⟨ha, hba, fun s hs => ?_⟩
  rw [← Kernel.setLIntegral_rnDeriv ha hs, ← setLIntegral_const, ← setLIntegral_const]
  exact ⟨setLIntegral_mono_ae (Kernel.measurable_rnDeriv_right κ η a).aemeasurable
      (hba.mono fun b hb _ => hb.1),
    setLIntegral_mono_ae measurable_const.aemeasurable (hba.mono fun b hb _ => hb.2)⟩

end Bounds

/-! ### Bounds on the hazard ratio, and changing a factor on a null set -/

section Hazard

variable {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]

/-- **The hazard ratio of two comparable laws is bounded.** If `c⁻¹ ≤ dκ'(x)/dκ(x) ≤ c`
`κ(x)`-almost everywhere and `c⁻¹ κ(x) ≤ κ'(x) ≤ c κ(x)`, then the hazard Radon–Nikodym derivative
`y(x, t, z) = (dκ'(x)/dκ(x))(t, z) κ(x)([t, ∞] × E) / κ'(x)([t, ∞] × E)` lies in
`[c⁻², c²]` for `κ(x)`-almost every `(t, z)`. -/
theorem ae_hazardRnDeriv_mem_Icc [MeasurableSpace.CountableOrCountablyGenerated H (ℝ≥0∞ × E)]
    (κ' κ : Kernel H (ℝ≥0∞ × E)) [IsFiniteKernel κ'] {x : H} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (hρ : ∀ᵐ q ∂κ x, c⁻¹ ≤ κ'.rnDeriv κ x q ∧ κ'.rnDeriv κ x q ≤ c)
    (hS : ∀ s, MeasurableSet s → c⁻¹ * κ x s ≤ κ' x s ∧ κ' x s ≤ c * κ x s) :
    ∀ᵐ q ∂κ x, (c ^ 2)⁻¹ ≤ hazardRnDeriv κ' κ (x, q) ∧ hazardRnDeriv κ' κ (x, q) ≤ c ^ 2 := by
  filter_upwards [hρ, ae_markedSurvival_ne_zero (κ x)] with q hq hg
  obtain ⟨hk1, hk2⟩ := hS _ (measurableSet_Ici.prod (MeasurableSet.univ : MeasurableSet
    (univ : Set E)))
  set g := κ x (Ici q.1 ×ˢ univ)
  set k := κ' x (Ici q.1 ×ˢ univ)
  set r := κ'.rnDeriv κ x q
  have hk0 : k ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hc) hg) hk1).ne'
  have hkt : k ≠ ⊤ := measure_ne_top _ _
  have hcc : c ^ 2 * c⁻¹ = c := by
    rw [pow_two, mul_assoc, ENNReal.mul_inv_cancel hc0 hc, mul_one]
  have hcc' : (c ^ 2)⁻¹ * c = c⁻¹ := by
    rw [ENNReal.inv_pow, pow_two, mul_assoc, ENNReal.inv_mul_cancel hc0 hc, mul_one]
  simp only [hazardRnDeriv]
  refine ⟨(ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt)).2 ?_,
    ENNReal.div_le_of_le_mul ?_⟩
  · calc (c ^ 2)⁻¹ * k ≤ (c ^ 2)⁻¹ * (c * g) := by gcongr
      _ = c⁻¹ * g := by rw [← mul_assoc, hcc']
      _ ≤ r * g := by gcongr; exact hq.1
  · calc r * g ≤ c * g := by gcongr; exact hq.2
      _ = c ^ 2 * (c⁻¹ * g) := by rw [← mul_assoc, hcc]
      _ ≤ c ^ 2 * k := by gcongr

/-- The Girsanov kernel at `x` only depends on the factor `y(x, ·)` up to `κ(x)`-null sets. -/
theorem girsanovKernel_apply_congr_ae (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {y y' : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : Measurable y) (hy' : Measurable y') {x : H}
    (h : ∀ᵐ q ∂κ x, y (x, q) = y' (x, q)) : girsanovKernel κ y x = girsanovKernel κ y' x := by
  rw [girsanovKernel_apply κ hy, girsanovKernel_apply κ hy']
  have hL : (markedHazard (κ x)).withDensity (fun q => y (x, q)) =
      (markedHazard (κ x)).withDensity (fun q => y' (x, q)) :=
    withDensity_congr_ae ((withDensity_absolutelyContinuous (κ x)
      (markedHazardDensity (κ x))).ae_le h)
  refine withDensity_congr_ae ?_
  filter_upwards [h] with q hq
  simp only [markedGirsanovDensity, hL, hq]

/-- A factor `ε ≤ y ≤ C` with `0 < ε`, `C < ∞` is admissible for a probability law `G` on
`[0, ∞] × E` whose hazard measure has no atoms in time and which puts the mark `z₀` at
`t = ∞`. -/
theorem GirsanovAdmissible.of_mem_Icc {G : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure G]
    {y : ℝ≥0∞ × E → ℝ≥0∞} {z₀ : E} (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0)
    (hz : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀) {ε C : ℝ≥0∞} (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hyε : ∀ q, ε ≤ y q) (hyC : ∀ q, y q ≤ C) : GirsanovAdmissible G y z₀ := by
  refine GirsanovAdmissible.of_le hL hC hyC (fun h0 => ?_) hz
  have h := markedSurvival_eq_expNeg hL ⊤
  rw [Ici_top, h0] at h
  have hT : markedHazard G (Iio ⊤ ×ˢ univ) = ⊤ :=
    hazardSurvival_eq_zero_iff.1 (by rw [hazardSurvival]; exact h.symm)
  have hm : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  rw [withDensity_apply _ hm, eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ε * markedHazard G (Iio ⊤ ×ˢ univ) := by rw [hT, ENNReal.mul_top hε]
    _ = ∫⁻ _ in Iio ⊤ ×ˢ univ, ε ∂markedHazard G := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in Iio ⊤ ×ˢ univ, y q ∂markedHazard G := lintegral_mono fun q => hyε q

end Hazard

/-! ### A law with a bounded density is a Girsanov transform with a bounded factor -/

section Representation

variable {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}

/-- Scaling by a constant is monotone on measures. -/
theorem smul_le_smul_of_le {Ω : Type*} [MeasurableSpace Ω] {μ μ' : Measure Ω} (c : ℝ≥0∞)
    (h : μ ≤ μ') : c • μ ≤ c • μ' :=
  Measure.le_iff'.2 fun s => by
    simp only [smul_apply, smul_eq_mul]
    gcongr

/-- `M ≤ c • M'` passes to image measures. -/
theorem map_le_smul_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {M M' : Measure Ω}
    {c : ℝ≥0∞} (h : M ≤ c • M') {g : Ω → β} (hg : Measurable g) : M.map g ≤ c • M'.map g := by
  rw [← Measure.map_smul c hg.aemeasurable]
  exact Measure.map_mono h hg

/-- **A law with a density bounded above and below is a Girsanov transform with a bounded
factor**. Let `P = mppLaw G μ₀`, with the
hazard measures of the `Gₙ(h)` without atoms in time and `Gₙ(h)` putting the mark `z₀` at
`t = ∞`. If a probability `Q` with the same initial law satisfies `Q ≤ c P` and `P ≤ c Q` for
some `0 < c < ∞`, then `Q = Pʸ` for a measurable predictable factor `c⁻⁴ ≤ y ≤ c⁴`.

The factor is the hazard ratio of the conditional laws of the next point (Jacod 1975, §5),
clipped to `[c⁻⁴, c⁴]`: the bounds hold almost surely, since the conditional laws of `Q` and `P`
are comparable within the factor `c²`, so the clipping only changes the factor on a null set. -/
theorem exists_mem_Icc_eq_mppLaw_girsanovKernel [StandardBorelSpace E] [Nonempty E]
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {z₀ : E}
    (hL : ∀ n x t, markedHazard (G n x) ({t} ×ˢ univ) = 0)
    (hz : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀)
    {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hQP : Q ≤ c • mppLaw G μ₀) (hPQ : mppLaw G μ₀ ≤ c • Q) (h0 : Q.map (fun ω => ω 0) = μ₀) :
    ∃ y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞, (∀ n, Measurable (y n)) ∧
      (∀ n p, (c ^ 4)⁻¹ ≤ y n p) ∧ (∀ n p, y n p ≤ c ^ 4) ∧
      ∃ _ : ∀ n, IsMarkovKernel (girsanovKernel (G n) (y n)),
        Q = mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ := by
  set P := mppLaw G μ₀ with hPdef
  have hc1 : 1 ≤ c := by
    have := Measure.le_iff'.1 hQP univ
    rwa [smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one] at this
  have hc0 : c ≠ 0 := (lt_of_lt_of_le zero_lt_one hc1).ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc0
  have hc2' : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hc
  have hc4 : (c ^ 2) ^ 2 = c ^ 4 := by rw [← pow_mul]
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  set K := fun n => condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) Q
    with hKdef
  have hB : ∀ n, ∀ᵐ h ∂(Q.map (mppHist seqTime seqMark n)), K n h ≪ G n h ∧
      ∀ᵐ q ∂G n h, (c ^ 4)⁻¹ ≤ hazardRnDeriv (K n) (G n) (h, q) ∧
        hazardRnDeriv (K n) (G n) (h, q) ≤ c ^ 4 := by
    intro n
    have hpair := (hY n).prodMk (hW n)
    have hA : Q.map (mppHist seqTime seqMark n) ⊗ₘ K n =
        Q.map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) :=
      compProd_map_condDistrib (hY n).aemeasurable (hW n).aemeasurable
    have hPp : P.map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) =
        P.map (mppHist seqTime seqMark n) ⊗ₘ G n := map_mppHist_mppNext_mppLaw n
    have h1 : Q.map (mppHist seqTime seqMark n) ⊗ₘ K n ≤
        c ^ 2 • (Q.map (mppHist seqTime seqMark n) ⊗ₘ G n) := by
      rw [hA]
      calc _ ≤ c • P.map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) :=
            map_le_smul_map hQP hpair
        _ = c • (P.map (mppHist seqTime seqMark n) ⊗ₘ G n) := by rw [hPp]
        _ ≤ c • ((c • Q.map (mppHist seqTime seqMark n)) ⊗ₘ G n) :=
            smul_le_smul_of_le c (compProd_mono_left _ (map_le_smul_map hPQ (hY n)))
        _ = _ := by rw [Measure.compProd_smul_left, smul_smul, pow_two]
    have h2 : Q.map (mppHist seqTime seqMark n) ⊗ₘ G n ≤
        c ^ 2 • (Q.map (mppHist seqTime seqMark n) ⊗ₘ K n) := by
      rw [hA]
      calc _ ≤ (c • P.map (mppHist seqTime seqMark n)) ⊗ₘ G n :=
            compProd_mono_left _ (map_le_smul_map hQP (hY n))
        _ = c • P.map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) := by
            rw [Measure.compProd_smul_left, hPp]
        _ ≤ c • (c • Q.map (fun ω =>
              (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω))) :=
            smul_le_smul_of_le c (map_le_smul_map hPQ hpair)
        _ = _ := by rw [smul_smul, pow_two]
    filter_upwards [ae_kernel_rnDeriv_mem_Icc_of_compProd_le_smul hc2 hc2' h1 h2] with h hh
    refine ⟨hh.1, ?_⟩
    rw [← hc4]
    exact ae_hazardRnDeriv_mem_Icc (K n) (G n) hc2 hc2' hh.2.1 hh.2.2
  have hc4' : (c ^ 4)⁻¹ ≤ c ^ 4 :=
    (ENNReal.inv_le_one.2 (one_le_pow₀ hc1)).trans (one_le_pow₀ hc1)
  set y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
    fun n p => max (c ^ 4)⁻¹ (min (hazardRnDeriv (K n) (G n) p) (c ^ 4)) with hydef
  have hy : ∀ n, Measurable (y n) := fun n =>
    measurable_const.max ((measurable_hazardRnDeriv (K n) (G n)).min measurable_const)
  have hyl : ∀ n p, (c ^ 4)⁻¹ ≤ y n p := fun n p => le_max_left _ _
  have hyu : ∀ n p, y n p ≤ c ^ 4 := fun n p => max_le hc4' (min_le_right _ _)
  have hM : ∀ n, IsMarkovKernel (girsanovKernel (G n) (y n)) := fun n =>
    isMarkovKernel_girsanovKernel (G n) (hy n) fun x =>
      GirsanovAdmissible.of_mem_Icc (hL n x) (hz n x)
        (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top hc)) (ENNReal.pow_ne_top hc)
        (fun q => hyl n (x, q)) (fun q => hyu n (x, q))
  refine ⟨y, hy, hyl, hyu, hM, eq_mppLaw_iff.2 ⟨h0, fun n => ?_⟩⟩
  filter_upwards [hB n] with h hh
  rw [← girsanovKernel_hazardRnDeriv_apply (K n) (G n) (hL n h) hh.1 (hz n h)]
  refine girsanovKernel_apply_congr_ae (G n) (measurable_hazardRnDeriv _ _) (hy n)
    (hh.2.mono fun q hq => ?_)
  simp only [hydef, min_eq_left hq.2, max_eq_right hq.1]

end Representation

/-! ### The tilted law of a bounded function -/

section Tilted

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a bounded measurable `f`, `|f| ≤ B`, the tilted law `P^f = e^f P / E_P[e^f]` and `P` are
comparable within the factor `e^{2B}`: `P^f ≤ e^{2B} P` and `P ≤ e^{2B} P^f`. -/
theorem tilted_le_smul_and_le_smul_tilted (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ ω, |f ω| ≤ B) :
    P.tilted f ≤ ENNReal.ofReal (Real.exp (2 * B)) • P ∧
      P ≤ ENNReal.ofReal (Real.exp (2 * B)) • P.tilted f := by
  have hint : Integrable (fun ω => Real.exp (f ω)) P :=
    integrable_of_abs_le (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
      fun ω => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω))
  set Z := ∫ ω, Real.exp (f ω) ∂P with hZdef
  have hZu : Z ≤ Real.exp B := by
    calc Z ≤ ∫ _, Real.exp B ∂P := integral_mono hint (integrable_const _)
          fun ω => Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω))
      _ = Real.exp B := by simp
  have hZl : Real.exp (-B) ≤ Z := by
    calc Real.exp (-B) = ∫ _, Real.exp (-B) ∂P := by simp
      _ ≤ Z := integral_mono (integrable_const _) hint
          fun ω => Real.exp_le_exp.2 (abs_le.1 (hfB ω)).1
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  have hρu : ∀ ω, Real.exp (f ω) / Z ≤ Real.exp (2 * B) := fun ω => by
    calc Real.exp (f ω) / Z ≤ Real.exp B / Real.exp (-B) :=
          div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω)))
            (Real.exp_pos _) hZl
      _ = Real.exp (2 * B) := by rw [← Real.exp_sub]; ring_nf
  have hρl : ∀ ω, 1 ≤ Real.exp (2 * B) * (Real.exp (f ω) / Z) := fun ω => by
    have : Real.exp (-B) / Real.exp B ≤ Real.exp (f ω) / Z :=
      div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (abs_le.1 (hfB ω)).1) hZ0 hZu
    calc (1 : ℝ) = Real.exp (2 * B) * (Real.exp (-B) / Real.exp B) := by
          rw [← Real.exp_sub, ← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
      _ ≤ _ := by gcongr
  refine ⟨Measure.le_iff'.2 fun s => ?_, Measure.le_iff'.2 fun s => ?_⟩
  · rw [tilted_apply, smul_apply, smul_eq_mul, ← setLIntegral_const]
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hρu ω)
  · rw [smul_apply, smul_eq_mul, tilted_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← setLIntegral_one]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hρl ω)

/-- A probability measure bounded by a multiple of `δ_x` is `δ_x`. -/
theorem eq_dirac_of_le_smul_dirac {M : Measure Ω} [IsProbabilityMeasure M] {x : Ω} {c : ℝ≥0∞}
    (h : M ≤ c • Measure.dirac x) : M = Measure.dirac x := by
  ext s hs
  by_cases hx : x ∈ s
  · rw [Measure.dirac_apply_of_mem hx, ← prob_compl_eq_zero_iff hs]
    have := Measure.le_iff'.1 h sᶜ
    rw [smul_apply, Measure.dirac_apply' _ hs.compl,
      indicator_of_notMem (Set.notMem_compl_iff.2 hx), smul_eq_mul, mul_zero] at this
    exact le_antisymm this zero_le
  · have := Measure.le_iff'.1 h s
    rw [smul_apply, Measure.dirac_apply' _ hs, indicator_of_notMem hx, smul_eq_mul,
      mul_zero] at this
    rw [Measure.dirac_apply' _ hs, indicator_of_notMem hx]
    exact le_antisymm this zero_le

end Tilted

/-! ### The variational formula with random predictable factors -/

/-- A measurable predictable factor bounded above and away from zero gives a Markov
kernel after the Poisson Girsanov transform at every history length. -/
theorem isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {ν : Measure E}
    [IsFiniteMeasure ν] {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
    (z₀ : E) (hy : ∀ n, Measurable (y n)) {ε C : ℝ≥0} (hε : ε ≠ 0)
    (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C) :
    ∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) :=
  fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
    fun x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
      ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1

section Poisson

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {ν : Measure E}
  [IsFiniteMeasure ν]

/-- **The optimal law of the Donsker–Varadhan formula is a Girsanov–Poisson law with a bounded
random predictable factor.** Let `P` be the Poisson process with finite mark intensity `ν`
started at `x₀`, and `f` bounded and measurable on the canonical space. There is a measurable
predictable factor `ε ≤ y ≤ C`, `0 < ε`, `C < ∞`, such that `Pʸ = e^f P / E_P[e^f]`, the
entropy `Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]` is finite, and
`E_{Pʸ}[f] - Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)] = log E_P[e^f]`, where
`φ = mppPredFactor y`. -/
theorem exists_integral_sub_lintegral_klFun_eq_log_integral_exp (z₀ : E) (x₀ : ℝ≥0∞ × E)
    {f : (ℕ → ℝ≥0∞ × E) → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ ω, |f ω| ≤ B) :
    ∃ (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (hy : ∀ n, Measurable (y n))
      (ε C : ℝ≥0) (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C),
      letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) (Measure.dirac x₀) =
          (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀)).tilted f ∧
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
            (Measure.dirac x₀)) ≠ ⊤ ∧
        ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
            (Measure.dirac x₀) -
          (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
            (Measure.dirac x₀)).toReal =
        Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀)) := by
  set P := mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀) with hPdef
  have hint : Integrable (fun ω => Real.exp (f ω)) P :=
    integrable_of_abs_le (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
      fun ω => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω))
  have hint2 : Integrable (fun ω => Real.exp (f ω) * f ω) P :=
    integrable_of_abs_le ((Real.continuous_exp.measurable.comp hf).mul hf).aestronglyMeasurable
      (D := Real.exp B * B) fun ω => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω))) (hfB ω)
          (abs_nonneg _) (Real.exp_pos _).le
  have := isProbabilityMeasure_tilted hint
  obtain ⟨hQP, hPQ⟩ := tilted_le_smul_and_le_smul_tilted P hf hfB
  set c := ENNReal.ofReal (Real.exp (2 * B)) with hcdef
  have h0 : (P.tilted f).map (fun ω => ω 0) = Measure.dirac x₀ := by
    have h := map_le_smul_map hQP (measurable_pi_apply 0)
    rw [hPdef, map_apply_zero_mppLaw] at h
    have : IsProbabilityMeasure ((P.tilted f).map (fun ω => ω 0)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
    exact eq_dirac_of_le_smul_dirac h
  have hadm1 : ∀ s : ℝ≥0∞, GirsanovAdmissible (poissonNextKernel ν z₀ s) (fun _ => 1) z₀ :=
    fun s => girsanovAdmissible_poissonNextKernel z₀ one_ne_zero ENNReal.one_ne_top
      (fun _ => le_rfl) (fun _ => le_rfl) s
  obtain ⟨y, hy, hyl, hyu, hM, hQ⟩ := exists_mem_Icc_eq_mppLaw_girsanovKernel
    (G := poissonMPPKernel ν z₀) (fun n x => (hadm1 (x (Fin.last n)).1).noAtom)
    (fun n x => (hadm1 (x (Fin.last n)).1).mark_top) ENNReal.ofReal_ne_top hQP hPQ h0
  have hc4 : c ^ 4 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hc4' : (c ^ 4)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ (by
    rw [hcdef]
    exact ENNReal.ofReal_ne_zero_iff.2 (Real.exp_pos _)))
  have hε : ((c ^ 4)⁻¹).toNNReal ≠ 0 :=
    (ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.2 hc4) hc4').ne'
  refine ⟨y, hy, ((c ^ 4)⁻¹).toNNReal, (c ^ 4).toNNReal, hε,
    fun n p => by rw [ENNReal.coe_toNNReal hc4']; exact hyl n p,
    fun n p => by rw [ENNReal.coe_toNNReal hc4]; exact hyu n p, ?_⟩
  have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel (ν := ν) z₀ hy hε
    (fun n p => by rw [ENNReal.coe_toNNReal hc4']; exact hyl n p)
    (fun n p => by rw [ENNReal.coe_toNNReal hc4]; exact hyu n p) (μ₀ := Measure.dirac x₀)
  have hQ' : mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      (Measure.dirac x₀) = P.tilted f := hQ.symm
  rw [hQ'] at hkl ⊢
  rw [← hkl]
  refine ⟨rfl, InformationTheory.klDiv_ne_top (tilted_absolutelyContinuous P f) ?_,
    InformationTheory.integral_sub_toReal_klDiv_tilted hint hint2⟩
  have hfT : Integrable f (P.tilted f) := integrable_of_abs_le hf.aestronglyMeasurable hfB
  unfold llr
  rw [integrable_congr ((tilted_absolutelyContinuous P f).ae_eq
    (log_rnDeriv_tilted_left_self hint))]
  exact hfT.sub (integrable_const _)

/-- **Variational representation of `log E_P[e^f]` with random predictable factors.** Let `P` be the
Poisson process with finite mark intensity `ν` started at `x₀`, and `f` bounded and measurable on
the canonical space. Then `log E_P[e^f]` is the greatest value of
`E_{Pʸ}[f] - Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`, `φ = mppPredFactor y`,
over the measurable predictable factors `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`) of finite entropy; the
maximum is attained at the factor of `e^f P / E_P[e^f]`. -/
theorem isGreatest_integral_sub_lintegral_klFun (z₀ : E) (x₀ : ℝ≥0∞ × E)
    {f : (ℕ → ℝ≥0∞ × E) → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ ω, |f ω| ≤ B) :
    IsGreatest {v : ℝ | ∃ (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞)
      (hy : ∀ n, Measurable (y n)) (ε C : ℝ≥0) (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p)
      (hyC : ∀ n p, y n p ≤ C),
      letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
      (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
            (Measure.dirac x₀)) ≠ ⊤ ∧
        v = ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
            (Measure.dirac x₀) -
          (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
            (Measure.dirac x₀)).toReal}
      (Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, ε, C, hε, hyε, hyC, -, hH, heq⟩ :=
      exists_integral_sub_lintegral_klFun_eq_log_integral_exp (ν := ν) z₀ x₀ hf hfB
    exact ⟨y, hy, ε, C, hε, hyε, hyC, hH, heq.symm⟩
  · rintro v ⟨y, hy, ε, C, hε, hyε, hyC, hH, rfl⟩
    exact integral_sub_toReal_lintegral_klFun_le_log_integral_exp z₀ hy hε hyε hyC hf hfB hH

end Poisson

end ProbabilityTheory.MarkedPointProcess
