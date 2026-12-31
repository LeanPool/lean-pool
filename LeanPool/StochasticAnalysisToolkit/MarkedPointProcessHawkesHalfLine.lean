/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityLaw

/-!
# Hawkes processes on the half-line: the Hellinger integral for `μ ≥ 1`

The Hellinger integral on `ℝ≥0` of a subcritical linear Hawkes law against the Poisson law, for a
baseline `μ ≥ 1`, and the tools of the Hawkes dichotomy. The dichotomy itself, for every
baseline, is in `MarkedPointProcessHawkesHalfLineGeneral`: a non-trivial subcritical linear Hawkes
law is singular with respect to the Poisson law on `𝓕_∞`, `Pᴴ ≪ P` on `𝓕_∞` iff `Pᴴ ~ P` iff
`μ = 1` `ν`-a.e. and `h = 0` a.e. (no excitation and the reference rate), while on every finite
horizon `τ`, `E_P[L_τ] = 1` (`lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one`,
`MarkedPointProcessIntensityLaw`). It uses Jacod (1979), Theorem 8.35 and Corollary 8.37, through
`MarkedPointProcessHellingerUnbounded`.

## Setting and conventions

lean-pool's canonical space `ℕ → [0, ∞] × E` (finite activity, natural filtration), as in
`MarkedPointProcessHellingerUnbounded` and `MarkedPointProcessIntensityLaw`.
`P = mppLaw (poissonMPPKernel ν z₀) (dirac (0, z₀))` is the Poisson process with finite mark
intensity `ν`, and `Pᴴ` the law built from the Girsanov kernels of the linear Hawkes factor
`hawkesFactor μ h` (`MarkedPointProcessIntensityLaw`),
`ψ_t(z) = μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)`. The time-zero seed gives no excitation.
`𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` with `t ∈ ℝ≥0` (`mppFiltrationNNReal`), and
`H_∞ = ∫_{(T₀, ∞] × E} (√ψ - 1)² dt ν(dz)` is lean-pool's `mppHellinger`.

**The class.** `μ`, `h` measurable, `0 < ∫ μ dν < ∞`, the branching ratio
`∫∫ h(s, z, z') ds ν(dz) ≤ c < 1` for every parent mark `z'` (subcriticality, which gives
non-explosion), **`μ ≥ 1`**, and `μ`, `h` finite-valued. `E` is standard Borel and nonempty,
`ν` finite. The Markov property of the Girsanov kernels is an instance argument (it holds by
`IsPoissonGirsanovFactor.isMarkovKernel` and `isPoissonGirsanovFactor_hawkesFactor`).

## Main results

* `ae_mppHellinger_hawkesFactor_eq_top_of_one_le`: for `μ ≥ 1`, `H_∞ = ∞` `P`-a.s., in
  **case (a)** (`μ ≠ 1` on a set of positive `ν`-measure: the baseline alone gives `(√μ - 1)²`
  at every time) and in **case (b)** (`∫∫ h(s, z, z') ds ν(dz) ≠ 0` for a set of parent marks of
  positive `ν`-measure: the excitation after each point).
* `ae_mppHellinger_hawkesFactor_eq_zero`: `H_∞ = 0` almost surely when `μ = 1` `ν`-a.e. and the
  excitation vanishes, under the Poisson law and its Girsanov transforms;
  `ae_exists_lt_seqTime_mppLaw_hawkesFactor`: the Hawkes law does not explode.
* Tools: `sqrt_sub_one_sq_add_sum_le` (superadditivity of `x ↦ (√(1 + x) - 1)²`),
  `lintegral_ennvolume_prod_shift` (time shifts preserve `dt ν(dz)`), `ae_frequently_mem_mppLaw`
  (a conditional Borel–Cantelli lemma for marked point processes), `ae_seqMark_notMem_mppLaw`
  (the marks avoid `ν`-null sets), `le_mppHellinger_hawkesFactor`,
  `mppHellinger_hawkesFactor_le`.

## Proofs

For `μ ≥ 1`, `(√ψ - 1)² ≥ (√μ - 1)² + ∑ᵢ (√(1 + h(t - Tᵢ, z, Zᵢ)) - 1)²`, since
`x ↦ (√(1 + x) - 1)²` is convex and vanishes at `0`. Integrating, with the time shift,
`H_∞ ≥ ∞ · ∫ (√μ - 1)² dν + ∑ᵢ K(Zᵢ)`, `K(z') = ∫∫ (√(1 + h(s, z, z')) - 1)² ds ν(dz)`
(`hawkesExcitationHellinger`). In case (a) the first term is `∞`. In case (b), `K > δ` on a set
`B'` with `ν(B') > 0`; under `P` the next mark falls in `B'` with probability at least
`e^{-ν(E)} ν(B')` whatever the past, so infinitely many marks fall in `B'` and the sum is `∞`.
Disjoint windows are not needed. Conversely, `(√ψ - 1)² ≤ ψ - 1` gives
`H_∞ ≤ ∞ · ∫ (μ - 1) dν + ∑ᵢ ∫∫ h(s, z, Zᵢ) ds ν(dz)`, which is `0` almost surely under `P` and
under `Pᴴ` when `μ = 1` a.e. and `h(·, ·, z') = 0` a.e. for `ν`-a.e. `z'`: the marks of both laws
avoid `ν`-null sets. The criteria of `MarkedPointProcessHellingerUnbounded` then conclude.

## Remarks

* For a multivariate Hawkes process with finitely many components `i` and reference rates `Λᵢ`,
  take `E` finite, `ν = ∑ᵢ Λᵢ δᵢ`, `μ(i) = μᵢ / Λᵢ` and `h(s, i, j) = hᵢⱼ(s) / Λᵢ`. The branching
  bound is then `maxⱼ ∑ᵢ ‖hᵢⱼ‖_{L¹} < 1` (column sums), which implies the spectral-radius
  condition of stability and is stronger than it. The class `μ ≥ 1` of this file reads `μᵢ ≥ Λᵢ`
  for every `i`.
* The Hellinger bounds here need `μ ≥ 1`. For `μ < 1` on a set of positive measure the
  excitation can push `ψ` towards `1`, and the pointwise bound fails;
  `MarkedPointProcessHawkesHalfLineGeneral` treats that case by long gaps.
* `μ` and `h` are finite-valued, so that `ψ` is finite and `(√ψ - 1)²` is the real expression;
  the singularity is shown under `P` only (the criteria need one of the two laws). Finite
  activity only.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907, Theorem 8.35 and Corollary 8.37.
* A. G. Hawkes and D. Oakes, *A cluster process representation of a self-exciting process*,
  J. Appl. Probab. 11 (1974), 493–503, doi:10.2307/3212693.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Superadditivity of the Hellinger integrand -/

section Real

/-- **Superadditivity of `x ↦ (√(1 + x) - 1)²`** on `[0, ∞)`, written with `u = 1 + a ≥ 1`:
`(√u - 1)² + (√(1 + b) - 1)² ≤ (√(u + b) - 1)²` for `u ≥ 1` and `b ≥ 0`. -/
theorem sqrt_sub_one_sq_add_sqrt_one_add_sub_one_sq_le {u b : ℝ} (hu : 1 ≤ u) (hb : 0 ≤ b) :
    (√u - 1) ^ 2 + (√(1 + b) - 1) ^ 2 ≤ (√(u + b) - 1) ^ 2 := by
  have h1 := Real.sq_sqrt (show 0 ≤ u by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + b by linarith)
  have h3 := Real.sq_sqrt (show 0 ≤ u + b by linarith)
  have hs1 := Real.sqrt_nonneg u
  have hs2 := Real.sqrt_nonneg (1 + b)
  have hs3 := Real.sqrt_nonneg (u + b)
  have hprod : √(u + b) ≤ √u * √(1 + b) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have key : 1 + √(u + b) ≤ √u + √(1 + b) := by nlinarith
  nlinarith

/-- **Superadditivity along a finite sum**: for `a ≥ 1` and `xᵢ ≥ 0`,
`(√a - 1)² + ∑ (√(1 + xᵢ) - 1)² ≤ (√(a + ∑ xᵢ) - 1)²`. -/
theorem sqrt_sub_one_sq_add_sum_le {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 1 ≤ a) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    (√a - 1) ^ 2 + ∑ i ∈ s, (√(1 + x i) - 1) ^ 2 ≤ (√(a + ∑ i ∈ s, x i) - 1) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hS : 1 ≤ a + ∑ i ∈ s, x i := le_add_of_le_of_nonneg ha (Finset.sum_nonneg fun i _ => hx i)
    calc (√a - 1) ^ 2 + ((√(1 + x j) - 1) ^ 2 + ∑ i ∈ s, (√(1 + x i) - 1) ^ 2)
        = ((√a - 1) ^ 2 + ∑ i ∈ s, (√(1 + x i) - 1) ^ 2) + (√(1 + x j) - 1) ^ 2 := by ring
      _ ≤ (√(a + ∑ i ∈ s, x i) - 1) ^ 2 + (√(1 + x j) - 1) ^ 2 := by gcongr
      _ ≤ (√(a + ∑ i ∈ s, x i + x j) - 1) ^ 2 :=
        sqrt_sub_one_sq_add_sqrt_one_add_sub_one_sq_le hS (hx j)
      _ = (√(a + (x j + ∑ i ∈ s, x i)) - 1) ^ 2 := by ring_nf

end Real

/-! ### Infinitely many points in a set of positive conditional probability -/

section Frequently

variable {E : Type*} [MeasurableSpace E]
  {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)]
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- **Geometric bound on avoiding a set.** If every `Gₙ(x)` with `Tₙ(x) < ∞` gives mass at
least `p` to `S`, then the probability that the points `m + 1, …, m + k` are at finite times
and avoid `S` is at most `(1 - p)ᵏ`. -/
theorem mppLaw_forall_notMem_le_pow {S : Set (ℝ≥0∞ × E)} (hS : MeasurableSet S) {p : ℝ≥0∞}
    (hG : ∀ n (x : Fin (n + 1) → ℝ≥0∞ × E), (x (Fin.last n)).1 < ⊤ → p ≤ G n x S)
    (m k : ℕ) :
    mppLaw G μ₀ {ω | (∀ j ≤ m + k, seqTime j ω < ⊤) ∧ ∀ j, m < j → j ≤ m + k → ω j ∉ S} ≤
      (1 - p) ^ k := by
  induction k with
  | zero => exact prob_le_one.trans (by rw [pow_zero])
  | succ k ih =>
    set n := m + k with hn
    set B : Set (Fin (n + 1) → ℝ≥0∞ × E) :=
      {x | (∀ i, (x i).1 < ⊤) ∧ ∀ i : Fin (n + 1), m < (i : ℕ) → x i ∉ S} with hB
    have hBm : MeasurableSet B := by
      have hi : ∀ i : Fin (n + 1), Measurable fun x : Fin (n + 1) → ℝ≥0∞ × E => x i :=
        fun i => measurable_pi_apply i
      have hB' : B = ⋂ i : Fin (n + 1), ({x | (x i).1 < ⊤} ∩
          {x | m < (i : ℕ) → x i ∉ S}) := by
        ext x
        simp only [hB, mem_ofPred_eq, mem_iInter, mem_inter_iff]
        exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
      rw [hB']
      refine MeasurableSet.iInter fun i => (measurableSet_lt (hi i).fst measurable_const).inter ?_
      by_cases hmi : m < (i : ℕ)
      · simp only [hmi, true_imp_iff]
        exact hi i hS.compl
      · simp only [hmi, false_imp_iff, ofPred_true, MeasurableSet.univ]
    have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
    have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark n
    have hsub : {ω : ℕ → ℝ≥0∞ × E | (∀ j ≤ m + (k + 1), seqTime j ω < ⊤) ∧
        ∀ j, m < j → j ≤ m + (k + 1) → ω j ∉ S} ⊆
        (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) ⁻¹' (B ×ˢ Sᶜ) :=
      fun ω ⟨h1, h2⟩ => ⟨⟨fun i => h1 i (by omega), fun i hi => h2 i hi (by omega)⟩,
        h2 (n + 1) (by omega) (by omega)⟩
    have hsub' : mppHist seqTime seqMark n ⁻¹' B ⊆
        {ω | (∀ j ≤ m + k, seqTime j ω < ⊤) ∧ ∀ j, m < j → j ≤ m + k → ω j ∉ S} :=
      fun ω ⟨h1, h2⟩ => ⟨fun j hj => h1 ⟨j, by omega⟩, fun j hj hj' => h2 ⟨j, by omega⟩ hj⟩
    calc mppLaw G μ₀ {ω | (∀ j ≤ m + (k + 1), seqTime j ω < ⊤) ∧
          ∀ j, m < j → j ≤ m + (k + 1) → ω j ∉ S}
        ≤ (mppLaw G μ₀).map (fun ω => (mppHist seqTime seqMark n ω,
            mppNext seqTime seqMark n ω)) (B ×ˢ Sᶜ) := by
          rw [Measure.map_apply (hY.prodMk hW) (hBm.prod hS.compl)]
          exact measure_mono hsub
      _ = ∫⁻ x in B, G n x Sᶜ ∂((mppLaw G μ₀).map (mppHist seqTime seqMark n)) := by
          rw [map_mppHist_mppNext_mppLaw, Measure.compProd_apply_prod hBm hS.compl]
      _ ≤ ∫⁻ _ in B, (1 - p) ∂((mppLaw G μ₀).map (mppHist seqTime seqMark n)) := by
          refine setLIntegral_mono' hBm fun x hx => ?_
          rw [prob_compl_eq_one_sub hS]
          exact tsub_le_tsub_left (hG n x (hx.1 _)) 1
      _ = (1 - p) * mppLaw G μ₀ (mppHist seqTime seqMark n ⁻¹' B) := by
          rw [setLIntegral_const, Measure.map_apply hY hBm]
      _ ≤ (1 - p) * (1 - p) ^ k := by gcongr; exact (measure_mono hsub').trans ih
      _ = (1 - p) ^ (k + 1) := (pow_succ' _ _).symm

/-- **Infinitely many points in `S`** (a conditional Borel–Cantelli lemma for marked point
processes). If every `Gₙ(x)` with `Tₙ(x) < ∞` gives mass at least `p > 0` to `S`, then almost
surely, if all the times are finite, infinitely many points fall in `S`. -/
theorem ae_frequently_mem_mppLaw {S : Set (ℝ≥0∞ × E)} (hS : MeasurableSet S) {p : ℝ≥0∞}
    (hp : p ≠ 0)
    (hG : ∀ n (x : Fin (n + 1) → ℝ≥0∞ × E), (x (Fin.last n)).1 < ⊤ → p ≤ G n x S) :
    ∀ᵐ ω ∂(mppLaw G μ₀), (∀ n, seqTime n ω < ⊤) → ∃ᶠ n in atTop, ω n ∈ S := by
  have hlt : 1 - p < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp
  have hbad : ∀ m : ℕ, mppLaw G μ₀ {ω | (∀ n, seqTime n ω < ⊤) ∧ ∀ j, m < j → ω j ∉ S} = 0 := by
    intro m
    have hk : ∀ k : ℕ, mppLaw G μ₀ {ω | (∀ n, seqTime n ω < ⊤) ∧ ∀ j, m < j → ω j ∉ S} ≤
        (1 - p) ^ k := fun k =>
      (measure_mono (s := {ω | (∀ n, seqTime n ω < ⊤) ∧ ∀ j, m < j → ω j ∉ S})
        (t := {ω | (∀ j ≤ m + k, seqTime j ω < ⊤) ∧ ∀ j, m < j → j ≤ m + k → ω j ∉ S})
        fun ω hω => ⟨fun j _ => hω.1 j, fun j hj _ => hω.2 j hj⟩).trans
        (mppLaw_forall_notMem_le_pow hS hG m k)
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hk)
      bot_le
  have h := measure_iUnion_null hbad
  rw [measure_eq_zero_iff_ae_notMem] at h
  filter_upwards [h] with ω hω hfin
  refine frequently_atTop.2 fun m => ?_
  by_contra hne
  push Not at hne
  exact hω (mem_iUnion.2 ⟨m, hfin, fun j hj => hne j hj.le⟩)

omit [IsProbabilityMeasure μ₀] in
/-- **The marks avoid a null set.** If no `Gₙ(x)` charges `[0, ∞) × N`, then almost surely no
point at a finite time has its mark in `N`. -/
theorem ae_seqMark_notMem_mppLaw [IsProbabilityMeasure μ₀] {N : Set E} (hN : MeasurableSet N)
    (hG : ∀ n (x : Fin (n + 1) → ℝ≥0∞ × E), G n x (Iio ⊤ ×ˢ N) = 0) :
    ∀ᵐ ω ∂(mppLaw G μ₀), ∀ n, seqTime (n + 1) ω < ⊤ → seqMark (n + 1) ω ∉ N := by
  refine ae_all_iff.2 fun n => ?_
  refine ae_mppLaw_of_forall (p := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
    x.2.1 < ⊤ → x.2.2 ∉ N) ?_ fun y => ?_
  · exact (measurableSet_lt measurable_snd.fst measurable_const).imp
      (measurable_snd.snd hN).compl
  · rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) (hG n y)
    simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hq
    exact ⟨hq.1, hq.2⟩

end Frequently

/-! ### The Hellinger integral of a Hawkes factor along a path -/

section HawkesHellinger

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {μ : E → ℝ≥0∞}
  {h : ℝ≥0∞ × E × E → ℝ≥0∞}

variable (ν h) in
/-- **The Hellinger integral of the excitation by one parent of mark `z'`**:
`∫∫ (√(1 + h(s, z, z')) - 1)² ds ν(dz)`. -/
noncomputable def hawkesExcitationHellinger (z' : E) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal ((√(1 + (h (q.1, q.2, z')).toReal) - 1) ^ 2) ∂(ennvolume.prod ν)

omit [MeasurableSpace E] in
/-- **The Hawkes factor along a path**: at `(t, z)`,
`μ(z) + ∑_{i < n, Tᵢ₊₁ < t} h(t - Tᵢ₊₁, z, Zᵢ₊₁)`, with `n` the index of the stratum of `t`. -/
theorem mppPredFactor_hawkesFactor (ω : ℕ → ℝ≥0∞ × E) (p : ℝ≥0∞ × E) :
    mppPredFactor (hawkesFactor μ h) ω p = μ p.2 + ∑ i ∈ Finset.range (mppIndex seqTime ω p.1),
      if seqTime (i + 1) ω < p.1 then h (p.1 - seqTime (i + 1) ω, p.2, seqMark (i + 1) ω)
      else 0 := by
  rw [Finset.sum_range]
  rfl

/-- `ofReal ((√a - 1)²) = 0` iff `a = 1`, for `1 ≤ a < ∞`. -/
theorem ofReal_sqrt_toReal_sub_one_sq_eq_zero_iff {a : ℝ≥0∞} (ha : 1 ≤ a) (ha' : a ≠ ⊤) :
    ENNReal.ofReal ((√a.toReal - 1) ^ 2) = 0 ↔ a = 1 := by
  refine ⟨fun h0 => ?_, fun h1 => by simp [h1]⟩
  have h1 : 1 ≤ a.toReal := by
    simpa using ENNReal.toReal_mono ha' ha
  have h2 : (√a.toReal - 1) ^ 2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 h0) (sq_nonneg _)
  have h3 : √a.toReal = 1 := by nlinarith [Real.sqrt_nonneg a.toReal, sq_nonneg (√a.toReal - 1)]
  have h4 : a.toReal = 1 := by
    rw [← Real.sq_sqrt (show 0 ≤ a.toReal by linarith), h3, one_pow]
  rw [← ENNReal.ofReal_toReal ha', h4, ENNReal.ofReal_one]

/-- `ofReal ((√(1 + x) - 1)²) = 0` iff `x = 0`, for `x < ∞`. -/
theorem ofReal_sqrt_one_add_toReal_sub_one_sq_eq_zero_iff {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ENNReal.ofReal ((√(1 + x.toReal) - 1) ^ 2) = 0 ↔ x = 0 := by
  have h := ofReal_sqrt_toReal_sub_one_sq_eq_zero_iff (a := 1 + x) le_self_add
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hx⟩)
  rw [ENNReal.toReal_add ENNReal.one_ne_top hx, ENNReal.toReal_one] at h
  rw [h]
  constructor
  · intro h1
    have := congrArg (fun a => a - 1) h1
    simpa using this
  · intro h0
    simp [h0]

omit [MeasurableSpace E] in
/-- **Pointwise lower bound of the Hellinger integrand of a Hawkes factor**: for `μ ≥ 1` and
finite `μ`, `h`, `(√ψ - 1)² ≥ (√μ - 1)² + ∑ᵢ (√(1 + h(t - Tᵢ₊₁, z, Zᵢ₊₁)) - 1)²`, the sum over
the points before `t`. This is the superadditivity of `x ↦ (√(1 + x) - 1)²`. -/
theorem add_sum_le_ofReal_sqrt_mppPredFactor_hawkesFactor_sub_one_sq (hμ1 : ∀ z, 1 ≤ μ z)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤) (ω : ℕ → ℝ≥0∞ × E) (p : ℝ≥0∞ × E) :
    ENNReal.ofReal ((√(μ p.2).toReal - 1) ^ 2) +
        ∑ i ∈ Finset.range (mppIndex seqTime ω p.1), (if seqTime (i + 1) ω < p.1 then
          ENNReal.ofReal ((√(1 + (h (p.1 - seqTime (i + 1) ω, p.2, seqMark (i + 1) ω)).toReal)
            - 1) ^ 2) else 0) ≤
      ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω p).toReal - 1) ^ 2) := by
  rw [mppPredFactor_hawkesFactor]
  set x : ℕ → ℝ≥0∞ := fun i => if seqTime (i + 1) ω < p.1 then
    h (p.1 - seqTime (i + 1) ω, p.2, seqMark (i + 1) ω) else 0 with hxdef
  have hx : ∀ i, x i ≠ ⊤ := fun i => by
    simp only [hxdef]
    split_ifs
    · exact hhtop _
    · exact ENNReal.zero_ne_top
  have hterm : ∀ i, (if seqTime (i + 1) ω < p.1 then
      ENNReal.ofReal ((√(1 + (h (p.1 - seqTime (i + 1) ω, p.2, seqMark (i + 1) ω)).toReal)
        - 1) ^ 2) else 0) = ENNReal.ofReal ((√(1 + (x i).toReal) - 1) ^ 2) := fun i => by
    by_cases hc : seqTime (i + 1) ω < p.1 <;> simp [hxdef, hc]
  have ha : 1 ≤ (μ p.2).toReal := by simpa using ENNReal.toReal_mono (hμtop _) (hμ1 p.2)
  rw [Finset.sum_congr rfl fun i _ => hterm i,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.toReal_add (hμtop _) (ENNReal.sum_ne_top.2 fun i _ => hx i),
    ENNReal.toReal_sum fun i _ => hx i]
  exact ENNReal.ofReal_le_ofReal (sqrt_sub_one_sq_add_sum_le _ ha fun _ => ENNReal.toReal_nonneg)

theorem measurable_hawkesExcitationHellinger [SFinite ν] (hh : Measurable h) :
    Measurable (hawkesExcitationHellinger ν h) := by
  have hK : Measurable fun x : E × (ℝ≥0∞ × E) =>
      ENNReal.ofReal ((√(1 + (h (x.2.1, x.2.2, x.1)).toReal) - 1) ^ 2) := by fun_prop
  exact hK.lintegral_prod_right'

/-- **Lower bound of the Hellinger integral of a Hawkes factor.** Let `μ ≥ 1` and `μ`, `h` be
finite. Along an increasing path with finite times and no explosion,
`H_∞ ≥ ∞ · ∫ (√μ - 1)² dν + ∑ᵢ K(Zᵢ₊₁)`, with
`K(z') = ∫∫ (√(1 + h(s, z, z')) - 1)² ds ν(dz)` the Hellinger integral of the excitation by one
parent of mark `z'` (`hawkesExcitationHellinger`). -/
theorem le_mppHellinger_hawkesFactor [SFinite ν] (hμ : Measurable μ) (hh : Measurable h)
    (hμ1 : ∀ z, 1 ≤ μ z) (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) (hfin : ∀ n, seqTime n ω < ⊤)
    (hexpl : ∀ t < ⊤, ∃ n, t < seqTime n ω) :
    ⊤ * ∫⁻ z, ENNReal.ofReal ((√(μ z).toReal - 1) ^ 2) ∂ν +
        ∑' i, hawkesExcitationHellinger ν h (seqMark (i + 1) ω) ≤
      mppHellinger ν (hawkesFactor μ h) ω := by
  have hm := monotone_of_mem_mppIncreasing hω
  set T₀ := seqTime 0 ω with hT₀
  set A : E → ℝ≥0∞ := fun z => ENNReal.ofReal ((√(μ z).toReal - 1) ^ 2) with hAdef
  set K : ℝ≥0∞ × E × E → ℝ≥0∞ := fun x => ENNReal.ofReal ((√(1 + (h x).toReal) - 1) ^ 2)
    with hKdef
  set B : ℕ → ℝ≥0∞ × E → ℝ≥0∞ := fun i q => if seqTime (i + 1) ω < q.1 then
    K (q.1 - seqTime (i + 1) ω, q.2, seqMark (i + 1) ω) else 0 with hBdef
  have hA : Measurable A := by fun_prop
  have hB : ∀ i, Measurable (B i) := fun i =>
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
      measurable_const
  have hS : MeasurableSet (Ioi T₀ ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  -- the pointwise bound, off the null slice `t = ∞`
  have htop : ∀ᵐ q ∂(ennvolume.prod ν), q.1 ≠ ⊤ := by
    have h0 : (ennvolume.prod ν) ({⊤} ×ˢ (univ : Set E)) = 0 := by
      rw [Measure.prod_prod, ennvolume_singleton, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq h
    exact hq ⟨h, mem_univ _⟩
  have hpt : ∀ᵐ q ∂(ennvolume.prod ν), q ∈ Ioi T₀ ×ˢ (univ : Set E) →
      A q.2 + ∑' i, B i q ≤
        ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2) := by
    filter_upwards [htop] with q hq hqS
    obtain ⟨n, hn⟩ := hexpl q.1 (lt_top_iff_ne_top.2 hq)
    obtain ⟨k, hk0, hk1⟩ :=
      exists_mem_Ioc_of_lt_of_le (T := fun k => seqTime k ω) hqS.1 ⟨n, hn.le⟩
    have hsum : ∑' i, B i q = ∑ i ∈ Finset.range k, B i q := by
      refine tsum_eq_sum fun i hi => ?_
      rw [Finset.mem_range, not_lt] at hi
      simp only [hBdef, not_lt.2 (hk1.trans (hm (Nat.succ_le_succ hi))), ↓reduceIte]
    rw [hsum, ← mppIndex_eq_of_mem_Ioc hω hk0 hk1]
    exact add_sum_le_ofReal_sqrt_mppPredFactor_hawkesFactor_sub_one_sq hμ1 hμtop hhtop ω q
  have hstep : ∫⁻ q in Ioi T₀ ×ˢ univ, (A q.2 + ∑' i, B i q) ∂(ennvolume.prod ν) ≤
      mppHellinger ν (hawkesFactor μ h) ω :=
    setLIntegral_mono_ae' hS hpt
  refine le_trans (le_of_eq ?_) hstep
  rw [lintegral_add_left (f := fun q : ℝ≥0∞ × E => A q.2) (hA.comp measurable_snd),
    lintegral_tsum fun i => (hB i).aemeasurable]
  congr 1
  · have h1 := setLIntegral_poissonHazard_prod_snd (ν := ν) T₀ MeasurableSet.univ hA
    rw [univ_prod_univ, Measure.restrict_univ, univ_inter] at h1
    have h2 : ennvolume (Ioi T₀) = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ennvolume (Ioo T₀ ⊤) := by
            rw [ennvolume_Ioo, ENNReal.top_sub (hfin 0).ne]
        _ ≤ ennvolume (Ioi T₀) := measure_mono Ioo_subset_Ioi_self
    rw [h2] at h1
    exact h1.symm
  · refine tsum_congr fun i => ?_
    have hsupp : Function.support (B i) ⊆ Ioi T₀ ×ˢ (univ : Set E) := fun q hq => by
      by_contra hqS
      refine hq ?_
      have : ¬ seqTime (i + 1) ω < q.1 := fun hlt =>
        hqS ⟨(hm (Nat.zero_le _)).trans_lt hlt, mem_univ _⟩
      simp only [hBdef, this, ↓reduceIte]
    rw [setLIntegral_eq_of_support_subset hsupp]
    exact (lintegral_ennvolume_prod_shift (f := fun q => K (q.1, q.2, seqMark (i + 1) ω))
      (by fun_prop)
      (hfin (i + 1)).ne).symm

/-- `(√a - 1)² ≤ a - 1` in `[0, ∞]`, for `a ≥ 1`. -/
theorem ofReal_sqrt_toReal_sub_one_sq_le_sub_one {a : ℝ≥0∞} (ha : 1 ≤ a) :
    ENNReal.ofReal ((√a.toReal - 1) ^ 2) ≤ a - 1 := by
  rcases eq_or_ne a ⊤ with rfl | hat
  · simp
  have h1 : 1 ≤ a.toReal := by simpa using ENNReal.toReal_mono hat ha
  calc ENNReal.ofReal ((√a.toReal - 1) ^ 2) ≤ ENNReal.ofReal (a.toReal - 1) := by
        refine ENNReal.ofReal_le_ofReal ((sqrt_sub_one_sq_le_abs_sub_one (by linarith)).trans ?_)
        rw [abs_of_nonneg (by linarith)]
    _ = a - 1 := by
        rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_toReal hat, ENNReal.ofReal_one]

/-- **Upper bound of the Hellinger integral of a Hawkes factor**, along every path: for `μ ≥ 1`,
`H_∞ ≤ ∞ · ∫ (μ - 1) dν + ∑ᵢ 1{Tᵢ₊₁ < ∞} ∫∫ h(s, z, Zᵢ₊₁) ds ν(dz)`, from
`(√ψ - 1)² ≤ ψ - 1`. -/
theorem mppHellinger_hawkesFactor_le [SFinite ν] (hμ : Measurable μ) (hh : Measurable h)
    (hμ1 : ∀ z, 1 ≤ μ z) (ω : ℕ → ℝ≥0∞ × E) :
    mppHellinger ν (hawkesFactor μ h) ω ≤ ⊤ * ∫⁻ z, (μ z - 1) ∂ν +
      ∑' i, if seqTime (i + 1) ω < ⊤ then
        ∫⁻ q, h (q.1, q.2, seqMark (i + 1) ω) ∂(ennvolume.prod ν) else 0 := by
  set C : ℕ → ℝ≥0∞ × E → ℝ≥0∞ := fun i q => if seqTime (i + 1) ω < q.1 then
    h (q.1 - seqTime (i + 1) ω, q.2, seqMark (i + 1) ω) else 0 with hCdef
  have hhi : ∀ i, Measurable fun q : ℝ≥0∞ × E => h (q.1, q.2, seqMark (i + 1) ω) := fun i =>
    hh.comp (by fun_prop)
  have hC : ∀ i, Measurable (C i) := fun i =>
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((hhi i).comp ((measurable_fst.sub_const _).prodMk measurable_snd)) measurable_const
  have hμ' : Measurable fun z => μ z - 1 := hμ.sub_const 1
  have hpt : ∀ q, ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2) ≤
      (μ q.2 - 1) + ∑' i, C i q := fun q => by
    refine (ofReal_sqrt_toReal_sub_one_sq_le_sub_one ?_).trans ?_
    · rw [mppPredFactor_hawkesFactor]
      exact (hμ1 _).trans le_self_add
    · rw [mppPredFactor_hawkesFactor, ← ENNReal.sub_add_eq_add_sub (hμ1 _) ENNReal.one_ne_top]
      exact add_le_add le_rfl (sum_le_tsum _)
  have hint : ∫⁻ q, (μ q.2 - 1) ∂(ennvolume.prod ν) ≤ ⊤ * ∫⁻ z, (μ z - 1) ∂ν := by
    calc ∫⁻ q, (μ q.2 - 1) ∂(ennvolume.prod ν)
        = ∫⁻ q, (fun _ : ℝ≥0∞ => (1 : ℝ≥0∞)) q.1 * (μ q.2 - 1) ∂(ennvolume.prod ν) := by
          simp only [one_mul]
      _ = (∫⁻ _, 1 ∂ennvolume) * ∫⁻ z, (μ z - 1) ∂ν :=
          lintegral_prod_mul aemeasurable_const hμ'.aemeasurable
      _ ≤ ⊤ * ∫⁻ z, (μ z - 1) ∂ν := by gcongr; exact le_top
  have hterm : ∀ i, ∫⁻ q, C i q ∂(ennvolume.prod ν) ≤ if seqTime (i + 1) ω < ⊤ then
      ∫⁻ q, h (q.1, q.2, seqMark (i + 1) ω) ∂(ennvolume.prod ν) else 0 := fun i => by
    split_ifs with hi
    · exact (lintegral_ennvolume_prod_shift (hhi i) hi.ne).le
    · have h0 : ∀ q, C i q = 0 := fun q => by
        have : ¬ seqTime (i + 1) ω < q.1 := fun hlt => hi (hlt.trans_le le_top)
        simp only [hCdef, this, ↓reduceIte]
      simp only [h0, lintegral_zero, le_refl]
  calc mppHellinger ν (hawkesFactor μ h) ω
      = ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2)
            ∂(ennvolume.prod ν) := rfl
    _ ≤ ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ, ((μ q.2 - 1) + ∑' i, C i q) ∂(ennvolume.prod ν) :=
        setLIntegral_mono' (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ => hpt q
    _ ≤ ∫⁻ q, ((μ q.2 - 1) + ∑' i, C i q) ∂(ennvolume.prod ν) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ q, (μ q.2 - 1) ∂(ennvolume.prod ν) + ∑' i, ∫⁻ q, C i q ∂(ennvolume.prod ν) := by
        rw [lintegral_add_left (f := fun q : ℝ≥0∞ × E => μ q.2 - 1) (hμ'.comp measurable_snd),
          lintegral_tsum fun i => (hC i).aemeasurable]
    _ ≤ _ := add_le_add hint (tsum_le_tsum hterm)

/-- **A Hawkes factor with no excitation has zero Hellinger integral.** If `μ = 1` `ν`-almost
everywhere and the points at finite times have marks `z'` with `∫∫ h(s, z, z') ds ν(dz) = 0`,
then `H_∞ = 0` along the path. -/
theorem mppHellinger_hawkesFactor_eq_zero [SFinite ν] (hμ : Measurable μ) (hh : Measurable h)
    (hμ1 : ∀ z, 1 ≤ μ z) (hμν : ∀ᵐ z ∂ν, μ z = 1) {ω : ℕ → ℝ≥0∞ × E}
    (hmark : ∀ i, seqTime (i + 1) ω < ⊤ →
      ∫⁻ q, h (q.1, q.2, seqMark (i + 1) ω) ∂(ennvolume.prod ν) = 0) :
    mppHellinger ν (hawkesFactor μ h) ω = 0 := by
  refine le_antisymm ((mppHellinger_hawkesFactor_le hμ hh hμ1 ω).trans (le_of_eq ?_)) bot_le
  have h1 : ∫⁻ z, (μ z - 1) ∂ν = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) (hμν.mono fun z hz => by simp [hz]), lintegral_zero]
  rw [h1, mul_zero, zero_add]
  refine tsum_eq_zero_iff.2 fun i => ?_
  split_ifs with hi
  · exact hmark i hi
  · rfl

end HawkesHellinger

/-! ### The Hellinger integral of a Hawkes factor is infinite under the Poisson law -/

section PoissonKernel

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]

/-- **The next mark of the Poisson process lands in `B` with probability at least
`e^{-ν(E)} ν(B)`**, after a point at a finite time `s`: the next point falls in
`(s, s + 1) × B` with at least this probability. -/
theorem mul_le_poissonNextKernel_univ_prod (z₀ : E) {s : ℝ≥0∞} (hs : s < ⊤) {B : Set E}
    (hB : MeasurableSet B) :
    (ENNReal.expNeg (ν univ) : ℝ≥0∞) * ν B ≤ poissonNextKernel ν z₀ s (univ ×ˢ B) := by
  rw [poissonNextKernel_apply, hazardLaw, add_apply]
  refine le_trans ?_ le_self_add
  rw [withDensity_apply _ (MeasurableSet.univ.prod hB)]
  have hIoo : MeasurableSet (Ioo s (s + 1) ×ˢ B) := measurableSet_Ioo.prod hB
  calc (ENNReal.expNeg (ν univ) : ℝ≥0∞) * ν B
      = ∫⁻ _ in Ioo s (s + 1) ×ˢ B, (ENNReal.expNeg (ν univ) : ℝ≥0∞) ∂(poissonHazard ν s) := by
        rw [setLIntegral_const, poissonHazard_prod s measurableSet_Ioo hB,
          inter_eq_left.2 Ioo_subset_Ioi_self, ennvolume_Ioo, ENNReal.add_sub_cancel_left hs.ne,
          one_mul]
    _ ≤ ∫⁻ q in Ioo s (s + 1) ×ˢ B, hazardSurvival (poissonHazard ν s) q.1
          ∂(poissonHazard ν s) := by
        refine setLIntegral_mono' hIoo fun q hq => ?_
        rw [hazardSurvival, poissonHazard_Iio_prod]
        refine ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
        calc (q.1 - s) * ν univ ≤ 1 * ν univ := by
              gcongr
              exact tsub_le_iff_left.2 hq.1.2.le
          _ = ν univ := one_mul _
    _ ≤ ∫⁻ q in univ ×ˢ B, hazardSurvival (poissonHazard ν s) q.1 ∂(poissonHazard ν s) :=
        lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)

/-- **The Poisson kernel does not charge `[0, ∞) × N` for a `ν`-null `N`.** -/
theorem poissonNextKernel_Iio_top_prod_eq_zero (z₀ : E) (s : ℝ≥0∞) {N : Set E}
    (hN : MeasurableSet N) (hνN : ν N = 0) : poissonNextKernel ν z₀ s (Iio ⊤ ×ˢ N) = 0 := by
  have hnot : ((⊤ : ℝ≥0∞), z₀) ∉ Iio ⊤ ×ˢ N := fun h => lt_irrefl (⊤ : ℝ≥0∞) (mem_prod.1 h).1
  rw [poissonNextKernel_apply, hazardLaw, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_Iio.prod hN), indicator_of_notMem hnot, smul_zero,
    add_zero]
  exact withDensity_absolutelyContinuous _ _
    (by rw [poissonHazard_prod s measurableSet_Iio hN, hνN, mul_zero])

end PoissonKernel

section HawkesPoisson

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {μ : E → ℝ≥0∞}
  {h : ℝ≥0∞ × E × E → ℝ≥0∞}

/-- Almost surely under the Poisson process started at time `0`, with `ν(E) > 0`, the points
increase, their times are finite and they do not accumulate. -/
theorem ae_mppLaw_poissonMPPKernel_dirac (hν : ν univ ≠ 0) (z₀ : E) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))),
      ω ∈ mppIncreasing seqTime ∧ (∀ n, seqTime n ω < ⊤) ∧ ∀ t < ⊤, ∃ n, t < seqTime n ω := by
  have h0 : ∀ᵐ q ∂(Measure.dirac ((0 : ℝ≥0∞), z₀)), q.1 < ⊤ :=
    (ae_dirac_iff (measurableSet_lt measurable_fst measurable_const)).2 ENNReal.zero_lt_top
  filter_upwards [ae_mppLaw_poissonMPPKernel hν z₀ h0, ae_all_iff.2 fun k : ℕ =>
    ae_exists_lt_seqTime_mppLaw_poissonMPPKernel (μ₀ := Measure.dirac (0, z₀)) z₀
      (ENNReal.natCast_ne_top k)] with ω h1 h2
  refine ⟨fun n => Or.inl (h1.1 (Nat.lt_succ_self n)), h1.2, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt ht.ne
  obtain ⟨n, hn⟩ := h2 k
  exact ⟨n, hk.trans hn⟩

/-- **The Hellinger integral of a Hawkes factor with `μ ≥ 1` is infinite under the Poisson law**
(for every baseline: `ae_mppHellinger_hawkesFactor_eq_top`). Let `P` be
the Poisson process with finite mark intensity `ν`, started at `(0, z₀)`, and
`ψ_t(z) = μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)` a linear Hawkes factor with `μ ≥ 1`
and finite `μ`, `h`. Suppose `μ ≠ 1` on a set of positive `ν`-measure (case (a)), or
`∫∫ h(s, z, z') ds ν(dz) ≠ 0` on a set of parent marks `z'` of positive `ν`-measure (case (b)).
Then `H_∞ = ∫ (√ψ - 1)² dt ν(dz) = ∞` `P`-almost surely. In case (a) the baseline
alone gives `∞`; in case (b), infinitely many marks fall where the excitation of one parent has
Hellinger integral at least `δ > 0`, and the excitations add up by superadditivity. -/
theorem ae_mppHellinger_hawkesFactor_eq_top_of_one_le (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμ1 : ∀ z, 1 ≤ μ z) (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    (hnot : (¬ ∀ᵐ z ∂ν, μ z = 1) ∨
      ¬ ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))),
      mppHellinger ν (hawkesFactor μ h) ω = ⊤ := by
  have hν : ν univ ≠ 0 := by
    intro h0
    rw [Measure.measure_univ_eq_zero] at h0
    subst h0
    rcases hnot with h | h <;> exact h (by simp)
  have hgood := ae_mppLaw_poissonMPPKernel_dirac hν z₀
  have hhz : ∀ z', Measurable fun q : ℝ≥0∞ × E => h (q.1, q.2, z') := fun z' =>
    hh.comp (by fun_prop)
  rcases hnot with ha | hb
  · have hAm : Measurable fun z => ENNReal.ofReal ((√(μ z).toReal - 1) ^ 2) :=
      ENNReal.measurable_ofReal.comp (((Real.continuous_sqrt.measurable.comp
        hμ.ennreal_toReal).sub_const 1).pow_const 2)
    have hA : ∫⁻ z, ENNReal.ofReal ((√(μ z).toReal - 1) ^ 2) ∂ν ≠ 0 := by
      intro h0
      apply ha
      rw [lintegral_eq_zero_iff hAm] at h0
      filter_upwards [h0] with z hz
      exact (ofReal_sqrt_toReal_sub_one_sq_eq_zero_iff (hμ1 z) (hμtop z)).1 hz
    filter_upwards [hgood] with ω hω
    refine eq_top_iff.2 (le_trans ?_
      (le_mppHellinger_hawkesFactor hμ hh hμ1 hμtop hhtop hω.1 hω.2.1 hω.2.2))
    rw [ENNReal.top_mul hA, top_add]
  · have hKm := measurable_hawkesExcitationHellinger (ν := ν) hh
    have hNK : ν {z' | hawkesExcitationHellinger ν h z' ≠ 0} ≠ 0 := by
      intro h0
      apply hb
      rw [ae_iff]
      refine measure_mono_null (fun z' hz' => ?_) h0
      simp only [mem_ofPred_eq] at hz' ⊢
      intro hK0
      apply hz'
      have hKz : Measurable fun q : ℝ≥0∞ × E =>
          ENNReal.ofReal ((√(1 + (h (q.1, q.2, z')).toReal) - 1) ^ 2) := by fun_prop
      rw [hawkesExcitationHellinger, lintegral_eq_zero_iff hKz] at hK0
      rw [lintegral_eq_zero_iff (hhz z')]
      filter_upwards [hK0] with q hq
      exact (ofReal_sqrt_one_add_toReal_sub_one_sq_eq_zero_iff (hhtop _)).1 hq
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ν {z' | (m : ℝ≥0∞)⁻¹ < hawkesExcitationHellinger ν h z'} ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hNK
      refine measure_mono_null (fun z' hz' => ?_) (measure_iUnion_null hall)
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hz'
      exact mem_iUnion.2 ⟨k, hk⟩
    set δ : ℝ≥0∞ := (m : ℝ≥0∞)⁻¹ with hδdef
    have hδ : δ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m)
    set B' : Set E := {z' | δ < hawkesExcitationHellinger ν h z'} with hB'def
    have hB' : MeasurableSet B' := measurableSet_lt measurable_const hKm
    have hp : (ENNReal.expNeg (ν univ) : ℝ≥0∞) * ν B' ≠ 0 :=
      mul_ne_zero (ENNReal.coe_ne_zero.2 (by
        rw [Ne, ENNReal.expNeg_eq_zero_iff]; exact measure_ne_top ν univ)) hm
    have hfreq := ae_frequently_mem_mppLaw (G := poissonMPPKernel ν z₀)
      (μ₀ := Measure.dirac (0, z₀)) (MeasurableSet.univ.prod hB') hp fun n x hx => by
        rw [poissonMPPKernel_apply]
        exact mul_le_poissonNextKernel_univ_prod z₀ hx hB'
    filter_upwards [hgood, hfreq] with ω hω hfr
    have hf := hfr hω.2.1
    refine eq_top_iff.2 (le_trans ?_
      (le_mppHellinger_hawkesFactor hμ hh hμ1 hμtop hhtop hω.1 hω.2.1 hω.2.2))
    refine le_trans ?_ le_add_self
    have hinf : Set.Infinite {i : ℕ | seqMark (i + 1) ω ∈ B'} := by
      refine Nat.frequently_atTop_iff_infinite.1 (frequently_atTop.2 fun a => ?_)
      obtain ⟨b, hb, hPb⟩ := frequently_atTop.1 hf (a + 1)
      refine ⟨b - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]
      exact hPb.2
    have := hinf.to_subtype
    calc (⊤ : ℝ≥0∞) = ∑' _ : {i : ℕ | seqMark (i + 1) ω ∈ B'}, δ :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hδ).symm
      _ ≤ ∑' i : {i : ℕ | seqMark (i + 1) ω ∈ B'},
            hawkesExcitationHellinger ν h (seqMark (i + 1) ω) :=
          tsum_le_tsum fun i => i.property.le
      _ ≤ ∑' i, hawkesExcitationHellinger ν h (seqMark (i + 1) ω) :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun i => hawkesExcitationHellinger ν h (seqMark (i + 1) ω))

end HawkesPoisson

/-! ### Hawkes laws on the half-line -/

section HalfLine

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {ν : Measure E}
  [IsFiniteMeasure ν] {μ : E → ℝ≥0∞} {h : ℝ≥0∞ × E × E → ℝ≥0∞}

omit [StandardBorelSpace E] [Nonempty E] in
/-- **A Hawkes factor with no excitation has zero Hellinger integral almost surely**, under any
law whose kernels are absolutely continuous with respect to the Poisson kernels (the Poisson
law, or a Girsanov transform of it): if `μ = 1` `ν`-almost everywhere and
`∫∫ h(s, z, z') ds ν(dz) = 0` for `ν`-almost every parent mark `z'`, then `H_∞ = 0` almost
surely, since the marks avoid `ν`-null sets. -/
theorem ae_mppHellinger_hawkesFactor_eq_zero {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
    [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (z₀ : E)
    (hG : ∀ n x, G n x ≪ poissonMPPKernel ν z₀ n x) (hμ : Measurable μ) (hh : Measurable h)
    (hμ1 : ∀ z, 1 ≤ μ z) (hμν : ∀ᵐ z ∂ν, μ z = 1)
    (hhν : ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0) :
    ∀ᵐ ω ∂(mppLaw G μ₀), mppHellinger ν (hawkesFactor μ h) ω = 0 := by
  have hm : Measurable fun z' => ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) := by fun_prop
  set N : Set E := {z' | ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≠ 0} with hNdef
  have hN : MeasurableSet N := (hm (measurableSet_singleton 0)).compl
  have hνN : ν N = 0 := ae_iff.1 hhν
  filter_upwards [ae_seqMark_notMem_mppLaw (G := G) (μ₀ := μ₀) hN fun n x => hG n x (by
    rw [poissonMPPKernel_apply]
    exact poissonNextKernel_Iio_top_prod_eq_zero z₀ _ hN hνN)] with ω hω
  exact mppHellinger_hawkesFactor_eq_zero hμ hh hμ1 hμν fun i hi => not_not.1 (hω i hi)

/-- **The subcritical Hawkes law does not explode**, in the form used by
`MarkedPointProcessHellingerUnbounded`: for every `t`, almost surely `t < Tₙ` for some `n`. -/
theorem ae_exists_lt_seqTime_mppLaw_hawkesFactor (z₀ : E) (hμ : Measurable μ) (hh : Measurable h)
    (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (t : ℝ≥0) :
    ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
      (Measure.dirac (0, z₀))), ∃ n, (t : ℝ≥0∞) < seqTime n ω := by
  have hcount := ae_exists_count_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc
    (τ := (t : ℝ)) t.val_nonneg
  filter_upwards [hcount, ae_mem_mppIncreasing_mppLaw_girsanovKernel z₀
    (measurable_hawkesFactor hμ hh), ae_seqTime_zero_eq_zero_mppLaw
      ((ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 rfl)]
    with ω h1 h2 h3
  obtain ⟨n, hn⟩ := (exists_lt_iff_exists_count (monotone_of_mem_mppIncreasing (T := cutTime)
    fun k => cutTime_increasing ω k) _).2 h1
  rw [cutTime_eq h2 h3, ENNReal.ofReal_coe_nnreal] at hn
  exact ⟨n, hn⟩

end HalfLine

end ProbabilityTheory.MarkedPointProcess
