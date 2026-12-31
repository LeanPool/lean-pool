/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHawkesHalfLine

/-!
# Hawkes processes on the half-line, every baseline

**For every subcritical linear Hawkes factor, `Pᴴ ≪ P` on `𝓕_∞` iff `Pᴴ ~ P` on `𝓕_∞` iff
`μ = 1` `ν`-a.e. and `h(·, ·, z') = 0` a.e. for `ν`-a.e. `z'`; otherwise `Pᴴ ⟂ P` on `𝓕_∞` and
`E_P[Λ] = 0`**, where `P` is the Poisson law and `Λ = dPᴴ/dP` on `𝓕_∞`. The class is that of
`MarkedPointProcessHawkesHalfLine` without `μ ≥ 1`: `μ`, `h` measurable and finite-valued,
`0 < ∫ μ dν < ∞`, and the branching ratio `∫∫ h(s, z, z') ds ν(dz) ≤ c < 1` for every parent
mark `z'`. So a non-trivial Hawkes law, whatever its baseline (below the reference rate, above
it, or mixed), is singular to the Poisson law on the half-line, although `E_P[L_τ] = 1` on every
finite horizon `τ`. The proof uses Jacod (1979), Theorem 8.35 and Corollary 8.37, through
`MarkedPointProcessHellingerUnbounded`.

## Setting and conventions

As in `MarkedPointProcessHawkesHalfLine`: lean-pool's canonical space `ℕ → [0, ∞] × E` (finite
activity, natural filtration), `E` standard Borel and nonempty, `ν` finite,
`P = mppLaw (poissonMPPKernel ν z₀) (dirac (0, z₀))` the Poisson process with mark intensity `ν`,
and `Pᴴ` the law of the Girsanov kernels of `hawkesFactor μ h`,
`ψ_t(z) = μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)`. The time-zero seed gives no excitation.
Here `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` for `t ∈ ℝ≥0`, and `H_∞ = ∫_{(T₀, ∞] × E} (√ψ - 1)² dt ν(dz)`
is `mppHellinger`. The Markov property of the Girsanov kernels is an instance hypothesis.
`MarkedPointProcessHawkesHalfLine` keeps the Hellinger integral for `μ ≥ 1`
(`ae_mppHellinger_hawkesFactor_eq_top_of_one_le`), used here for the baseline `1`.

## Main results

* `ae_mppHellinger_hawkesFactor_eq_top`: `H_∞ = ∞` `P`-a.s. unless `μ = 1` a.e. and the
  excitation vanishes, in three cases: `ν{μ < 1} > 0`
  (`ae_mppHellinger_hawkesFactor_eq_top_of_lt_one`), `ν{μ > 1} > 0`
  (`mppHellinger_hawkesFactor_eq_top_of_one_lt`, along every path), and `μ = 1` a.e. with
  `h ≠ 0` (case (b) of `MarkedPointProcessHawkesHalfLine`, through
  `mppHellinger_hawkesFactor_congr`).
* `trim_iSup_mppLaw_hawkesFactor_mutuallySingular`: `Pᴴ ⟂ P` on `𝓕_∞`;
  `lintegral_rnDeriv_trim_iSup_mppLaw_hawkesFactor_eq_zero`: `E_P[dPᴴ/dP |_{𝓕_∞}] = 0`;
  `tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt_hawkesFactor`: `E_P[√Lₙ] → 0`.
* `lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one_and_not_absolutelyContinuous`: in one
  statement, `E_P[L_τ] = 1` for every finite `τ`, `E_P[Λ] = 0` on `𝓕_∞`, and `¬ Pᴴ ≪ P` on
  `𝓕_∞`.
* `girsanovKernel_hawkesFactor_absolutelyContinuous_iff`,
  `girsanovKernel_hawkesFactor_equivalent_iff`: the characterisation above.
* Tools: `ae_frequently_mem_of_frequently_mem_mppLaw` (a conditional Borel–Cantelli lemma with
  history-dependent good sets), `measure_not_frequently_le` (reverse Fatou for events),
  `lintegral_poissonNextKernel`, `lintegral_poissonNextKernel_eq_shift` (the next Poisson point,
  explicitly, and its time homogeneity), `lintegral_mppLagSum_le` (a renewal bound for sums over
  the past points), `lintegral_mppLagSum_hawkesWindowMass_le`,
  `sub_le_setLIntegral_hawkesFactor_window`, `girsanovKernel_poissonMPPKernel_hawkesFactor_congr`
  (the kernels see `μ` only up to `ν`-null sets).

## Proofs

**Below the reference rate.** Let `A = {μ ≤ 1 - δ}` with `ν(A) > 0`. Where the excitation is at
most `δ / 2`, `ψ ≤ 1 - δ / 2` on `A` and `(√ψ - 1)² ≥ δ² / 16`; in general
`(√ψ - 1)² ≥ δ² / 16 - (δ / 8) e` with `e = ψ - μ` (`sub_mul_le_sqrt_add_sub_one_sq`). No pointwise
bound holds for all times, since the excitation can bring `ψ` to `1`. The proof uses long gaps.
After the `n`-th point, let `Rₙ = ∑_{1 ≤ i ≤ n} w(Tₙ - Tᵢ, Zᵢ)` be the mass of the excitation of
the past points over the window `(Tₙ + L, Tₙ + L + 1] × A`, with
`w(u, z') = ∫_{(u + L, u + L + 1] × A} h(s, z, z') ds ν(dz)` (`hawkesWindowMass`).
1. *Renewal bound.* Under `P`, `E Rₙ ≤ C(L) = (1 / ν(E) + 1) ∫∫_{(L, ∞) × E} h ds ν(dz) ν(dz')`
   for every `n`. With `𝒫 f(u) = E f(u + τ)`, `τ` the Poisson waiting time, the function
   `g = w + ν(E) Ω`, `Ω(u) = ∫_{(u, ∞)} w`, satisfies `w + 𝒫 g ≤ g`: this uses only
   the density `ν(E) P(τ ≥ r)` of `τ` and `P(τ < r) = 1 - P(τ ≥ r)`. An induction on `n` in which
   `(f, g)` becomes `(𝒫 f, 𝒫 g)` gives `E ∑ f(Tₙ - Tᵢ, Zᵢ) ≤ E g(0, Z)`. The tail `C(L)` tends to
   `0` by dominated convergence, since `h` is integrable in time.
2. *Long gaps.* Whatever the past, the next gap exceeds `L + 1` with probability
   `e^{-(L + 1) ν(E)}`. On that event the window lies in `(Tₙ, Tₙ₊₁]`, where `ψ` is `μ` plus the
   excitation of the points `1, …, n`, and its contribution to `H_∞` is at least
   `(δ² / 16) ν(A) - (δ / 8) Rₙ ≥ δ² ν(A) / 32` when `Rₙ ≤ η = δ ν(A) / 4`.
3. *Borel–Cantelli.* By Markov's inequality `P(Rₙ > η) ≤ C(L) / η` for every `n`, so `Rₙ ≤ η`
   infinitely often with probability at least `1 - C(L) / η`. On that event, a.s., a long gap
   follows a good history infinitely often (`ae_frequently_mem_of_frequently_mem_mppLaw`: the
   weight `r^{-#good} 1{no hit}`, `r = 1 - e^{-(L + 1) ν(E)}`, has mean at most `1`). The windows
   are disjoint, so `H_∞ = ∞`. Hence `P(H_∞ < ∞) ≤ C(L) / η → 0`.

**Above the reference rate.** On `{μ > 1}`, `ψ ≥ μ > 1` at every time, so
`H_∞ ≥ ∞ · ∫_{μ > 1} (√μ - 1)² dν = ∞`.

**Baseline `1` almost everywhere.** The Girsanov kernels, hence the laws, and the Hellinger
integrals along every path, do not change when `μ` changes on a `ν`-null set: the Poisson kernels
do not charge `[0, ∞) × N` for `ν(N) = 0`. So the bounds of `MarkedPointProcessHawkesHalfLine`
apply with baseline `1`: `H_∞ = ∞` `P`-a.s. if the excitation does not vanish, and `H_∞ = 0`
under both laws if it does, whence `Pᴴ ~ P` (the criteria of
`MarkedPointProcessHellingerUnbounded`, with the factor `ψ ≥ 1 > 0` of the baseline `1`).

The criteria of `MarkedPointProcessHellingerUnbounded` conclude: `H_∞ = ∞` `P`-a.s. gives `Pᴴ ⟂ P`
(`IsMPPLocallyFinite.trim_iSup_mppLaw_girsanovKernel_mutuallySingular`, no bound on the factor),
and `Pᴴ ⟂ P` excludes `Pᴴ ≪ P`.

## Limits

* The singularity is shown under `P`; `H_∞ = ∞` `Pᴴ`-a.s. is not shown separately.
* `μ` and `h` are finite-valued (the case `μ > 1` uses it). Finite activity only.
* The class keeps the branching bound by column sums (`∫∫ h ds ν(dz) ≤ c < 1` for every parent
  mark), which implies the spectral-radius condition of stability and is stronger than it.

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

/-! ### A conditional Borel–Cantelli lemma with good histories -/

section Frequently

variable {E : Type*} [MeasurableSpace E]
  {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)]
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- **One step of the law**: `E[F(Yₙ, next)] = E[∫ F(Yₙ, q) Gₙ(Yₙ, dq)]`. -/
theorem lintegral_mppHist_mppNext_mppLaw (n : ℕ)
    {F : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) ∂(mppLaw G μ₀) =
      ∫⁻ ω, ∫⁻ q, F (mppHist seqTime seqMark n ω, q) ∂(G n (mppHist seqTime seqMark n ω))
        ∂(mppLaw G μ₀) := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark n
  rw [← lintegral_map hF (hY.prodMk hW), map_mppHist_mppNext_mppLaw,
    Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' hY]

open Classical in
/-- The factor of one step of `avoidWeight`: `r⁻¹` when the history `x` is good, `0` when the
next point `q` hits, `1` otherwise, and `1` before the step `m`. -/
private noncomputable def avoidStep (Good : ∀ n, Set (Fin (n + 1) → ℝ≥0∞ × E))
    (S : ∀ n, Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E))) (m : ℕ) (r : ℝ≥0∞) (n : ℕ)
    (x : Fin (n + 1) → ℝ≥0∞ × E) (q : ℝ≥0∞ × E) : ℝ≥0∞ :=
  if m ≤ n then (if x ∈ Good n then r⁻¹ else 1) * (if (x, q) ∈ S n then 0 else 1) else 1

/-- The product of the factors `avoidStep` along a history. -/
private noncomputable def avoidWeight (Good : ∀ n, Set (Fin (n + 1) → ℝ≥0∞ × E))
    (S : ∀ n, Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E))) (m : ℕ) (r : ℝ≥0∞) :
    ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞
  | 0, _ => 1
  | n + 1, x => avoidWeight Good S m r n (Fin.init x) *
      avoidStep Good S m r n (Fin.init x) (x (Fin.last (n + 1)))

section AvoidWeight

variable {Good : ∀ n, Set (Fin (n + 1) → ℝ≥0∞ × E)}
  {S : ∀ n, Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E))} {m : ℕ} {r : ℝ≥0∞}

private theorem measurable_avoidStep (hGood : ∀ n, MeasurableSet (Good n))
    (hS : ∀ n, MeasurableSet (S n)) (n : ℕ) :
    Measurable (Function.uncurry (avoidStep Good S m r n)) := by
  unfold avoidStep
  split_ifs
  · exact (Measurable.ite ((hGood n).preimage measurable_fst) measurable_const
      measurable_const).mul (Measurable.ite (hS n) measurable_const measurable_const)
  · exact measurable_const

private theorem measurable_avoidWeight (hGood : ∀ n, MeasurableSet (Good n))
    (hS : ∀ n, MeasurableSet (S n)) : ∀ n, Measurable (avoidWeight Good S m r n)
  | 0 => measurable_const
  | n + 1 => by
    have hinit : Measurable fun x : Fin (n + 2) → ℝ≥0∞ × E => Fin.init x :=
      Measurable.of_eval fun i => measurable_pi_apply (Fin.castSucc i)
    exact ((measurable_avoidWeight hGood hS n).comp hinit).mul
      ((measurable_avoidStep hGood hS n).comp (hinit.prodMk (measurable_pi_apply _)))

omit [MeasurableSpace E] in
private theorem avoidWeight_mppHist (ω : ℕ → ℝ≥0∞ × E) : ∀ n,
    avoidWeight Good S m r n (mppHist seqTime seqMark n ω) =
      ∏ j ∈ Finset.range n, avoidStep Good S m r j (mppHist seqTime seqMark j ω)
        (mppNext seqTime seqMark j ω)
  | 0 => by simp [avoidWeight]
  | n + 1 => by
    rw [Finset.prod_range_succ, ← avoidWeight_mppHist ω n, avoidWeight, mppHist_succ,
      Fin.init_snoc, Fin.snoc_last]

open Classical in
private theorem lintegral_avoidStep_le (hS : ∀ n, MeasurableSet (S n)) {p : ℝ≥0∞}
    (hr : r = 1 - p) (hG : ∀ n x, x ∈ Good n → p ≤ G n x {q | (x, q) ∈ S n}) (n : ℕ)
    (x : Fin (n + 1) → ℝ≥0∞ × E) :
    ∫⁻ q, avoidStep Good S m r n x q ∂(G n x) ≤ 1 := by
  have hSx : MeasurableSet {q | (x, q) ∈ S n} := measurable_prodMk_left (hS n)
  unfold avoidStep
  split_ifs with hmn hx
  · have hind : (fun q => r⁻¹ * (if (x, q) ∈ S n then 0 else 1)) =
        fun q => r⁻¹ * {q | (x, q) ∈ S n}ᶜ.indicator 1 q := by
      funext q
      by_cases hq : (x, q) ∈ S n <;> simp [hq]
    rw [hind, lintegral_const_mul _ (measurable_one.indicator hSx.compl),
      lintegral_indicator_one hSx.compl, prob_compl_eq_one_sub hSx]
    calc r⁻¹ * (1 - G n x {q | (x, q) ∈ S n}) ≤ r⁻¹ * r := by
          rw [hr]
          gcongr
          exact hG n x hx
      _ ≤ 1 := ENNReal.inv_mul_le_one r
  · simp only [one_mul]
    refine (lintegral_mono fun q => ?_).trans_eq (lintegral_one.trans measure_univ)
    split_ifs <;> simp
  · simp

private theorem lintegral_avoidWeight_le (hGood : ∀ n, MeasurableSet (Good n))
    (hS : ∀ n, MeasurableSet (S n)) {p : ℝ≥0∞} (hr : r = 1 - p)
    (hG : ∀ n x, x ∈ Good n → p ≤ G n x {q | (x, q) ∈ S n}) : ∀ n,
    ∫⁻ ω, avoidWeight Good S m r n (mppHist seqTime seqMark n ω) ∂(mppLaw G μ₀) ≤ 1
  | 0 => by simp [avoidWeight]
  | n + 1 => by
    have hW := measurable_avoidWeight (m := m) (r := r) hGood hS n
    have hT := measurable_avoidStep (m := m) (r := r) hGood hS n
    have heq : ∀ ω, avoidWeight Good S m r (n + 1) (mppHist seqTime seqMark (n + 1) ω) =
        (fun p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
          avoidWeight Good S m r n p.1 * avoidStep Good S m r n p.1 p.2)
          (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) := fun ω => by
      rw [avoidWeight, mppHist_succ, Fin.init_snoc, Fin.snoc_last]
    simp_rw [heq]
    rw [lintegral_mppHist_mppNext_mppLaw (F := fun p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      avoidWeight Good S m r n p.1 * avoidStep Good S m r n p.1 p.2) n
      ((hW.comp measurable_fst).mul hT)]
    calc ∫⁻ ω, ∫⁻ q, avoidWeight Good S m r n (mppHist seqTime seqMark n ω) *
          avoidStep Good S m r n (mppHist seqTime seqMark n ω) q
            ∂(G n (mppHist seqTime seqMark n ω)) ∂(mppLaw G μ₀)
        ≤ ∫⁻ ω, avoidWeight Good S m r n (mppHist seqTime seqMark n ω) ∂(mppLaw G μ₀) := by
          refine lintegral_mono fun ω => ?_
          rw [lintegral_const_mul _ (show Measurable fun q =>
            avoidStep Good S m r n (mppHist seqTime seqMark n ω) q from
              hT.comp measurable_prodMk_left)]
          exact mul_le_of_le_one_right' (lintegral_avoidStep_le hS hr hG n _)
      _ ≤ 1 := lintegral_avoidWeight_le hGood hS hr hG n

end AvoidWeight

/-- If `P` holds frequently, then for every `m` and `k` some `range n` contains at least `k`
indices `j ≥ m` with `P j`. -/
theorem exists_le_card_filter_of_frequently {P : ℕ → Prop} [DecidablePred P]
    (h : ∃ᶠ n in atTop, P n) (m : ℕ) : ∀ k, ∃ n,
      k ≤ ((Finset.range n).filter fun j => m ≤ j ∧ P j).card
  | 0 => ⟨0, Nat.zero_le _⟩
  | k + 1 => by
    obtain ⟨n, hn⟩ := exists_le_card_filter_of_frequently h m k
    obtain ⟨j, hj, hPj⟩ := frequently_atTop.1 h (max n m)
    refine ⟨j + 1, ?_⟩
    have hjn : j ∉ (Finset.range n).filter fun j => m ≤ j ∧ P j := by
      simp only [Finset.mem_filter, Finset.mem_range, not_and]
      intro hjn
      omega
    calc k + 1 ≤ (insert j ((Finset.range n).filter fun j => m ≤ j ∧ P j)).card := by
          rw [Finset.card_insert_of_notMem hjn]
          omega
      _ ≤ _ := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hi ⊢
          rcases hi with rfl | ⟨hi, hmi, hPi⟩
          · exact ⟨by omega, by omega, hPj⟩
          · exact ⟨by omega, hmi, hPi⟩

/-- **Infinitely many hits after infinitely many good histories**, a conditional Borel–Cantelli
lemma for marked point processes. Let `Goodₙ` be measurable sets of histories and `Sₙ`
measurable sets of (history, next point). If `Gₙ(x)` gives mass at least `p > 0` to the section
of `Sₙ` at every good history `x`, then almost surely, if the history is good infinitely often,
then the pair (history, next point) falls in `Sₙ` infinitely often. -/
theorem ae_frequently_mem_of_frequently_mem_mppLaw
    {Good : ∀ n, Set (Fin (n + 1) → ℝ≥0∞ × E)} (hGood : ∀ n, MeasurableSet (Good n))
    {S : ∀ n, Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E))} (hS : ∀ n, MeasurableSet (S n))
    {p : ℝ≥0∞} (hp : p ≠ 0) (hG : ∀ n x, x ∈ Good n → p ≤ G n x {q | (x, q) ∈ S n}) :
    ∀ᵐ ω ∂(mppLaw G μ₀), (∃ᶠ n in atTop, mppHist seqTime seqMark n ω ∈ Good n) →
      ∃ᶠ n in atTop, (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) ∈ S n := by
  classical
  set r : ℝ≥0∞ := 1 - p with hr
  have hr1 : r < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp
  set hist := fun n (ω : ℕ → ℝ≥0∞ × E) => mppHist seqTime seqMark n ω
  set next := fun n (ω : ℕ → ℝ≥0∞ × E) => mppNext seqTime seqMark n ω
  -- the bad event after `m`
  have hbad : ∀ m : ℕ, mppLaw G μ₀ {ω | (∃ᶠ n in atTop, hist n ω ∈ Good n) ∧
      ∀ n, m ≤ n → (hist n ω, next n ω) ∉ S n} = 0 := by
    intro m
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr1)
      fun k => ?_) bot_le
    set D : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun n => {ω | k ≤ ((Finset.range n).filter
      fun j => m ≤ j ∧ hist j ω ∈ Good j).card ∧ ∀ n, m ≤ n → (hist n ω, next n ω) ∉ S n}
      with hD
    have hmono : Monotone D := fun a b hab ω hω => ⟨hω.1.trans (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hab))), hω.2⟩
    have hsub : {ω | (∃ᶠ n in atTop, hist n ω ∈ Good n) ∧
        ∀ n, m ≤ n → (hist n ω, next n ω) ∉ S n} ⊆ ⋃ n, D n := fun ω ⟨hf, hno⟩ => by
      obtain ⟨n, hn⟩ := exists_le_card_filter_of_frequently hf m k
      exact mem_iUnion.2 ⟨n, hn, hno⟩
    have hDle : ∀ n, mppLaw G μ₀ (D n) ≤ r ^ k := fun n => by
      have hWm := (measurable_avoidWeight (m := m) (r := r) hGood hS n).comp
        (measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n)
      have hsubW : D n ⊆ {ω | (r ^ k)⁻¹ ≤ avoidWeight Good S m r n (hist n ω)} := by
        intro ω ⟨hk, hno⟩
        simp only [mem_ofPred_eq]
        rw [avoidWeight_mppHist]
        have hstep : ∀ j ∈ Finset.range n, avoidStep Good S m r j (hist j ω) (next j ω) =
            if m ≤ j ∧ hist j ω ∈ Good j then r⁻¹ else 1 := fun j _ => by
          unfold avoidStep
          by_cases hmj : m ≤ j
          · simp only [hmj, true_and, ↓reduceIte, hno j hmj, mul_one]
          · simp only [hmj, false_and, ↓reduceIte]
        rw [Finset.prod_congr rfl hstep, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, ENNReal.inv_pow]
        exact pow_le_pow_right₀ (ENNReal.one_le_inv.2 hr1.le) hk
      have hpow : (r ^ k)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top
        (hr1.trans ENNReal.one_lt_top).ne)
      calc mppLaw G μ₀ (D n) ≤ mppLaw G μ₀ {ω | (r ^ k)⁻¹ ≤ avoidWeight Good S m r n (hist n ω)} :=
            measure_mono hsubW
        _ ≤ ((r ^ k)⁻¹)⁻¹ := by
            rw [ENNReal.le_inv_iff_mul_le, mul_comm]
            exact (mul_meas_ge_le_lintegral₀ hWm.aemeasurable _).trans
              (lintegral_avoidWeight_le hGood hS hr hG n)
        _ = r ^ k := inv_inv _
    calc mppLaw G μ₀ {ω | (∃ᶠ n in atTop, hist n ω ∈ Good n) ∧
          ∀ n, m ≤ n → (hist n ω, next n ω) ∉ S n} ≤ mppLaw G μ₀ (⋃ n, D n) := measure_mono hsub
      _ = ⨆ n, mppLaw G μ₀ (D n) := hmono.measure_iUnion
      _ ≤ r ^ k := iSup_le hDle
  have h := measure_iUnion_null hbad
  rw [measure_eq_zero_iff_ae_notMem] at h
  filter_upwards [h] with ω hω hfreq
  by_contra hnot
  rw [not_frequently, eventually_atTop] at hnot
  obtain ⟨m, hm⟩ := hnot
  exact hω (mem_iUnion.2 ⟨m, hfreq, hm⟩)

end Frequently

/-- **Reverse Fatou for events**: if `P(Bₙᶜ) ≤ ε` for every `n`, then the probability that `Bₙ`
holds only finitely often is at most `ε`. -/
theorem measure_not_frequently_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℕ → Set Ω} {ε : ℝ≥0∞} (h : ∀ n, P (B n)ᶜ ≤ ε) :
    P {ω | ¬ ∃ᶠ n in atTop, ω ∈ B n} ≤ ε := by
  have hset : {ω | ¬ ∃ᶠ n in atTop, ω ∈ B n} = ⋃ m, ⋂ n ∈ Ici m, (B n)ᶜ := by
    ext ω
    simp [not_frequently, eventually_atTop]
  have hmono : Monotone fun m => ⋂ n ∈ Ici m, (B n)ᶜ := fun a b hab ω hω => by
    simp only [mem_iInter, mem_Ici] at hω ⊢
    exact fun n hn => hω n (hab.trans hn)
  rw [hset, hmono.measure_iUnion]
  exact iSup_le fun m => (measure_mono (biInter_subset_of_mem (mem_Ici.2 le_rfl))).trans (h m)

/-! ### The waiting times of the Poisson process and a renewal bound -/

section PoissonRenewal

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]

/-- **The law of the next point of a Poisson process, explicitly**: after a point at a finite
time `s`, with `ν(E) > 0`, the next point has density `e^{-(t - s) ν(E)}` on `(s, ∞) × E` with
respect to `dt ν(dz)`. -/
theorem lintegral_poissonNextKernel (hν : ν univ ≠ 0) (z₀ : E) {s : ℝ≥0∞} (hs : s < ⊤)
    {F : ℝ≥0∞ × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(poissonNextKernel ν z₀ s) = ∫⁻ q, (if s < q.1 then
      (ENNReal.expNeg ((q.1 - s) * ν univ) : ℝ≥0∞) * F q else 0) ∂(ennvolume.prod ν) := by
  have h0 : hazardSurvival (poissonHazard ν s) ⊤ = 0 := by
    rw [hazardSurvival, poissonHazard_Iio_prod, ENNReal.top_sub hs.ne, ENNReal.top_mul hν]
    simp
  have hS : ∀ t, hazardSurvival (poissonHazard ν s) t =
      (ENNReal.expNeg ((t - s) * ν univ) : ℝ≥0∞) := fun t => by
    rw [hazardSurvival, poissonHazard_Iio_prod]
  rw [poissonNextKernel_apply, hazardLaw, lintegral_add_measure, lintegral_smul_measure, h0,
    zero_smul, add_zero, lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun q : ℝ≥0∞ × E => hazardSurvival (poissonHazard ν s) q.1 from
        (measurable_hazardSurvival _).comp measurable_fst) hF]
  simp only [Pi.mul_apply, hS]
  rw [poissonHazard, ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine lintegral_congr fun q => ?_
  by_cases hq : s < q.1
  · rw [indicator_of_mem (mk_mem_prod (mem_Ioi.2 hq) (mem_univ _))]
    simp only [hq, ↓reduceIte]
  · rw [indicator_of_notMem (fun h => hq (mem_prod.1 h).1)]
    simp only [hq, ↓reduceIte]

/-- **The Poisson process forgets its past**: after a point at a finite time `s`, the next point
is `s` plus the first point after `0`. -/
theorem lintegral_poissonNextKernel_eq_shift (hν : ν univ ≠ 0) (z₀ : E) {s : ℝ≥0∞} (hs : s < ⊤)
    {F : ℝ≥0∞ × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(poissonNextKernel ν z₀ s) =
      ∫⁻ q, F (s + q.1, q.2) ∂(poissonNextKernel ν z₀ 0) := by
  have hF' : Measurable fun q : ℝ≥0∞ × E => F (s + q.1, q.2) :=
    hF.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  rw [lintegral_poissonNextKernel hν z₀ hs hF,
    lintegral_poissonNextKernel hν z₀ ENNReal.zero_lt_top hF']
  have hφ : Measurable fun q : ℝ≥0∞ × E => if 0 < q.1 then
      (ENNReal.expNeg ((q.1 - 0) * ν univ) : ℝ≥0∞) * F (s + q.1, q.2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_fst.sub_const 0).mul_const _))).mul hF') measurable_const
  rw [← lintegral_ennvolume_prod_shift hφ hs.ne]
  refine lintegral_congr fun q => ?_
  by_cases hq : s < q.1
  · simp only [hq, ↓reduceIte, tsub_pos_of_lt hq, tsub_zero, add_tsub_cancel_of_le hq.le]
  · simp only [hq, ↓reduceIte]

/-- The sum `∑_{1 ≤ i ≤ n} f(tₙ - tᵢ, zᵢ)` along a history `((tᵢ, zᵢ))_{i ≤ n}`: the lags of the
points `1, …, n` seen from the last one, with their marks. The initial point is not counted. -/
noncomputable def mppLagSum (f : ℝ≥0∞ × E → ℝ≥0∞) (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    ℝ≥0∞ :=
  ∑ i : Fin n, f ((x (Fin.last n)).1 - (x i.succ).1, (x i.succ).2)

omit [IsFiniteMeasure ν] in
theorem measurable_mppLagSum {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (mppLagSum f n) :=
  Finset.measurable_sum _ fun _ _ => hf.comp
    ((((measurable_pi_apply _).fst).sub (measurable_pi_apply _).fst).prodMk
      (measurable_pi_apply _).snd)

variable (ν) in
/-- **One Poisson waiting time added to the lag**: `(𝒫 f)(u, z') = E f(u + τ, z')`, with `τ` the
time of the first point after `0` of the Poisson process of mark intensity `ν`. -/
noncomputable def poissonLagStep (z₀ : E) (f : ℝ≥0∞ × E → ℝ≥0∞) (p : ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∫⁻ q, f (p.1 + q.1, p.2) ∂(poissonNextKernel ν z₀ 0)

theorem measurable_poissonLagStep (z₀ : E) {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (poissonLagStep ν z₀ f) :=
  (hf.comp ((measurable_fst.fst.add measurable_snd.fst).prodMk measurable_fst.snd)
    : Measurable fun x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) => f (x.1.1 + x.2.1, x.1.2)).lintegral_prod_right'

/-- **One step of the lag sum**: after a history `x` with increasing finite times, integrating
over the next Poisson point adds one waiting time to every lag, and a new lag `0`. -/
theorem lintegral_mppLagSum_snoc (hν : ν univ ≠ 0) (z₀ : E) {f : ℝ≥0∞ × E → ℝ≥0∞}
    (hf : Measurable f) {n : ℕ} {x : Fin (n + 1) → ℝ≥0∞ × E}
    (hx : ∀ i, (x i).1 ≤ (x (Fin.last n)).1) (hxt : (x (Fin.last n)).1 < ⊤) :
    ∫⁻ q, mppLagSum f (n + 1) (Fin.snoc (α := fun _ => ℝ≥0∞ × E) x q)
        ∂(poissonNextKernel ν z₀ (x (Fin.last n)).1) =
      mppLagSum (poissonLagStep ν z₀ f) n x + ∫⁻ q, f (0, q.2) ∂(poissonNextKernel ν z₀ 0) := by
  set s := (x (Fin.last n)).1 with hs
  have hsum : ∀ q : ℝ≥0∞ × E, mppLagSum f (n + 1) (Fin.snoc (α := fun _ => ℝ≥0∞ × E) x q) =
      ∑ i : Fin n, f (q.1 - (x i.succ).1, (x i.succ).2) + f (0, q.2) := fun q => by
    rw [mppLagSum, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.succ_last, Fin.succ_castSucc, Fin.snoc_castSucc, tsub_self]
  simp_rw [hsum]
  have hmi : ∀ i : Fin n, Measurable fun q : ℝ≥0∞ × E => f (q.1 - (x i.succ).1, (x i.succ).2) :=
    fun _ => hf.comp ((measurable_fst.sub_const _).prodMk measurable_const)
  have h0 : Measurable fun q : ℝ≥0∞ × E => f (0, q.2) :=
    hf.comp (measurable_const.prodMk measurable_snd)
  rw [lintegral_add_right _ h0, lintegral_finsetSum _ fun i _ => hmi i, mppLagSum,
    lintegral_poissonNextKernel_eq_shift hν z₀ hxt h0]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_poissonNextKernel_eq_shift hν z₀ hxt (hmi i), poissonLagStep]
  refine lintegral_congr fun q => ?_
  simp only
  rw [ENNReal.sub_add_eq_add_sub (hx i.succ) ((hx i.succ).trans_lt hxt).ne]

/-- **A renewal bound for the Poisson process.** Let `g` be a supersolution, `f + 𝒫 g ≤ g`, where
`𝒫` adds one Poisson waiting time to the lag (`poissonLagStep`). Under the Poisson law started at
`(0, z₀)`, `E[∑_{1 ≤ i ≤ n} f(Tₙ - Tᵢ, Zᵢ)] ≤ E[g(0, Z)]` for every `n`, where `Z` is the mark of
the first point. The proof is an induction on `n` in which `(f, g)` becomes `(𝒫 f, 𝒫 g)`. -/
theorem lintegral_mppLagSum_le (hν : ν univ ≠ 0) (z₀ : E) (n : ℕ) {f g : ℝ≥0∞ × E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ p, f p + poissonLagStep ν z₀ g p ≤ g p) :
    ∫⁻ ω, mppLagSum f n (mppHist seqTime seqMark n ω)
        ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))) ≤
      ∫⁻ q, g (0, q.2) ∂(poissonNextKernel ν z₀ 0) := by
  induction n generalizing f g with
  | zero => simp [mppLagSum]
  | succ n ih =>
    have hgood := ae_mppLaw_poissonMPPKernel_dirac hν z₀
    have hPf := measurable_poissonLagStep (ν := ν) z₀ hf
    have hPg := measurable_poissonLagStep (ν := ν) z₀ hg
    have hstep : ∀ p, poissonLagStep ν z₀ f p + poissonLagStep ν z₀ (poissonLagStep ν z₀ g) p ≤
        poissonLagStep ν z₀ g p := fun p => by
      simp only [poissonLagStep]
      rw [← lintegral_add_left (show Measurable fun q : ℝ≥0∞ × E => f (p.1 + q.1, p.2) from
        hf.comp ((measurable_const.add measurable_fst).prodMk measurable_const))]
      exact lintegral_mono fun q => hfg (p.1 + q.1, p.2)
    have hIH := ih hPf hPg hstep
    have heq : ∀ ω, mppLagSum f (n + 1) (mppHist seqTime seqMark (n + 1) ω) =
        (fun p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
          mppLagSum f (n + 1) (Fin.snoc (α := fun _ => ℝ≥0∞ × E) p.1 p.2))
          (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) := fun ω => by
      rw [mppHist_succ]
    simp_rw [heq]
    rw [lintegral_mppHist_mppNext_mppLaw (F := fun p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      mppLagSum f (n + 1) (Fin.snoc (α := fun _ => ℝ≥0∞ × E) p.1 p.2)) n
      ((measurable_mppLagSum hf (n + 1)).comp (measurable_snoc_prod n))]
    have hae : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))),
        ∫⁻ q, mppLagSum f (n + 1) (Fin.snoc (α := fun _ => ℝ≥0∞ × E)
          (mppHist seqTime seqMark n ω) q)
          ∂(poissonMPPKernel ν z₀ n (mppHist seqTime seqMark n ω)) =
        mppLagSum (poissonLagStep ν z₀ f) n (mppHist seqTime seqMark n ω) +
          ∫⁻ q, f (0, q.2) ∂(poissonNextKernel ν z₀ 0) := by
      filter_upwards [hgood] with ω hω
      rw [poissonMPPKernel_apply]
      exact lintegral_mppLagSum_snoc hν z₀ hf
        (fun i => monotone_of_mem_mppIncreasing hω.1 (Fin.is_le i)) (hω.2.1 n)
    rw [lintegral_congr_ae hae, lintegral_add_right _ measurable_const, lintegral_const,
      measure_univ, mul_one]
    have h0 : Measurable fun q : ℝ≥0∞ × E => f (0, q.2) :=
      hf.comp (measurable_const.prodMk measurable_snd)
    calc ∫⁻ ω, mppLagSum (poissonLagStep ν z₀ f) n (mppHist seqTime seqMark n ω)
          ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))) +
          ∫⁻ q, f (0, q.2) ∂(poissonNextKernel ν z₀ 0)
        ≤ ∫⁻ q, poissonLagStep ν z₀ g (0, q.2) ∂(poissonNextKernel ν z₀ 0) +
          ∫⁻ q, f (0, q.2) ∂(poissonNextKernel ν z₀ 0) := add_le_add_left hIH _
      _ = ∫⁻ q, (f (0, q.2) + poissonLagStep ν z₀ g (0, q.2)) ∂(poissonNextKernel ν z₀ 0) := by
          rw [add_comm, lintegral_add_left h0]
      _ ≤ ∫⁻ q, g (0, q.2) ∂(poissonNextKernel ν z₀ 0) := lintegral_mono fun q => hfg _

theorem lintegral_ennvolume_prod_fst {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q.1 ∂(ennvolume.prod ν) = (∫⁻ t, F t ∂ennvolume) * ν univ := by
  have h := lintegral_prod_mul (μ := ennvolume) (ν := ν) hF.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [mul_one, lintegral_const, one_mul] at h
  exact h

/-- **The mark of the next Poisson point has law `ν / ν(E)`**. -/
theorem lintegral_poissonNextKernel_zero_snd (hν : ν univ ≠ 0) (z₀ : E) {φ : E → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ q, φ q.2 ∂(poissonNextKernel ν z₀ 0) = (ν univ)⁻¹ * ∫⁻ z, φ z ∂ν := by
  set e : ℝ≥0∞ → ℝ≥0∞ := fun t => if 0 < t then (ENNReal.expNeg (t * ν univ) : ℝ≥0∞) else 0
    with he
  have hem : Measurable e := Measurable.ite measurableSet_Ioi
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_id.mul_const _))) measurable_const
  have hform : ∀ {F : E → ℝ≥0∞}, Measurable F →
      ∫⁻ q, F q.2 ∂(poissonNextKernel ν z₀ 0) = (∫⁻ t, e t ∂ennvolume) * ∫⁻ z, F z ∂ν :=
    fun {F} hF => by
      rw [lintegral_poissonNextKernel hν z₀ ENNReal.zero_lt_top
          (show Measurable fun q : ℝ≥0∞ × E => F q.2 from hF.comp measurable_snd),
        ← lintegral_prod_mul hem.aemeasurable hF.aemeasurable]
      refine lintegral_congr fun q => ?_
      by_cases hq : 0 < q.1 <;> simp [he, hq]
  have h1 := hform (F := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, one_mul] at h1
  rw [hform hφ, ENNReal.eq_inv_of_mul_eq_one_left h1.symm]

/-- **The supersolution of the renewal bound**, for a function `φ` of the time alone with
`φ(∞) = 0`: with `Ω(u) = ∫_{(u, ∞)} φ`, `E φ(u + τ) + ν(E) E Ω(u + τ) ≤ ν(E) Ω(u)`, where `τ` is
the first Poisson time. -/
theorem lintegral_poissonNextKernel_add_le (hν : ν univ ≠ 0) (z₀ : E) {φ : ℝ≥0∞ → ℝ≥0∞}
    (hφ : Measurable φ) (hφtop : φ ⊤ = 0) (u : ℝ≥0∞) :
    ∫⁻ q, φ (u + q.1) ∂(poissonNextKernel ν z₀ 0) +
        ν univ * ∫⁻ q, ∫⁻ v, (if u + q.1 < v then φ v else 0) ∂ennvolume
          ∂(poissonNextKernel ν z₀ 0) ≤
      ν univ * ∫⁻ v, (if u < v then φ v else 0) ∂ennvolume := by
  rcases eq_or_ne u ⊤ with rfl | hu
  · simp [hφtop]
  set e : ℝ≥0∞ → ℝ≥0∞ := fun t => (ENNReal.expNeg (t * ν univ) : ℝ≥0∞) with he
  have hem : Measurable e := measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
    (measurable_id.mul_const _))
  -- the first term
  have hg : Measurable fun t : ℝ≥0∞ => if 0 < t then e t * φ (u + t) else 0 :=
    Measurable.ite measurableSet_Ioi (hem.mul (hφ.comp (measurable_const.add measurable_id)))
      measurable_const
  have h1 : ∫⁻ q, φ (u + q.1) ∂(poissonNextKernel ν z₀ 0) =
      ν univ * ∫⁻ v, (if u < v then e (v - u) * φ v else 0) ∂ennvolume := by
    rw [lintegral_poissonNextKernel hν z₀ ENNReal.zero_lt_top
      (show Measurable fun q : ℝ≥0∞ × E => φ (u + q.1) from
        hφ.comp (measurable_const.add measurable_fst))]
    simp only [tsub_zero]
    rw [lintegral_ennvolume_prod_fst (F := fun t => if 0 < t then e t * φ (u + t) else 0) hg,
      mul_comm, ← lintegral_ennvolume_shift hg hu]
    congr 1
    refine lintegral_congr fun v => ?_
    by_cases hv : u < v
    · simp only [hv, ↓reduceIte, tsub_pos_of_lt hv, add_tsub_cancel_of_le hv.le]
    · simp only [hv, ↓reduceIte]
  -- the second term
  have hsec : ∀ v, ∫⁻ q, (if u + q.1 < v then φ v else 0) ∂(poissonNextKernel ν z₀ 0) =
      φ v * (1 - e (v - u)) := fun v => by
    have hset : {q : ℝ≥0∞ × E | u + q.1 < v} = (Ici (v - u) ×ˢ univ)ᶜ := by
      ext q
      simp only [mem_ofPred_eq, mem_compl_iff, mem_prod, mem_Ici, mem_univ, and_true, not_le]
      exact lt_tsub_iff_left.symm
    have hm : MeasurableSet {q : ℝ≥0∞ × E | u + q.1 < v} :=
      measurableSet_lt (measurable_const.add measurable_fst) measurable_const
    rw [show (fun q : ℝ≥0∞ × E => if u + q.1 < v then φ v else 0) =
        {q : ℝ≥0∞ × E | u + q.1 < v}.indicator fun _ => φ v from by
      funext q
      simp only [indicator_apply, mem_ofPred_eq], lintegral_indicator_const hm, hset,
      prob_compl_eq_one_sub (measurableSet_Ici.prod MeasurableSet.univ),
      poissonNextKernel_Ici_prod, tsub_zero]
  have h2 : ∫⁻ q, ∫⁻ v, (if u + q.1 < v then φ v else 0) ∂ennvolume
      ∂(poissonNextKernel ν z₀ 0) = ∫⁻ v, φ v * (1 - e (v - u)) ∂ennvolume := by
    rw [lintegral_lintegral_swap ((Measurable.ite (measurableSet_lt
      (measurable_const.add measurable_fst.fst) measurable_snd) (hφ.comp measurable_snd)
      measurable_const).aemeasurable)]
    exact lintegral_congr hsec
  rw [h1, h2, ← mul_add, ← lintegral_add_left (show Measurable fun v : ℝ≥0∞ =>
    if u < v then e (v - u) * φ v else 0 from Measurable.ite measurableSet_Ioi
      (((hem.comp (measurable_id.sub_const u))).mul hφ) measurable_const)]
  gcongr with v
  by_cases hv : u < v
  · simp only [hv, ↓reduceIte]
    rw [mul_comm, ← mul_add, add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.2
      (ENNReal.expNeg_le_one _)), mul_one]
  · simp only [hv, ↓reduceIte, zero_add, tsub_eq_zero_of_le (not_lt.1 hv), zero_mul,
      ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self, mul_zero, le_refl, he]

end PoissonRenewal

/-! ### The excitation of a Hawkes factor over a unit window -/

section HawkesWindow

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  {h : ℝ≥0∞ × E × E → ℝ≥0∞}

variable (ν h) in
/-- **The mass of one excitation over a unit window of lags**: for a parent of mark `z'` at lag
`u`, `w(u, z') = ∫_{(u + L, u + L + 1] × A} h(s, z, z') ds ν(dz)`. -/
noncomputable def hawkesWindowMass (A : Set E) (L : ℝ≥0∞) (p : ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∫⁻ q in Ioc (p.1 + L) (p.1 + L + 1) ×ˢ univ, A.indicator (fun z => h (q.1, z, p.2)) q.2
    ∂(ennvolume.prod ν)

omit [IsFiniteMeasure ν] in
theorem measurable_hawkesWindowMass [SFinite ν] (hh : Measurable h) {A : Set E}
    (hA : MeasurableSet A) (L : ℝ≥0∞) : Measurable (hawkesWindowMass ν h A L) := by
  have hF : Measurable fun x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      A.indicator (fun z => h (x.2.1, z, x.1.2)) x.2.2 := by
    have : (fun x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) => A.indicator (fun z => h (x.2.1, z, x.1.2)) x.2.2)
        = {x | x.2.2 ∈ A}.indicator fun x => h (x.2.1, x.2.2, x.1.2) := by
      funext x
      by_cases hx : x.2.2 ∈ A
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x | x.2.2 ∈ A} from hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ {x | x.2.2 ∈ A} from hx)]
    rw [this]
    exact (hh.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
      measurable_fst.snd))).indicator (hA.preimage measurable_snd.snd)
  exact measurable_setLIntegral_Ioc_prod _ (measurable_fst.add_const L)
    ((measurable_fst.add_const L).add_const 1) hF

omit [MeasurableSpace E] in
/-- The lags `v` whose window `(v + L, v + L + 1]` contains `t` have Lebesgue measure at most
`1`, and none when `t ≤ L`. -/
theorem ennvolume_setOf_add_lt_le_add_add_one (L t : ℝ≥0∞) :
    ennvolume {v | v + L < t ∧ t ≤ v + L + 1} ≤ (Ioi L).indicator 1 t := by
  by_cases ht : L < t
  · rw [indicator_of_mem (mem_Ioi.2 ht), Pi.one_apply]
    have hsub : {v | v + L < t ∧ t ≤ v + L + 1} ⊆ {t - (L + 1)} ∪ Ioo (t - (L + 1)) (t - L) := by
      intro v ⟨h1, h2⟩
      have h1' : v < t - L := lt_tsub_iff_right.2 h1
      have h2' : t - (L + 1) ≤ v := tsub_le_iff_right.2 (by rwa [← add_assoc])
      rcases h2'.lt_or_eq with h | h
      · exact Or.inr ⟨h, h1'⟩
      · exact Or.inl h.symm
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ennvolume_singleton, zero_add, ennvolume_Ioo, tsub_le_iff_right, tsub_le_iff_right]
    calc t ≤ t - (L + 1) + (L + 1) := le_tsub_add
      _ = 1 + (t - (L + 1)) + L := by ring
  · rw [indicator_of_notMem ht]
    refine (measure_mono fun v hv => ?_).trans (measure_empty (μ := ennvolume)).le
    exact ht ((le_add_self).trans_lt hv.1)

omit [IsFiniteMeasure ν] in
/-- **The windows of all lags see the tail of the excitation once**:
`∫ w(v, z') dv ≤ ∫_{(L, ∞) × E} h(s, z, z') ds ν(dz)`. -/
theorem lintegral_hawkesWindowMass_le [SFinite ν] (hh : Measurable h) {A : Set E}
    (hA : MeasurableSet A) (L : ℝ≥0∞) (z' : E) :
    ∫⁻ v, hawkesWindowMass ν h A L (v, z') ∂ennvolume ≤
      ∫⁻ q in Ioi L ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν) := by
  set G : ℝ≥0∞ × E → ℝ≥0∞ := fun q => A.indicator (fun z => h (q.1, z, z')) q.2 with hGdef
  have hG : Measurable G := by
    have : G = {q : ℝ≥0∞ × E | q.2 ∈ A}.indicator fun q => h (q.1, q.2, z') := by
      funext q
      by_cases hq : q.2 ∈ A
      · simp only [hGdef]
        rw [indicator_of_mem hq, indicator_of_mem (show q ∈ {q | q.2 ∈ A} from hq)]
      · simp only [hGdef]
        rw [indicator_of_notMem hq, indicator_of_notMem (show q ∉ {q | q.2 ∈ A} from hq)]
    rw [this]
    exact (hh.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).indicator
      (hA.preimage measurable_snd)
  set K : ℝ≥0∞ → ℝ≥0∞ × E → ℝ≥0∞ := fun v q => if v + L < q.1 ∧ q.1 ≤ v + L + 1 then G q else 0
    with hKdef
  have hK : Measurable (Function.uncurry K) :=
    Measurable.ite ((measurableSet_lt (measurable_fst.add_const L) measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst ((measurable_fst.add_const L).add_const 1)))
      (hG.comp measurable_snd) measurable_const
  have hw : ∀ v, hawkesWindowMass ν h A L (v, z') = ∫⁻ q, K v q ∂(ennvolume.prod ν) := fun v => by
    rw [hawkesWindowMass, ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine lintegral_congr fun q => ?_
    by_cases hq : v + L < q.1 ∧ q.1 ≤ v + L + 1
    · rw [indicator_of_mem (mk_mem_prod hq (mem_univ _))]
      simp only [hKdef, hq, and_self, ↓reduceIte, hGdef]
    · rw [indicator_of_notMem (fun h' => hq (mem_prod.1 h').1)]
      simp only [hKdef, hq, ↓reduceIte]
  simp_rw [hw]
  rw [lintegral_lintegral_swap hK.aemeasurable,
    ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine lintegral_mono fun q => ?_
  have hset : (fun v => K v q) = {v | v + L < q.1 ∧ q.1 ≤ v + L + 1}.indicator fun _ => G q := by
    funext v
    simp only [hKdef, indicator_apply, mem_ofPred_eq]
  have hmeas : MeasurableSet {v : ℝ≥0∞ | v + L < q.1 ∧ q.1 ≤ v + L + 1} :=
    (measurableSet_lt (measurable_id.add_const L) measurable_const).inter
      (measurableSet_le measurable_const ((measurable_id.add_const L).add_const 1))
  rw [hset, lintegral_indicator_const hmeas]
  calc G q * ennvolume {v | v + L < q.1 ∧ q.1 ≤ v + L + 1} ≤ G q * (Ioi L).indicator 1 q.1 :=
        by gcongr; exact ennvolume_setOf_add_lt_le_add_add_one L q.1
    _ ≤ (Ioi L ×ˢ univ).indicator (fun q => h (q.1, q.2, z')) q := by
        by_cases hq : L < q.1
        · rw [indicator_of_mem (mem_Ioi.2 hq), indicator_of_mem (mk_mem_prod (mem_Ioi.2 hq)
            (mem_univ _)), Pi.one_apply, mul_one]
          exact indicator_le_self _ _ _
        · rw [indicator_of_notMem hq, mul_zero]
          exact bot_le

/-- **The mean excitation over a window after a point, under the Poisson law, is small for
large `L`.** Let `w(u, z') = ∫_{(u + L, u + L + 1] × A} h(s, z, z') ds ν(dz)` be the mass of the
excitation by a parent of mark `z'` over the window at lag `u` (`hawkesWindowMass`). Under the
Poisson law started at `(0, z₀)`, for every `n`, the sum over the points `1, …, n` of the mass of
their excitation over the window `(Tₙ + L, Tₙ + L + 1]` has mean at most
`(1 / ν(E) + 1) ∫∫_{(L, ∞) × E} h(s, z, z') ds ν(dz) ν(dz')`. -/
theorem lintegral_mppLagSum_hawkesWindowMass_le (hν : ν univ ≠ 0) (z₀ : E) (hh : Measurable h)
    {A : Set E} (hA : MeasurableSet A) (L : ℝ≥0∞) (n : ℕ) :
    ∫⁻ ω, mppLagSum (hawkesWindowMass ν h A L) n (mppHist seqTime seqMark n ω)
        ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))) ≤
      ((ν univ)⁻¹ + 1) *
        ∫⁻ z', ∫⁻ q in Ioi L ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν) ∂ν := by
  set w := hawkesWindowMass ν h A L with hwdef
  have hw : Measurable w := measurable_hawkesWindowMass hh hA L
  set Ω : ℝ≥0∞ × E → ℝ≥0∞ := fun p => ∫⁻ v, (if p.1 < v then w (v, p.2) else 0) ∂ennvolume
    with hΩdef
  have hΩ : Measurable Ω :=
    (Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
      (hw.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const :
      Measurable fun x : (ℝ≥0∞ × E) × ℝ≥0∞ => if x.1.1 < x.2 then w (x.2, x.1.2) else 0)
      |>.lintegral_prod_right'
  have hwtop : ∀ z', w (⊤, z') = 0 := fun z' => by
    simp [hwdef, hawkesWindowMass]
  have hTail : ∀ z', w (0, z') ≤ ∫⁻ q in Ioi L ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν) :=
    fun z' => by
      simp only [hwdef, hawkesWindowMass, zero_add]
      calc ∫⁻ q in Ioc L (L + 1) ×ˢ univ, A.indicator (fun z => h (q.1, z, z')) q.2
            ∂(ennvolume.prod ν) ≤ ∫⁻ q in Ioc L (L + 1) ×ˢ univ, h (q.1, q.2, z')
              ∂(ennvolume.prod ν) := lintegral_mono fun q => indicator_le_self _ _ _
        _ ≤ _ := lintegral_mono_set (prod_mono Ioc_subset_Ioi_self subset_rfl)
  have hΩTail : ∀ z', Ω (0, z') ≤ ∫⁻ q in Ioi L ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν) :=
    fun z' => (lintegral_mono fun v => by split_ifs; exacts [le_rfl, bot_le]).trans
      (lintegral_hawkesWindowMass_le hh hA L z')
  have hg : Measurable fun p => w p + ν univ * Ω p := hw.add (hΩ.const_mul _)
  refine (lintegral_mppLagSum_le hν z₀ n hw hg fun p => ?_).trans ?_
  · have hφ : Measurable fun v => w (v, p.2) := hw.comp (measurable_id.prodMk measurable_const)
    have hstep := lintegral_poissonNextKernel_add_le hν z₀ hφ (hwtop p.2) p.1
    rw [poissonLagStep, lintegral_add_left (show Measurable fun q : ℝ≥0∞ × E =>
      w (p.1 + q.1, p.2) from hw.comp ((measurable_const.add measurable_fst).prodMk
        measurable_const)), lintegral_const_mul _ (show Measurable fun q : ℝ≥0∞ × E =>
      Ω (p.1 + q.1, p.2) from hΩ.comp ((measurable_const.add measurable_fst).prodMk
        measurable_const))]
    exact add_le_add le_rfl hstep
  · rw [lintegral_poissonNextKernel_zero_snd hν z₀ (φ := fun z => w (0, z) + ν univ * Ω (0, z))
      (hg.comp (measurable_const.prodMk measurable_id)),
      lintegral_add_left (show Measurable fun z => w (0, z) from
        hw.comp (measurable_const.prodMk measurable_id)),
      lintegral_const_mul _ (show Measurable fun z => Ω (0, z) from
        hΩ.comp (measurable_const.prodMk measurable_id))]
    set T := ∫⁻ z', ∫⁻ q in Ioi L ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν) ∂ν
    calc (ν univ)⁻¹ * (∫⁻ z, w (0, z) ∂ν + ν univ * ∫⁻ z, Ω (0, z) ∂ν)
        ≤ (ν univ)⁻¹ * (T + ν univ * T) := by
          gcongr
          · exact lintegral_mono hTail
          · exact lintegral_mono hΩTail
      _ = ((ν univ)⁻¹ + 1) * T := by
          rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hν (measure_ne_top ν univ), one_mul,
            add_mul, one_mul]

end HawkesWindow

/-! ### The Hellinger integral over windows after long gaps -/

section HawkesGaps

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {μ : E → ℝ≥0∞}
  {h : ℝ≥0∞ × E × E → ℝ≥0∞}

omit [MeasurableSpace E] in
/-- **The Hawkes factor on a stratum**: on `(Tₙ, Tₙ₊₁]`,
`ψ(t, z) = μ(z) + ∑_{i < n} 1{Tᵢ₊₁ < t} h(t - Tᵢ₊₁, z, Zᵢ₊₁)`. -/
theorem mppPredFactor_hawkesFactor_of_mem_Ioc {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppIncreasing seqTime) {n : ℕ} {t : ℝ≥0∞} (ht : seqTime n ω < t)
    (ht' : t ≤ seqTime (n + 1) ω) (z : E) :
    mppPredFactor (hawkesFactor μ h) ω (t, z) = μ z + ∑ i ∈ Finset.range n,
      if seqTime (i + 1) ω < t then h (t - seqTime (i + 1) ω, z, seqMark (i + 1) ω) else 0 := by
  rw [mppPredFactor_hawkesFactor, mppIndex_eq_of_mem_Ioc hω ht ht']

/-- **The Hellinger integrand below the reference rate**: for `0 ≤ m ≤ 1 - δ` and `e ≥ 0`,
`(√(m + e) - 1)² ≥ δ² / 16 - (δ / 8) e`. When `e ≤ δ / 2`, `√(m + e) ≤ 1 - δ / 4`. -/
theorem sub_mul_le_sqrt_add_sub_one_sq {δ m e : ℝ} (hδ : 0 < δ) (hm0 : 0 ≤ m) (hm : m ≤ 1 - δ)
    (he : 0 ≤ e) : δ ^ 2 / 16 - δ / 8 * e ≤ (√(m + e) - 1) ^ 2 := by
  by_cases hed : e ≤ δ / 2
  · have hs : √(m + e) ≤ 1 - δ / 4 := by
      rw [show 1 - δ / 4 = √((1 - δ / 4) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hs0 := Real.sqrt_nonneg (m + e)
    nlinarith
  · push Not at hed
    nlinarith [sq_nonneg (√(m + e) - 1)]

/-- The same bound in `[0, ∞]`: for `m ≤ 1 - δ` with `0 < δ ≤ 1` and every `e`,
`δ² / 16 - (δ / 8) e ≤ (√(m + e) - 1)²`. -/
theorem ofReal_sub_mul_le_ofReal_sqrt_sub_one_sq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {m e : ℝ≥0∞} (hm : m ≤ ENNReal.ofReal (1 - δ)) :
    ENNReal.ofReal (δ ^ 2 / 16) - ENNReal.ofReal (δ / 8) * e ≤
      ENNReal.ofReal ((√(m + e).toReal - 1) ^ 2) := by
  rcases eq_or_ne e ⊤ with rfl | he
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne', tsub_eq_zero_of_le le_top]
    exact zero_le
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_add hmt he, ← ENNReal.ofReal_toReal he,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_sub _ (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (sub_mul_le_sqrt_add_sub_one_sq hδ ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (by linarith) hm) ENNReal.toReal_nonneg)

omit [MeasurableSpace E] in
/-- `|(a, a + 1]| ≥ 1` for `a < ∞`. -/
theorem one_le_ennvolume_Ioc_add_one {a : ℝ≥0∞} (ha : a ≠ ⊤) : 1 ≤ ennvolume (Ioc a (a + 1)) := by
  calc (1 : ℝ≥0∞) = ennvolume (Ioo a (a + 1)) := by
        rw [ennvolume_Ioo, ENNReal.add_sub_cancel_left ha]
    _ ≤ _ := measure_mono Ioo_subset_Ioc_self

theorem setLIntegral_ite_sub_le_hawkesWindowMass [SFinite ν] (hh : Measurable h) {A : Set E}
    (hA : MeasurableSet A) {L s a : ℝ≥0∞} (has : a ≤ s) (hs : s < ⊤) (z' : E) :
    ∫⁻ q in Ioc (s + L) (s + L + 1) ×ˢ A, (if a < q.1 then h (q.1 - a, q.2, z') else 0)
        ∂(ennvolume.prod ν) ≤ hawkesWindowMass ν h A L (s - a, z') := by
  have ha : a ≠ ⊤ := (has.trans_lt hs).ne
  set F : ℝ≥0∞ × E → ℝ≥0∞ := (Ioc (s - a + L) (s - a + L + 1) ×ˢ univ).indicator
    fun q => A.indicator (fun z => h (q.1, z, z')) q.2 with hFdef
  have hF : Measurable F := by
    refine Measurable.indicator ?_ (measurableSet_Ioc.prod MeasurableSet.univ)
    have : (fun q : ℝ≥0∞ × E => A.indicator (fun z => h (q.1, z, z')) q.2) =
        {q : ℝ≥0∞ × E | q.2 ∈ A}.indicator fun q => h (q.1, q.2, z') := by
      funext q
      by_cases hq : q.2 ∈ A
      · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ {q : ℝ≥0∞ × E | q.2 ∈ A} from hq)]
      · rw [indicator_of_notMem hq,
          indicator_of_notMem (show q ∉ {q : ℝ≥0∞ × E | q.2 ∈ A} from hq)]
    rw [this]
    exact (hh.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).indicator
      (hA.preimage measurable_snd)
  rw [hawkesWindowMass, ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← lintegral_ennvolume_prod_shift hF ha,
    ← lintegral_indicator (measurableSet_Ioc.prod hA)]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ Ioc (s + L) (s + L + 1) ×ˢ A
  · obtain ⟨⟨h1, h2⟩, h3⟩ := id hq
    have haq : a < q.1 := (has.trans le_self_add).trans_lt h1
    rw [indicator_of_mem hq]
    simp only [haq, ↓reduceIte]
    have hmem : (q.1 - a, q.2) ∈ Ioc (s - a + L) (s - a + L + 1) ×ˢ (univ : Set E) := by
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · refine lt_tsub_iff_left.2 ?_
        rwa [← add_assoc, add_tsub_cancel_of_le has]
      · refine tsub_le_iff_right.2 ?_
        calc q.1 ≤ s + L + 1 := h2
          _ = s - a + a + L + 1 := by rw [tsub_add_cancel_of_le has]
          _ = s - a + L + 1 + a := by ring
    rw [hFdef, indicator_of_mem hmem, indicator_of_mem h3]
  · rw [indicator_of_notMem hq]
    exact zero_le

/-- The excitation of the points `1, …, n` is measurable in `(t, z)`. -/
theorem measurable_hawkesExcitation_sum (hh : Measurable h) (ω : ℕ → ℝ≥0∞ × E) (n : ℕ) :
    Measurable fun q : ℝ≥0∞ × E => ∑ i ∈ Finset.range n,
      if seqTime (i + 1) ω < q.1 then h (q.1 - seqTime (i + 1) ω, q.2, seqMark (i + 1) ω)
      else 0 :=
  Finset.measurable_sum _ fun _ _ => Measurable.ite
    (measurableSet_lt measurable_const measurable_fst)
    (hh.comp ((measurable_fst.sub_const _).prodMk (measurable_snd.prodMk measurable_const)))
    measurable_const

/-- **The Hellinger integral over a window after a long gap.** Let `A ⊆ {μ ≤ 1 - δ}` with
`0 < δ ≤ 1`. If `Tₙ < ∞` and no point falls in `(Tₙ, Tₙ + L + 1)`, then over the window
`(Tₙ + L, Tₙ + L + 1] × A` the Hellinger integrand of the Hawkes factor has integral at least
`(δ² / 16) ν(A) - (δ / 8) Rₙ`, where `Rₙ = ∑_{i ≤ n} w(Tₙ - Tᵢ, Zᵢ)` is the mass of the excitation
of the points `1, …, n` over the window (`hawkesWindowMass`). -/
theorem sub_le_setLIntegral_hawkesFactor_window [SFinite ν] (hh : Measurable h) {A : Set E}
    (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hAμ : ∀ z ∈ A, μ z ≤ ENNReal.ofReal (1 - δ)) {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppIncreasing seqTime) {n : ℕ} {L : ℝ≥0∞} (hL : L ≠ ⊤) (hTn : seqTime n ω < ⊤)
    (hgap : seqTime n ω + L + 1 ≤ seqTime (n + 1) ω) :
    ENNReal.ofReal (δ ^ 2 / 16) * ν A - ENNReal.ofReal (δ / 8) *
        mppLagSum (hawkesWindowMass ν h A L) n (mppHist seqTime seqMark n ω) ≤
      ∫⁻ q in Ioc (seqTime n ω + L) (seqTime n ω + L + 1) ×ˢ A,
        ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2)
          ∂(ennvolume.prod ν) := by
  set s := seqTime n ω with hs
  set W := Ioc (s + L) (s + L + 1) ×ˢ A with hWdef
  have hW : MeasurableSet W := measurableSet_Ioc.prod hA
  set e : ℝ≥0∞ × E → ℝ≥0∞ := fun q => ∑ i ∈ Finset.range n, if seqTime (i + 1) ω < q.1 then
    h (q.1 - seqTime (i + 1) ω, q.2, seqMark (i + 1) ω) else 0 with hedef
  have he : Measurable e := measurable_hawkesExcitation_sum hh ω n
  have hm := monotone_of_mem_mppIncreasing hω
  have hpt : ∀ q ∈ W, ENNReal.ofReal (δ ^ 2 / 16) - ENNReal.ofReal (δ / 8) * e q ≤
      ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2) := by
    intro q hq
    have h1 : s < q.1 := le_self_add.trans_lt hq.1.1
    have h2 : q.1 ≤ seqTime (n + 1) ω := hq.1.2.trans hgap
    rw [show mppPredFactor (hawkesFactor μ h) ω q = mppPredFactor (hawkesFactor μ h) ω (q.1, q.2)
      from rfl, mppPredFactor_hawkesFactor_of_mem_Ioc hω h1 h2]
    exact ofReal_sub_mul_le_ofReal_sqrt_sub_one_sq hδ hδ1 (hAμ q.2 hq.2)
  have hint : ∫⁻ q in W, ENNReal.ofReal (δ / 8) * e q ∂(ennvolume.prod ν) ≤
      ENNReal.ofReal (δ / 8) * mppLagSum (hawkesWindowMass ν h A L) n
        (mppHist seqTime seqMark n ω) := by
    rw [lintegral_const_mul _ he]
    refine mul_le_mul_right ?_ _
    have hterm : ∀ i ∈ Finset.range n, Measurable fun q : ℝ≥0∞ × E =>
        if seqTime (i + 1) ω < q.1 then h (q.1 - seqTime (i + 1) ω, q.2, seqMark (i + 1) ω)
        else 0 := fun i _ => Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (hh.comp ((measurable_fst.sub_const _).prodMk (measurable_snd.prodMk measurable_const)))
      measurable_const
    simp only [hedef]
    rw [lintegral_finsetSum _ hterm, mppLagSum, Finset.sum_range]
    refine Finset.sum_le_sum fun i _ => ?_
    exact setLIntegral_ite_sub_le_hawkesWindowMass hh hA (hm (Nat.succ_le_of_lt i.isLt)) hTn _
  have hvol : ν A ≤ (ennvolume.prod ν) W := by
    rw [hWdef, Measure.prod_prod]
    calc ν A = 1 * ν A := (one_mul _).symm
      _ ≤ _ := by
          gcongr
          exact one_le_ennvolume_Ioc_add_one (ENNReal.add_ne_top.2 ⟨hTn.ne, hL⟩)
  calc ENNReal.ofReal (δ ^ 2 / 16) * ν A - ENNReal.ofReal (δ / 8) *
        mppLagSum (hawkesWindowMass ν h A L) n (mppHist seqTime seqMark n ω)
      ≤ ∫⁻ _ in W, ENNReal.ofReal (δ ^ 2 / 16) ∂(ennvolume.prod ν) -
          ∫⁻ q in W, ENNReal.ofReal (δ / 8) * e q ∂(ennvolume.prod ν) := by
        rw [setLIntegral_const]
        exact tsub_le_tsub (mul_le_mul_right hvol _) hint
    _ ≤ ∫⁻ q in W, (ENNReal.ofReal (δ ^ 2 / 16) - ENNReal.ofReal (δ / 8) * e q)
          ∂(ennvolume.prod ν) := by
        refine tsub_le_iff_right.2 ?_
        rw [← lintegral_add_right _ (he.const_mul _)]
        exact lintegral_mono fun q => le_tsub_add
    _ ≤ _ := setLIntegral_mono' hW hpt

/-- **Disjoint windows after long gaps**: the windows `(Tₙ + L, Tₙ + L + 1] × A` after the points
`n ∈ I` followed by a gap longer than `L + 1` are disjoint, so their integrals add up to at most
the integral over `(T₀, ∞] × E`. -/
theorem tsum_setLIntegral_Ioc_prod_le {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime)
    {L : ℝ≥0∞} {I : Set ℕ} (hI : ∀ n ∈ I, seqTime n ω + L + 1 ≤ seqTime (n + 1) ω)
    {A : Set E} (hA : MeasurableSet A) (f : ℝ≥0∞ × E → ℝ≥0∞) :
    ∑' n : I, ∫⁻ q in Ioc (seqTime n ω + L) (seqTime n ω + L + 1) ×ˢ A, f q ∂(ennvolume.prod ν) ≤
      ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ, f q ∂(ennvolume.prod ν) := by
  have hm := monotone_of_mem_mppIncreasing hω
  have hdisj : ∀ a b : ℕ, a ∈ I → a < b →
      Disjoint (Ioc (seqTime a ω + L) (seqTime a ω + L + 1) ×ˢ A)
        (Ioc (seqTime b ω + L) (seqTime b ω + L + 1) ×ˢ A) := fun a b ha hab => by
    refine Set.disjoint_prod.2 (Or.inl (Set.disjoint_left.2 fun t h1 h2 => ?_))
    have := (h1.2.trans (hI a ha)).trans (hm (Nat.succ_le_of_lt hab))
    exact absurd (le_self_add.trans_lt h2.1) (not_lt.2 this)
  rw [← lintegral_iUnion (fun n : I => measurableSet_Ioc.prod hA) fun i j hij => by
    rcases Nat.lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hij) with h | h
    · exact hdisj i j i.property h
    · exact (hdisj j i j.property h).symm]
  refine lintegral_mono_set (iUnion_subset fun n => prod_mono (fun t ht => ?_) (subset_univ _))
  exact (hm (Nat.zero_le _)).trans_lt (le_self_add.trans_lt ht.1)

end HawkesGaps

/-! ### A baseline below the reference rate -/

section BelowRate

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {μ : E → ℝ≥0∞}
  {h : ℝ≥0∞ × E × E → ℝ≥0∞}

/-- **The tails of the excitation vanish**: if `∫∫∫ h(s, z, z') ds ν(dz) ν(dz') < ∞`, then
`∫∫_{(L, ∞) × E} h(s, z, z') ds ν(dz) ν(dz') → 0` as `L → ∞`. -/
theorem tendsto_lintegral_setLIntegral_Ioi_natCast (hh : Measurable h)
    (hfin : ∫⁻ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ∂ν ≠ ⊤) :
    Tendsto (fun L : ℕ => ∫⁻ z', ∫⁻ q in Ioi (L : ℝ≥0∞) ×ˢ univ, h (q.1, q.2, z')
      ∂(ennvolume.prod ν) ∂ν) atTop (𝓝 0) := by
  have hj : Measurable fun x : E × (ℝ≥0∞ × E) => h (x.2.1, x.2.2, x.1) :=
    hh.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  have hfin' : ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≠ ⊤ :=
    (ae_lt_top hj.lintegral_prod_right' hfin).mono fun _ h => h.ne
  have hlim := tendsto_lintegral_of_dominated_convergence
    (F := fun (L : ℕ) z' => ∫⁻ q in Ioi (L : ℝ≥0∞) ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν))
    (f := fun _ => 0) (fun z' => ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν))
    (fun L => hj.lintegral_prod_right') (fun L => ae_of_all _ fun z' =>
      setLIntegral_le_lintegral _ _) hfin (hfin'.mono fun z' hz' => ?_)
  · simpa using hlim
  set m := (ennvolume.prod ν).withDensity fun q => h (q.1, q.2, z') with hmdef
  have hmeas : Measurable fun q : ℝ≥0∞ × E => h (q.1, q.2, z') :=
    hh.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hset : ∀ L : ℕ, ∫⁻ q in Ioi (L : ℝ≥0∞) ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν) =
      m (Ioi (L : ℝ≥0∞) ×ˢ univ) := fun L => by
    rw [hmdef, withDensity_apply _ (measurableSet_Ioi.prod MeasurableSet.univ)]
  simp_rw [hset]
  have hanti : Antitone fun L : ℕ => (Ioi (L : ℝ≥0∞) ×ˢ (univ : Set E)) := fun a b hab =>
    prod_mono (Ioi_subset_Ioi (Nat.cast_le.2 hab)) subset_rfl
  have hlim' := tendsto_measure_iInter_atTop (μ := m)
    (fun L : ℕ => (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet) hanti
    ⟨0, ne_top_of_le_ne_top hz' (by
      rw [hmdef, withDensity_apply _ (measurableSet_Ioi.prod MeasurableSet.univ)]
      exact setLIntegral_le_lintegral _ _)⟩
  have hinter : m (⋂ L : ℕ, Ioi (L : ℝ≥0∞) ×ˢ (univ : Set E)) = 0 := by
    have hsub : (⋂ L : ℕ, Ioi (L : ℝ≥0∞) ×ˢ (univ : Set E)) ⊆ {⊤} ×ˢ univ := fun q hq => by
      refine ⟨?_, mem_univ _⟩
      by_contra hne
      obtain ⟨L, hL⟩ := ENNReal.exists_nat_gt (hne : q.1 ≠ ⊤)
      exact absurd (mem_iInter.1 hq L).1 (not_lt.2 hL.le)
    refine measure_mono_null hsub ?_
    rw [hmdef, withDensity_apply _ ((measurableSet_singleton _).prod MeasurableSet.univ)]
    exact setLIntegral_measure_zero _ _ (by rw [Measure.prod_prod, ennvolume_singleton, zero_mul])
  rw [hinter] at hlim'
  exact hlim'

/-- **A baseline below the reference rate on a set of positive measure makes the Hellinger integral
infinite under the Poisson law.** Let `P` be the Poisson process with finite mark intensity `ν`,
started at `(0, z₀)`, and `ψ_t(z) = μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)` a linear Hawkes
factor with `∫∫∫ h(s, z, z') ds ν(dz) ν(dz') < ∞`. If `ν{μ < 1} > 0`, then
`H_∞ = ∫ (√ψ - 1)² dt ν(dz) = ∞` `P`-almost surely.

The proof uses long gaps. Take `A = {μ ≤ 1 - δ}` with `ν(A) > 0`. After the `n`-th point, the
excitation of the points `1, …, n` over the window `(Tₙ + L, Tₙ + L + 1] × A` has mean at most
`C(L) = (1 / ν(E) + 1) ∫∫_{(L, ∞) × E} h ds ν(dz) ν(dz')`, uniformly in `n`, by a renewal bound
(`lintegral_mppLagSum_hawkesWindowMass_le`); `C(L) → 0`. When it is at most `η = δ ν(A) / 4` and
the next gap exceeds `L + 1` (conditional probability `e^{-(L + 1) ν(E)}`, whatever the past), the
window contributes at least `δ² ν(A) / 32` to `H_∞`. A conditional Borel–Cantelli lemma
(`ae_frequently_mem_of_frequently_mem_mppLaw`) and Markov's inequality give `H_∞ = ∞` with
probability at least `1 - C(L) / η`, for every `L`. -/
theorem ae_mppHellinger_hawkesFactor_eq_top_of_lt_one (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hfin : ∫⁻ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ∂ν ≠ ⊤)
    (hlt : ν {z | μ z < 1} ≠ 0) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))),
      mppHellinger ν (hawkesFactor μ h) ω = ⊤ := by
  set P := mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))
  have hν : ν univ ≠ 0 := fun h0 => hlt (measure_mono_null (subset_univ _) h0)
  -- a set of marks of positive measure where `μ ≤ 1 - δ`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ν {z | μ z ≤ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 1))} ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hlt (measure_mono_null (fun z hz => ?_) (measure_iUnion_null hall))
    have hz' : μ z < 1 := hz
    have hzt : μ z ≠ ⊤ := ne_top_of_lt hz'
    have h1 : (μ z).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hzt ENNReal.one_ne_top).2 hz'
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    refine mem_iUnion.2 ⟨j, ?_⟩
    change μ z ≤ _
    rw [← ENNReal.ofReal_toReal hzt]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set δ : ℝ := 1 / ((k : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  set A : Set E := {z | μ z ≤ ENNReal.ofReal (1 - δ)} with hAdef
  have hA : MeasurableSet A := measurableSet_le hμ measurable_const
  have hνA : ν A ≠ 0 := hk
  have hνAt : ν A ≠ ⊤ := measure_ne_top ν A
  set η := ENNReal.ofReal (δ / 4) * ν A with hηdef
  have hη0 : η ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hνA
  have hηt : η ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνAt
  have hβ : ENNReal.ofReal (δ / 8) * η < ENNReal.ofReal (δ ^ 2 / 16) * ν A := by
    rw [hηdef, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.mul_lt_mul_left hνA hνAt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  set β := ENNReal.ofReal (δ ^ 2 / 16) * ν A - ENNReal.ofReal (δ / 8) * η with hβdef
  have hβ0 : β ≠ 0 := (tsub_pos_of_lt hβ).ne'
  set C : ℕ → ℝ≥0∞ := fun L => ((ν univ)⁻¹ + 1) *
    ∫⁻ z', ∫⁻ q in Ioi (L : ℝ≥0∞) ×ˢ univ, h (q.1, q.2, z') ∂(ennvolume.prod ν) ∂ν with hCdef
  have hbound : ∀ L : ℕ, P {ω | mppHellinger ν (hawkesFactor μ h) ω ≠ ⊤} ≤ C L / η := by
    intro L
    set L' : ℝ≥0∞ := (L : ℝ≥0∞) with hL'def
    have hL' : L' ≠ ⊤ := ENNReal.natCast_ne_top L
    set w := hawkesWindowMass ν h A L' with hwdef
    have hw : Measurable w := measurable_hawkesWindowMass hh hA L'
    set Good : ∀ n, Set (Fin (n + 1) → ℝ≥0∞ × E) := fun n => {x | mppLagSum w n x ≤ η}
      with hGooddef
    have hGood : ∀ n, MeasurableSet (Good n) := fun n =>
      measurableSet_le (measurable_mppLagSum hw n) measurable_const
    set S : ∀ n, Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) := fun n =>
      {p | p.1 ∈ Good n ∧ (p.1 (Fin.last n)).1 + (L' + 1) ≤ p.2.1} with hSdef
    have hS : ∀ n, MeasurableSet (S n) := fun n =>
      ((hGood n).preimage measurable_fst).inter (measurableSet_le
        (((measurable_pi_apply _).comp measurable_fst).fst.add_const _) measurable_snd.fst)
    set p₀ : ℝ≥0∞ := (ENNReal.expNeg ((L' + 1) * ν univ) : ℝ≥0∞) with hp₀def
    have hp₀ : p₀ ≠ 0 := by
      simp only [hp₀def, ne_eq, ENNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff]
      exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hL', ENNReal.one_ne_top⟩)
        (measure_ne_top ν univ)
    have hG : ∀ n x, x ∈ Good n → p₀ ≤ poissonMPPKernel ν z₀ n x {q | (x, q) ∈ S n} := by
      intro n x hx
      have hset : {q | (x, q) ∈ S n} = Ici ((x (Fin.last n)).1 + (L' + 1)) ×ˢ univ := by
        ext q
        simp only [hSdef, mem_ofPred_eq, mem_prod, mem_Ici, mem_univ, and_true]
        exact ⟨fun h' => h'.2, fun h' => ⟨hx, h'⟩⟩
      rw [hset, poissonMPPKernel_apply, poissonNextKernel_Ici_prod]
      refine ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
      gcongr
      exact add_tsub_le_left
    have hfreq := ae_frequently_mem_of_frequently_mem_mppLaw (G := poissonMPPKernel ν z₀)
      (μ₀ := Measure.dirac (0, z₀)) hGood hS hp₀ hG
    have hgood := ae_mppLaw_poissonMPPKernel_dirac hν z₀
    have hpath : ∀ᵐ ω ∂P, (∃ᶠ n in atTop,
        (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) ∈ S n) →
        mppHellinger ν (hawkesFactor μ h) ω = ⊤ := by
      filter_upwards [hgood] with ω hω hfr
      set I : Set ℕ := {n | (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) ∈ S n}
      have hI : ∀ n ∈ I, seqTime n ω + L' + 1 ≤ seqTime (n + 1) ω := fun n hn => by
        rw [add_assoc]
        exact hn.2
      have hinf : I.Infinite := Nat.frequently_atTop_iff_infinite.1 hfr
      have := hinf.to_subtype
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ∑' _ : I, β := (ENNReal.tsum_const_eq_top_of_ne_zero hβ0).symm
        _ ≤ ∑' n : I, ∫⁻ q in Ioc (seqTime n ω + L') (seqTime n ω + L' + 1) ×ˢ A,
            ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2)
              ∂(ennvolume.prod ν) := by
            refine tsum_le_tsum fun n => ?_
            refine le_trans ?_ (sub_le_setLIntegral_hawkesFactor_window hh hA hδ hδ1
              (fun z hz => hz) hω.1 hL' (hω.2.1 n) (hI n n.property))
            exact tsub_le_tsub_left (mul_le_mul_right n.property.1 _) _
        _ ≤ mppHellinger ν (hawkesFactor μ h) ω := tsum_setLIntegral_Ioc_prod_le hω.1 hI hA _
    have hnot : P {ω | ¬ ∃ᶠ n in atTop, mppHist seqTime seqMark n ω ∈ Good n} ≤ C L / η := by
      refine measure_not_frequently_le (B := fun n => {ω | mppHist seqTime seqMark n ω ∈ Good n})
        fun n => ?_
      have hmeas : Measurable fun ω => mppLagSum w n (mppHist seqTime seqMark n ω) :=
        (measurable_mppLagSum hw n).comp
          (measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n)
      calc P {ω | mppHist seqTime seqMark n ω ∈ Good n}ᶜ ≤
            P {ω | η ≤ mppLagSum w n (mppHist seqTime seqMark n ω)} :=
            measure_mono fun ω hω => by
              simp only [mem_compl_iff, mem_ofPred_eq, not_le, hGooddef] at hω ⊢
              exact hω.le
        _ ≤ (∫⁻ ω, mppLagSum w n (mppHist seqTime seqMark n ω) ∂P) / η :=
            meas_ge_le_lintegral_div hmeas.aemeasurable hη0 hηt
        _ ≤ C L / η := by
            gcongr
            exact lintegral_mppLagSum_hawkesWindowMass_le hν z₀ hh hA L' n
    refine (measure_mono_ae ?_).trans hnot
    filter_upwards [hfreq, hpath] with ω h1 h2
    exact fun hω hfr => hω (h2 (h1 hfr))
  have hlim : Tendsto (fun L : ℕ => C L / η) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul
      (tendsto_lintegral_setLIntegral_Ioi_natCast hh hfin)
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hν, ENNReal.one_ne_top⟩)))
      (Or.inr hη0)
    simpa [hCdef] using h1
  have h0 : P {ω | mppHellinger ν (hawkesFactor μ h) ω ≠ ⊤} = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  rw [ae_iff]
  simpa using h0

end BelowRate

/-! ### A baseline above the reference rate, and a baseline equal to it almost everywhere -/

section OtherBaselines

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {μ μ' : E → ℝ≥0∞}
  {h : ℝ≥0∞ × E × E → ℝ≥0∞}

omit [IsFiniteMeasure ν] in
/-- **A baseline above the reference rate on a set of positive measure makes the Hellinger
integral infinite**, along every path with `T₀ < ∞`: on `{μ > 1}`, `ψ ≥ μ > 1` at every time. -/
theorem mppHellinger_hawkesFactor_eq_top_of_one_lt [SFinite ν] (hμ : Measurable μ)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤) (hgt : ν {z | 1 < μ z} ≠ 0)
    {ω : ℕ → ℝ≥0∞ × E} (hω : seqTime 0 ω < ⊤) :
    mppHellinger ν (hawkesFactor μ h) ω = ⊤ := by
  set B : Set E := {z | 1 < μ z} with hBdef
  have hB : MeasurableSet B := measurableSet_lt measurable_const hμ
  set f : E → ℝ≥0∞ := fun z => ENNReal.ofReal ((√(μ z).toReal - 1) ^ 2) with hfdef
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (((Real.continuous_sqrt.measurable.comp hμ.ennreal_toReal).sub_const 1).pow_const 2)
  -- the pointwise bound on `(T₀, ∞] × B`
  have hpt : ∀ q ∈ Ioi (seqTime 0 ω) ×ˢ B, f q.2 ≤
      ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2) := by
    intro q hq
    rw [mppPredFactor_hawkesFactor]
    set S := ∑ i ∈ Finset.range (mppIndex seqTime ω q.1), if seqTime (i + 1) ω < q.1 then
      h (q.1 - seqTime (i + 1) ω, q.2, seqMark (i + 1) ω) else 0
    have hS : S ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => by
      split_ifs
      · exact hhtop _
      · exact ENNReal.zero_ne_top
    have h1 : 1 ≤ (μ q.2).toReal := by
      simpa using ENNReal.toReal_mono (hμtop _) (le_of_lt (hq.2 : 1 < μ q.2))
    have h2 : (μ q.2).toReal ≤ (μ q.2 + S).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hμtop _, hS⟩) le_self_add
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 2)
    · linarith [Real.one_le_sqrt.2 h1]
    · linarith [Real.sqrt_le_sqrt h2]
  have hpos : ∫⁻ z in B, f z ∂ν ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff hf] at h0
    refine hgt (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [(ae_restrict_iff' hB).1 h0] with z hz hzB
    have h1 : 1 < (μ z).toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (hμtop z)).2 hzB
    have h3 : 0 < (√(μ z).toReal - 1) ^ 2 := by
      have : 1 < √(μ z).toReal := Real.lt_sqrt zero_le_one |>.2 (by simpa using h1)
      nlinarith
    exact absurd (hz hzB) (ENNReal.ofReal_pos.2 h3).ne'
  have hvol : ennvolume (Ioi (seqTime 0 ω)) = ⊤ := by
    refine eq_top_iff.2 ?_
    calc (⊤ : ℝ≥0∞) = ennvolume (Ioo (seqTime 0 ω) ⊤) := by
          rw [ennvolume_Ioo, ENNReal.top_sub hω.ne]
      _ ≤ ennvolume (Ioi (seqTime 0 ω)) := measure_mono Ioo_subset_Ioi_self
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ B, f q.2 ∂(ennvolume.prod ν) := by
        have hprod := lintegral_prod_mul (μ := ennvolume.restrict (Ioi (seqTime 0 ω)))
          (ν := ν.restrict B) (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const hf.aemeasurable
        simp only [one_mul, lintegral_const, Measure.restrict_apply_univ] at hprod
        rw [← Measure.prod_restrict, hprod, hvol, ENNReal.top_mul hpos]
    _ ≤ ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ B,
          ENNReal.ofReal ((√(mppPredFactor (hawkesFactor μ h) ω q).toReal - 1) ^ 2)
            ∂(ennvolume.prod ν) := setLIntegral_mono' (measurableSet_Ioi.prod hB) hpt
    _ ≤ mppHellinger ν (hawkesFactor μ h) ω :=
        lintegral_mono_set (prod_mono subset_rfl (subset_univ _))

omit [IsFiniteMeasure ν] in
/-- **The Hellinger integral sees the baseline only up to `ν`-null sets**: if `μ = μ'`
`ν`-almost everywhere, the Hawkes factors of baselines `μ` and `μ'` have the same Hellinger
integral along every path. -/
theorem mppHellinger_hawkesFactor_congr [SFinite ν] (hμ : Measurable μ) (hμ' : Measurable μ')
    (hμμ' : ∀ᵐ z ∂ν, μ z = μ' z) (ω : ℕ → ℝ≥0∞ × E) :
    mppHellinger ν (hawkesFactor μ h) ω = mppHellinger ν (hawkesFactor μ' h) ω := by
  have hN : MeasurableSet {z | μ z ≠ μ' z} := (measurableSet_eq_fun hμ hμ').compl
  have hνN : ν {z | μ z ≠ μ' z} = 0 := ae_iff.1 hμμ'
  have hae : ∀ᵐ q ∂(ennvolume.prod ν), μ q.2 = μ' q.2 := by
    refine measure_mono_null (fun q hq => ?_) (show (ennvolume.prod ν)
      (univ ×ˢ {z | μ z ≠ μ' z}) = 0 by rw [Measure.prod_prod, hνN, mul_zero])
    exact ⟨mem_univ _, hq⟩
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae] with q hq
  rw [mppPredFactor_hawkesFactor, mppPredFactor_hawkesFactor, hq]

/-- **The Girsanov kernels see the baseline only up to `ν`-null sets**: if `μ = μ'`
`ν`-almost everywhere, the Girsanov kernels of the Hawkes factors of baselines `μ` and `μ'`
with respect to the Poisson kernels coincide. -/
theorem girsanovKernel_poissonMPPKernel_hawkesFactor_congr (z₀ : E) (hμ : Measurable μ)
    (hμ' : Measurable μ') (hh : Measurable h) (hμμ' : ∀ᵐ z ∂ν, μ z = μ' z) (n : ℕ) :
    girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n) =
      girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ' h n) := by
  have hN : MeasurableSet {z | μ z ≠ μ' z} := (measurableSet_eq_fun hμ hμ').compl
  have hνN : ν {z | μ z ≠ μ' z} = 0 := ae_iff.1 hμμ'
  have hy : ∀ x q, μ q.2 = μ' q.2 → hawkesFactor μ h n (x, q) = hawkesFactor μ' h n (x, q) :=
    fun x q hq => by simp only [hawkesFactor, hq]
  ext1 x
  rw [girsanovKernel_apply _ (measurable_hawkesFactor hμ hh n),
    girsanovKernel_apply _ (measurable_hawkesFactor hμ' hh n)]
  refine withDensity_congr_ae ?_
  have hae1 : (fun q => hawkesFactor μ h n (x, q)) =ᵐ[markedHazard (poissonMPPKernel ν z₀ n x)]
      fun q => hawkesFactor μ' h n (x, q) := by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel, poissonHazard]
    refine ae_restrict_of_ae (measure_mono_null (fun q hq => ?_) (show (ennvolume.prod ν)
      (univ ×ˢ {z | μ z ≠ μ' z}) = 0 by rw [Measure.prod_prod, hνN, mul_zero]))
    exact ⟨mem_univ _, fun h' => hq (hy x q h')⟩
  have hae2 : ∀ᵐ q ∂(poissonMPPKernel ν z₀ n x), q.1 < ⊤ → μ q.2 = μ' q.2 := by
    rw [poissonMPPKernel_apply]
    refine measure_mono_null (fun q hq => ?_)
      (poissonNextKernel_Iio_top_prod_eq_zero z₀ _ hN hνN)
    by_contra hc
    exact hq fun h1 => by_contra fun h2 => hc ⟨h1, h2⟩
  filter_upwards [hae2] with q hq
  simp only [markedGirsanovDensity, withDensity_congr_ae hae1]
  split_ifs with h1
  · rw [hy x q (hq h1)]
  · rfl

end OtherBaselines

/-! ### Hawkes laws on the half-line, every baseline -/

section HalfLine

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {ν : Measure E}
  [IsFiniteMeasure ν] {μ : E → ℝ≥0∞} {h : ℝ≥0∞ × E × E → ℝ≥0∞}

omit [StandardBorelSpace E] [Nonempty E] in
/-- **The Hellinger integral of a non-trivial Hawkes factor is infinite under the Poisson law,
for every baseline.** Let `P` be the Poisson process with finite mark intensity `ν`, started at
`(0, z₀)`, and `ψ_t(z) = μ(z) + ∑_{i ≥ 1, Tᵢ < t} h(t - Tᵢ, z, Zᵢ)` a linear Hawkes factor
with finite `μ`, `h` and `∫∫∫ h(s, z, z') ds ν(dz) ν(dz') < ∞`. Unless `μ = 1` `ν`-a.e. and
`∫∫ h(s, z, z') ds ν(dz) = 0` for `ν`-a.e. `z'`, `H_∞ = ∞` `P`-almost surely. Three cases:
`ν{μ < 1} > 0` (`ae_mppHellinger_hawkesFactor_eq_top_of_lt_one`, long gaps), `ν{μ > 1} > 0`
(`mppHellinger_hawkesFactor_eq_top_of_one_lt`), and `μ = 1` a.e. with a non-trivial excitation
(`ae_mppHellinger_hawkesFactor_eq_top_of_one_le` with baseline `1`). -/
theorem ae_mppHellinger_hawkesFactor_eq_top (z₀ : E) (hμ : Measurable μ) (hh : Measurable h)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    (hfin : ∫⁻ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ∂ν ≠ ⊤)
    (hnot : ¬ ((∀ᵐ z ∂ν, μ z = 1) ∧
      ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0)) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))),
      mppHellinger ν (hawkesFactor μ h) ω = ⊤ := by
  by_cases hlt : ν {z | μ z < 1} = 0
  · by_cases hgt : ν {z | 1 < μ z} = 0
    · have hμ1 : ∀ᵐ z ∂ν, μ z = 1 := by
        rw [ae_iff]
        refine measure_mono_null (fun z hz => ?_) (measure_union_null hlt hgt)
        rcases lt_or_gt_of_ne (hz : μ z ≠ 1) with h' | h'
        exacts [Or.inl h', Or.inr h']
      have hhnot : ¬ ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0 :=
        fun hh0 => hnot ⟨hμ1, hh0⟩
      filter_upwards [ae_mppHellinger_hawkesFactor_eq_top_of_one_le (ν := ν) (μ := fun _ => 1)
        (h := h) z₀ measurable_const hh (fun _ => le_rfl) (fun _ => ENNReal.one_ne_top) hhtop
        (Or.inr hhnot)] with ω hω
      rw [mppHellinger_hawkesFactor_congr hμ measurable_const hμ1 ω, hω]
    · have hν : ν univ ≠ 0 := fun h0 => hgt (measure_mono_null (subset_univ _) h0)
      filter_upwards [ae_mppLaw_poissonMPPKernel_dirac hν z₀] with ω hω
      exact mppHellinger_hawkesFactor_eq_top_of_one_lt hμ hμtop hhtop hgt (hω.2.1 0)
  · exact ae_mppHellinger_hawkesFactor_eq_top_of_lt_one z₀ hμ hh hfin hlt

omit [StandardBorelSpace E] [Nonempty E] in
/-- **The branching bound makes the excitation integrable**: if `∫∫ h(s, z, z') ds ν(dz) ≤ c < 1`
for every parent mark `z'`, then `∫∫∫ h(s, z, z') ds ν(dz) ν(dz') < ∞` (`ν` finite). -/
theorem lintegral_lintegral_ne_top_of_forall_le {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c) :
    ∫⁻ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ∂ν ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (hc.trans ENNReal.one_lt_top).ne (measure_ne_top ν univ))
    ((lintegral_mono hhc).trans (lintegral_const c).le)

/-- **A subcritical Hawkes law is singular with respect to the Poisson law on `𝓕_∞`, for every
baseline**. Let `P` be the Poisson process with finite mark intensity `ν`
and `Pᴴ` the Hawkes law of baseline `μ` and kernel `h` (`hawkesFactor`), both started at
`(0, z₀)`. Assume `0 < ∫ μ dν < ∞`, the branching ratio `∫∫ h(s, z, z') ds ν(dz) ≤ c < 1` for
every parent mark `z'`, and `μ`, `h` finite. Unless `μ = 1` `ν`-a.e. and the excitation vanishes
for `ν`-a.e. parent mark, `Pᴴ ⟂ P` on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem trim_iSup_mppLaw_hawkesFactor_mutuallySingular (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (hnot : ¬ ((∀ᵐ z ∂ν, μ z = 1) ∧
      ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0)) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ⟂ₘ
      (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) :=
  (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos fun z' =>
    ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne).isMPPLocallyFinite
    |>.trim_iSup_mppLaw_girsanovKernel_mutuallySingular z₀ (measurable_hawkesFactor hμ hh)
      (ae_exists_lt_seqTime_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc)
      (Or.inl (ae_mppHellinger_hawkesFactor_eq_top z₀ hμ hh hμtop hhtop
        (lintegral_lintegral_ne_top_of_forall_le hc hhc) hnot))

/-- **The density on `𝓕_∞` vanishes, for every baseline**: under the hypotheses of
`trim_iSup_mppLaw_hawkesFactor_mutuallySingular`, the Radon–Nikodym derivative of `Pᴴ` with
respect to `P` on `𝓕_∞`, `Λ`, is `0` `P`-almost surely, so `E_P[Λ] = 0`. -/
theorem lintegral_rnDeriv_trim_iSup_mppLaw_hawkesFactor_eq_zero (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (hnot : ¬ ((∀ᵐ z ∂ν, μ z = 1) ∧
      ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0)) :
    ∫⁻ ω, ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)).rnDeriv
        ((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) ω
      ∂((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) =
      0 := by
  rw [lintegral_congr_ae (trim_iSup_mppLaw_hawkesFactor_mutuallySingular z₀ hμ hh hμfin hμpos
    hc hhc hμtop hhtop hnot).rnDeriv_ae_eq_zero]
  simp

/-- **`E Λ = 1` fails on `ℝ⁺` and holds on every finite horizon, for every baseline.** Under the
hypotheses of `trim_iSup_mppLaw_hawkesFactor_mutuallySingular`: on every finite horizon `τ`, the
density `L_τ` of `Pᴴ` with respect to `P` on `𝓕_τ` has `E_P[L_τ] = 1`
(`lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one`), while on `𝓕_∞` the density has `E_P[Λ] = 0`,
and `Pᴴ` is not absolutely continuous with respect to `P`. -/
theorem lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one_and_not_absolutelyContinuous
    (z₀ : E) (hμ : Measurable μ) (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤)
    (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (hnot : ¬ ((∀ᵐ z ∂ν, μ z = 1) ∧
      ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0)) :
    (∀ τ : ℝ, 0 ≤ τ → ∫⁻ ω, mppGirsanovDensityAt (poissonMPPKernel ν z₀) (hawkesFactor μ h)
      (ENNReal.ofReal τ) ω ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))) = 1) ∧
    ∫⁻ ω, ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)).rnDeriv
        ((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
          (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) ω
      ∂((mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) =
      0 ∧
    ¬ (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  refine ⟨fun τ hτ => lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one z₀ hμ hh hμfin hμpos hc
    hhc hτ, lintegral_rnDeriv_trim_iSup_mppLaw_hawkesFactor_eq_zero z₀ hμ hh hμfin hμpos hc hhc
    hμtop hhtop hnot, fun hac => ?_⟩
  have h0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
    (trim_iSup_mppLaw_hawkesFactor_mutuallySingular z₀ hμ hh hμfin hμpos hc hhc hμtop hhtop hnot)
  have h1 := Measure.measure_univ_eq_zero.2 h0
  rw [trim_measurableSet_eq _ MeasurableSet.univ, measure_univ] at h1
  exact one_ne_zero h1

/-- **The Hellinger affinity tends to `0`, for every baseline**: under the hypotheses of
`trim_iSup_mppLaw_hawkesFactor_mutuallySingular`, `E_P[√Lₙ] → 0`, so the density
`Lₙ = poissonPredGirsanovDensityAt` of `Pᴴ` on `𝓕ₙ` tends to `0` in `P`-probability (by Markov's
inequality, not stated here). -/
theorem tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt_hawkesFactor (z₀ : E)
    (hμ : Measurable μ) (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤)
    (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (hc : c < 1)
    (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))]
    (hnot : ¬ ((∀ᵐ z ∂ν, μ z = 1) ∧
      ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0)) :
    Tendsto (fun n : ℕ => ∫⁻ ω, poissonPredGirsanovDensityAt ν (hawkesFactor μ h)
      ((n : ℝ≥0) : ℝ≥0∞) ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀)))) atTop (𝓝 0) :=
  (isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos fun z' =>
    ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne).isMPPLocallyFinite
    |>.tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt z₀ (measurable_hawkesFactor hμ hh)
      (ae_exists_lt_seqTime_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc)
      (Or.inl (ae_mppHellinger_hawkesFactor_eq_top z₀ hμ hh hμtop hhtop
        (lintegral_lintegral_ne_top_of_forall_le hc hhc) hnot))

/-- **Absolute continuity of a Hawkes law on `𝓕_∞`, characterised for every baseline.** For a
subcritical linear Hawkes factor with `μ`, `h` finite and `0 < ∫ μ dν < ∞`, `Pᴴ ≪ P` on `𝓕_∞` iff
`μ = 1` `ν`-a.e. and `∫∫ h(s, z, z') ds ν(dz) = 0` for `ν`-a.e. parent mark `z'`: no excitation, and
the baseline is the reference rate. -/
theorem girsanovKernel_hawkesFactor_absolutelyContinuous_iff (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))] :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ↔
    (∀ᵐ z ∂ν, μ z = 1) ∧ ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0 := by
  refine ⟨fun hac => ?_, fun ⟨hμν, hhν⟩ => ?_⟩
  · by_contra hnot
    exact (lintegral_mppGirsanovDensityAt_hawkesFactor_eq_one_and_not_absolutelyContinuous z₀ hμ
      hh hμfin hμpos hc hhc hμtop hhtop hnot).2.2 hac
  · refine ((isPoissonGirsanovFactor_hawkesFactor hμ hh hμfin hμpos fun z' =>
      ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne).isMPPLocallyFinite
      |>.girsanovKernel_poissonMPPKernel_absolutelyContinuous_iff z₀ (measurable_hawkesFactor hμ hh)
        (ae_exists_lt_seqTime_mppLaw_hawkesFactor z₀ hμ hh hμfin hμpos hc hhc)).2 ?_
    filter_upwards [ae_mppHellinger_hawkesFactor_eq_zero (μ := fun _ => 1)
      (G := fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
      (μ₀ := Measure.dirac (0, z₀)) z₀ (fun n x => girsanovKernel_apply_absolutelyContinuous _
        (measurable_hawkesFactor hμ hh n) x) measurable_const hh (fun _ => le_rfl)
      (ae_of_all _ fun _ => rfl) hhν] with ω hω
    rw [mppHellinger_hawkesFactor_congr (μ' := fun _ => 1) hμ measurable_const hμν ω, hω]
    exact ENNReal.zero_lt_top

/-- **Equivalence of a Hawkes law and the Poisson law on `𝓕_∞`, characterised for every
baseline.** Under the hypotheses of `girsanovKernel_hawkesFactor_absolutelyContinuous_iff`,
`Pᴴ ~ P` on `𝓕_∞` iff `μ = 1` `ν`-a.e. and `∫∫ h(s, z, z') ds ν(dz) = 0` for `ν`-a.e. parent
mark `z'`; otherwise `Pᴴ ⟂ P` (`trim_iSup_mppLaw_hawkesFactor_mutuallySingular`). -/
theorem girsanovKernel_hawkesFactor_equivalent_iff (z₀ : E) (hμ : Measurable μ)
    (hh : Measurable h) (hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤) (hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) (hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) ≤ c)
    (hμtop : ∀ z, μ z ≠ ⊤) (hhtop : ∀ q, h q ≠ ⊤)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))] :
    ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hawkesFactor μ h n))
        (Measure.dirac (0, z₀))).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) ↔
    (∀ᵐ z ∂ν, μ z = 1) ∧ ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(ennvolume.prod ν) = 0 := by
  refine ⟨fun hequiv => (girsanovKernel_hawkesFactor_absolutelyContinuous_iff z₀ hμ hh hμfin
    hμpos hc hhc hμtop hhtop).1 hequiv.1, fun ⟨hμν, hhν⟩ => ?_⟩
  -- the kernels, hence the laws, are those of the baseline `1`, whose factor is positive
  have hG := funext fun n => girsanovKernel_poissonMPPKernel_hawkesFactor_congr (ν := ν)
    (h := h) z₀ hμ measurable_const hh hμν n
  have : ∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n)
      (hawkesFactor (fun _ => 1) h n)) := fun n => by
    rw [← congrFun hG n]
    infer_instance
  have h1 : ∫⁻ _, (1 : ℝ≥0∞) ∂ν = ∫⁻ z, μ z ∂ν :=
    lintegral_congr_ae (hμν.mono fun z hz => hz.symm)
  have hfin : ∀ {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)],
      (∀ n x, G n x ≪ poissonMPPKernel ν z₀ n x) → IsMPPHellingerFinite ν
        (hawkesFactor (fun _ => 1) h) (mppLaw G (Measure.dirac (0, z₀))) := fun hG => by
    filter_upwards [ae_mppHellinger_hawkesFactor_eq_zero (μ₀ := Measure.dirac (0, z₀)) z₀ hG
      measurable_const hh (fun _ => le_rfl) (ae_of_all _ fun _ => rfl) hhν] with ω hω
    rw [hω]
    exact ENNReal.zero_lt_top
  rw [mppLaw_congr hG]
  exact ((isPoissonGirsanovFactor_hawkesFactor measurable_const hh (h1 ▸ hμfin) (h1 ▸ hμpos)
    fun z' => ((hhc z').trans_lt (hc.trans ENNReal.one_lt_top)).ne).isMPPLocallyFinite
    |>.girsanovKernel_poissonMPPKernel_equivalent_iff z₀
      (measurable_hawkesFactor measurable_const hh)
      (ae_exists_lt_seqTime_mppLaw_hawkesFactor z₀ measurable_const hh (h1 ▸ hμfin) (h1 ▸ hμpos)
        hc hhc)
      fun n p => (zero_lt_one.trans_le ((le_refl (1 : ℝ≥0∞)).trans le_self_add)).ne').2
    ⟨hfin fun _ _ => Measure.AbsolutelyContinuous.rfl,
      hfin fun n x => girsanovKernel_apply_absolutelyContinuous _
        (measurable_hawkesFactor measurable_const hh n) x⟩

end HalfLine

end ProbabilityTheory.MarkedPointProcess
