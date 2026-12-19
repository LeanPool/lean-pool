/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanov
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessPredictable

/-!
# The Girsanov density on the natural filtration

Let `P = mppLaw G μ₀` and `Pʸ = mppLaw Gʸ μ₀` be the laws on the canonical space of the marked
point processes with initial law `μ₀` and conditional laws of the next point `Gₙ(Yₙ)`, resp.
`Gʸₙ(Yₙ) = girsanovKernel Gₙ yₙ`, where `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` is the history. The file
`MarkedPointProcessGirsanov` gives the density `Lₙ(Yₙ)` (`mppGirsanovDensity`) of `Pʸ` with
respect to `P` on `σ(Yₙ)`, that is, at the jump times. This file passes to the natural filtration
`𝓕_t` (`mppFiltration`) at a fixed time `t`.

With `Sₙ(h, t) = Gₙ(h)((t, ∞] × E)` and `Sʸₙ(h, t) = Gʸₙ(h)((t, ∞] × E)` the conditional
survival functions of the next point, the candidate density is
`L_t = ∑ₙ 1{Tₙ ≤ t < Tₙ₊₁} Lₙ(Yₙ) Sʸₙ(Yₙ, t) / Sₙ(Yₙ, t)` (`mppGirsanovDensityAt`), with the
strata of `mppStratum`: the stratum `n = 0` is `{t < T₁}` and contains `{t < T₀}`, on which
`L_t = Sʸ₀(Y₀, t) / S₀(Y₀, t)`; the initial law `μ₀` is common to `P` and `Pʸ`. The trace of
an `𝓕_t`-set on a stratum is the trace of a `σ(Yₙ)`-set (`mppFiltration_le_comapOn`), as in the
trace argument in the proof of Jacod's Lemma 3.2 (1975). Disintegrating the next point given
`Yₙ` gives the fixed-time formula on the stratum by writing `Pʸ(Yₙ ∈ C, Tₙ ≤ t < Tₙ₊₁)` as
`∫_{C ∩ {Tₙ ≤ t}} Lₙ Sʸₙ(·, t) d law_P(Yₙ)`.

The only hypotheses are those of `map_mppHist_mppLaw_girsanovKernel` (Markov kernels `Gₙ`, `Gʸₙ`,
measurable `yₙ`) and that each `Gₙ(h)` is carried by `{T > Tₙ(h)} ∪ {T = ∞}`, so that `P` and
`Pʸ` are point processes. No condition on the hazard measures is needed: the survival ratio is
written with `Gₙ` and `Gʸₙ` directly.

What `L_t` misses is the explosion of `Pʸ` before `t`, the event `{Tₙ ≤ t for all n}`, on which
`L_t = 0`. Hence `L` is in general only a supermartingale, and a martingale (with `E L_t = 1`)
exactly as long as `Pʸ` does not explode.

## Main results

* `div_mul_cancel_of_absolutelyContinuous`: `(ν s / μ s) μ s = ν s` when `ν ≪ μ`, `μ s < ∞`.
* `pairwise_disjoint_mppStratum`, `mem_iUnion_mppStratum_iff`: the strata are disjoint and cover
  the increasing paths outside the explosion event `{Tₙ ≤ t for all n}`.
* `setLIntegral_mppHist_preimage_inter_seqStratum`: disintegration of `mppLaw G μ₀` on
  `{Yₙ ∈ C, Tₙ ≤ t < Tₙ₊₁}`.
* `mppLaw_girsanovKernel_inter_mppStratum`: **the density on one stratum**:
  `Pʸ(F ∩ {Tₙ ≤ t < Tₙ₊₁}) = ∫_{F ∩ {Tₙ ≤ t < Tₙ₊₁}} L_t dP` for `F ∈ 𝓕_t`.
* `mppLaw_girsanovKernel_eq_setLIntegral_add`: **Girsanov's theorem on `𝓕_t`**:
  `Pʸ(F) = ∫_F L_t dP + Pʸ(F ∩ {Tₙ ≤ t for all n})` for `F ∈ 𝓕_t`.
* `mppLaw_girsanovKernel_eq_setLIntegral`, `trim_mppLaw_girsanovKernel`: if `Pʸ` does not explode
  before `t`, `Pʸ = L_t · P` on `𝓕_t`.
* `trim_mppLaw_girsanovKernel_absolutelyContinuous`: then `Pʸ ≪ P` on `𝓕_t`.
* `lintegral_mppGirsanovDensityAt`: `E[L_t] = Pʸ(t < Tₙ for some n)`.
* `setLIntegral_mppGirsanovDensityAt_le`, `setLIntegral_mppGirsanovDensityAt_eq`: for `s ≤ t`
  and `F ∈ 𝓕_s`, `∫_F L_t dP ≤ ∫_F L_s dP`, with equality if `Pʸ` does not explode before `t`.

Not done here: `L_t` is not shown to be `𝓕_t`-measurable. On the canonical space the times are
increasing only almost surely, while the measurability results of `MarkedPointProcessMartingale`
need them increasing for every path; so the martingale property is stated in integrated form and
not as a Mathlib `Martingale`. The converse (a law locally absolutely continuous with respect to
`P` is a Girsanov transform) is not treated.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Lemma 3.3, §5).
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer (1979), doi:10.1007/BFb0064907.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### One point -/

section OnePoint

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- If `ν ≪ μ` and `μ s < ∞`, then `(ν s / μ s) μ s = ν s`, including when `μ s = 0`. -/
theorem div_mul_cancel_of_absolutelyContinuous (h : ν ≪ μ) {s : Set α} (hs : μ s ≠ ⊤) :
    ν s / μ s * μ s = ν s := by
  by_cases h0 : μ s = 0
  · simp [h0, h h0]
  · exact ENNReal.div_mul_cancel h0 hs

end OnePoint

/-! ### Strata -/

section Strata

variable {E Ω : Type*} [MeasurableSpace E] {T : ℕ → Ω → ℝ≥0∞}

/-- The strata `{Tₙ ≤ t < Tₙ₊₁}` are pairwise disjoint. -/
theorem pairwise_disjoint_mppStratum (t : ℝ≥0∞) :
    Pairwise (Function.onFun Disjoint fun n => mppStratum T n t) := by
  have key : ∀ m n, m < n → Disjoint (mppStratum T m t) (mppStratum T n t) := by
    intro m n hmn
    refine disjoint_left.2 fun ω hm hn => ?_
    have hTn : T n ω ≤ t := hn.2.1.resolve_left (by omega)
    exact absurd (hm.2.2.trans_le ((monotone_of_mem_mppIncreasing hm.1) hmn)) (not_lt.2 hTn)
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h
  · exact (key n m h).symm

/-- On increasing outcomes, the strata cover `{t < Tₙ for some n}`: the complement is the
explosion event `{Tₙ ≤ t for all n}`. -/
theorem mem_iUnion_mppStratum_iff {ω : Ω} (hω : ω ∈ mppIncreasing T) (t : ℝ≥0∞) :
    ω ∈ ⋃ n, mppStratum T n t ↔ ∃ n, t < T n ω := by
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hn⟩
    exact ⟨n + 1, hn.2.2⟩
  · intro h
    classical
    set n := Nat.find h with hn
    have hlt : t < T n ω := Nat.find_spec h
    rcases n.eq_zero_or_eq_succ_pred with h0 | h0
    · exact mem_iUnion.2 ⟨0, hω, Or.inl rfl,
        hlt.trans_le ((monotone_of_mem_mppIncreasing hω) (by omega))⟩
    · refine mem_iUnion.2 ⟨n.pred, hω, Or.inr (not_lt.1 (Nat.find_min h (by omega))), ?_⟩
      have h1 := hlt
      rw [h0] at h1
      exact h1

/-- An increasing outcome outside every stratum is an explosion before `t`. -/
theorem notMem_iUnion_mppStratum_iff {ω : Ω} (hω : ω ∈ mppIncreasing T) (t : ℝ≥0∞) :
    ω ∉ ⋃ n, mppStratum T n t ↔ ∀ n, T n ω ≤ t := by
  rw [mem_iUnion_mppStratum_iff hω]
  simp only [not_exists, not_lt]

theorem measurableSet_mppIncreasing {mΩ : MeasurableSpace Ω} (hT : ∀ n, Measurable (T n)) :
    MeasurableSet (mppIncreasing T) := by
  rw [show mppIncreasing T = ⋂ n, ({ω | T n ω < T (n + 1) ω} ∪ {ω | T (n + 1) ω = ⊤}) by
    ext ω; simp [mppIncreasing]]
  exact MeasurableSet.iInter fun n => (measurableSet_lt (hT n) (hT (n + 1))).union
    (measurableSet_eq_fun (hT (n + 1)) measurable_const)

theorem measurableSet_mppStratum_of_measurable {mΩ : MeasurableSpace Ω}
    (hT : ∀ n, Measurable (T n)) (n : ℕ) (t : ℝ≥0∞) : MeasurableSet (mppStratum T n t) := by
  have h1 : MeasurableSet {ω | n = 0 ∨ T n ω ≤ t} := by
    by_cases hn : n = 0
    · simp [hn]
    · simpa [hn] using measurableSet_le (hT n) measurable_const
  exact (measurableSet_mppIncreasing hT).inter (h1.inter (measurableSet_lt measurable_const
    (hT (n + 1))))

end Strata

/-! ### Integrals over a stratum on the canonical space -/

section Canonical

variable {E : Type*} [MeasurableSpace E]

/-- The event `{Tₙ ≤ t < Tₙ₊₁}` without the requirement that the whole path be increasing. -/
def seqStratum (n : ℕ) (t : ℝ≥0∞) : Set (ℕ → ℝ≥0∞ × E) :=
  {ω | (n = 0 ∨ seqTime n ω ≤ t) ∧ t < seqTime (n + 1) ω}

theorem measurableSet_seqStratum (n : ℕ) (t : ℝ≥0∞) :
    MeasurableSet (seqStratum (E := E) n t) := by
  have h1 : MeasurableSet {ω : ℕ → ℝ≥0∞ × E | n = 0 ∨ seqTime n ω ≤ t} := by
    by_cases hn : n = 0
    · simp [hn]
    · simpa [hn] using measurableSet_le (measurable_seqTime n) measurable_const
  exact h1.inter (measurableSet_lt measurable_const (measurable_seqTime (n + 1)))

omit [MeasurableSpace E] in
theorem mppStratum_seqTime (n : ℕ) (t : ℝ≥0∞) :
    mppStratum (seqTime (E := E)) n t = mppIncreasing seqTime ∩ seqStratum n t := rfl

/-- The histories `h` whose last time is at most `t` (all histories when `n = 0`). -/
def histLe (n : ℕ) (t : ℝ≥0∞) : Set (Fin (n + 1) → ℝ≥0∞ × E) :=
  {h | n = 0 ∨ (h (Fin.last n)).1 ≤ t}

theorem measurableSet_histLe (n : ℕ) (t : ℝ≥0∞) : MeasurableSet (histLe (E := E) n t) := by
  by_cases hn : n = 0
  · simp [histLe, hn]
  · simpa [histLe, hn] using measurableSet_le (measurable_pi_apply (Fin.last n)).fst
      measurable_const

variable {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)]
  {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]

/-- **Disintegration on a stratum.** Under `mppLaw G μ₀`, the integral of `g(Yₙ)` over
`{Yₙ ∈ C, Tₙ ≤ t < Tₙ₊₁}` is the integral of `g(h) Gₙ(h)((t, ∞] × E)` over the histories
`h ∈ C` with last time at most `t`. -/
theorem setLIntegral_mppHist_preimage_inter_seqStratum (n : ℕ) (t : ℝ≥0∞)
    {C : Set (Fin (n + 1) → ℝ≥0∞ × E)} (hC : MeasurableSet C)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in mppHist seqTime seqMark n ⁻¹' C ∩ seqStratum n t, g (mppHist seqTime seqMark n ω)
        ∂(mppLaw G μ₀) =
      ∫⁻ h in C ∩ histLe n t, g h * G n h (Ioi t ×ˢ univ)
        ∂((mppLaw G μ₀).map (mppHist seqTime seqMark n)) := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark n
  have hC' : MeasurableSet (C ∩ histLe n t) := hC.inter (measurableSet_histLe n t)
  have hI : MeasurableSet (Ioi t ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  set D : Set ((Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) := (C ∩ histLe n t) ×ˢ (Ioi t ×ˢ univ)
    with hD
  have hDm : MeasurableSet D := hC'.prod hI
  have hpre : mppHist seqTime seqMark n ⁻¹' C ∩ seqStratum n t =
      (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) ⁻¹' D := by
    ext ω
    simp only [seqStratum, histLe, hD, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod,
      mem_Ioi, mem_univ, and_true]
    exact and_assoc.symm
  rw [hpre, ← lintegral_indicator (hY.prodMk hW hDm)]
  have hind : ∀ ω, (((fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) ⁻¹'
      D).indicator fun ω => g (mppHist seqTime seqMark n ω)) ω =
      D.indicator (fun p => g p.1) (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) :=
    fun ω => rfl
  simp_rw [hind]
  have hgm : Measurable (D.indicator fun p => g p.1) := (hg.comp measurable_fst).indicator hDm
  rw [← lintegral_map hgm (hY.prodMk hW), map_mppHist_mppNext_mppLaw,
    Measure.lintegral_compProd hgm,
    ← lintegral_indicator hC']
  refine lintegral_congr fun h => ?_
  by_cases hh : h ∈ C ∩ histLe n t
  · rw [indicator_of_mem hh, ← lintegral_indicator_const hI]
    refine lintegral_congr fun q => ?_
    classical
    rw [hD, indicator_apply, indicator_apply]
    simp only [mem_prod, hh, true_and]
  · rw [indicator_of_notMem hh]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun q => ?_)
    exact indicator_of_notMem (fun (hq : (h, q) ∈ D) => hh hq.1) _

end Canonical

/-! ### The Girsanov density at a fixed time -/

section Girsanov

variable {E : Type*} [MeasurableSpace E]
  {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **Ratio of the conditional survival functions** of the next point after the history `h`:
`Sʸₙ(h, t) / Sₙ(h, t)` with `Sₙ(h, t) = Gₙ(h)((t, ∞] × E)` and
`Sʸₙ(h, t) = Gʸₙ(h)((t, ∞] × E)`, `Gʸₙ = girsanovKernel Gₙ yₙ` (with `0 / 0 = 0`). -/
noncomputable def mppGirsanovSurvivalRatio (G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E))
    [∀ n, IsSFiniteKernel (G n)] (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞)
    (n : ℕ) (t : ℝ≥0∞) (h : Fin (n + 1) → ℝ≥0∞ × E) : ℝ≥0∞ :=
  girsanovKernel (G n) (y n) h (Ioi t ×ˢ univ) / G n h (Ioi t ×ˢ univ)

theorem measurable_mppGirsanovSurvivalRatio [∀ n, IsSFiniteKernel (G n)] (n : ℕ) (t : ℝ≥0∞) :
    Measurable (mppGirsanovSurvivalRatio G y n t) :=
  (Kernel.measurable_coe _ (measurableSet_Ioi.prod MeasurableSet.univ)).div
    (Kernel.measurable_coe _ (measurableSet_Ioi.prod MeasurableSet.univ))

/-- `(Sʸₙ / Sₙ) Sₙ = Sʸₙ`, since `Gʸₙ(h) ≪ Gₙ(h)`. -/
theorem mppGirsanovSurvivalRatio_mul [∀ n, IsFiniteKernel (G n)] (hy : ∀ n, Measurable (y n))
    (n : ℕ) (t : ℝ≥0∞) (h : Fin (n + 1) → ℝ≥0∞ × E) :
    mppGirsanovSurvivalRatio G y n t h * G n h (Ioi t ×ˢ univ) =
      girsanovKernel (G n) (y n) h (Ioi t ×ˢ univ) :=
  div_mul_cancel_of_absolutelyContinuous
    (girsanovKernel_apply_absolutelyContinuous (G n) (hy n) h) (measure_ne_top _ _)

/-- **The Girsanov density at time `t`**:
`L_t = ∑ₙ 1{Tₙ ≤ t < Tₙ₊₁} Lₙ(Yₙ) Sʸₙ(Yₙ, t) / Sₙ(Yₙ, t)`, where `Lₙ = mppGirsanovDensity G y n`
is the density on `σ(Yₙ)` and the strata are those of `mppStratum` (the stratum `n = 0` is
`{t < T₁}`). It vanishes on the explosion event `{Tₙ ≤ t for all n}` and on non-increasing
paths. -/
noncomputable def mppGirsanovDensityAt (G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E))
    [∀ n, IsSFiniteKernel (G n)] (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞)
    (t : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∑' n, (mppStratum seqTime n t).indicator (fun ω => mppGirsanovDensity G y n
    (mppHist seqTime seqMark n ω) * mppGirsanovSurvivalRatio G y n t (mppHist seqTime seqMark n ω))
      ω

theorem measurable_mppGirsanovDensityAt [∀ n, IsSFiniteKernel (G n)]
    (hy : ∀ n, Measurable (y n)) (t : ℝ≥0∞) : Measurable (mppGirsanovDensityAt G y t) :=
  Measurable.tsum fun n => (((measurable_mppGirsanovDensity hy n).mul
    (measurable_mppGirsanovSurvivalRatio n t)).comp (measurable_mppHist
      (measurable_seqTime (E := E)) measurable_seqMark n)).indicator
    (measurableSet_mppStratum_of_measurable measurable_seqTime n t)

theorem mppGirsanovDensityAt_of_mem [∀ n, IsSFiniteKernel (G n)] {t : ℝ≥0∞} {n : ℕ}
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime n t) :
    mppGirsanovDensityAt G y t ω = mppGirsanovDensity G y n (mppHist seqTime seqMark n ω) *
      mppGirsanovSurvivalRatio G y n t (mppHist seqTime seqMark n ω) := by
  rw [mppGirsanovDensityAt, tsum_eq_single n, indicator_of_mem hω]
  intro m hm
  exact indicator_of_notMem
    (disjoint_left.1 (pairwise_disjoint_mppStratum t hm.symm) hω) _

theorem mppGirsanovDensityAt_of_notMem [∀ n, IsSFiniteKernel (G n)] {t : ℝ≥0∞}
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∉ ⋃ n, mppStratum seqTime n t) :
    mppGirsanovDensityAt G y t ω = 0 :=
  tsum_eq_zero_iff.2 fun n => indicator_of_notMem (fun h => hω (mem_iUnion.2 ⟨n, h⟩)) _

variable {μ₀ : Measure (ℝ≥0∞ × E)}

/-- **Girsanov's theorem on `𝓕_t`, one stratum** (Jacod 1975, §5). Let `P = mppLaw G μ₀` and
`Pʸ = mppLaw Gʸ μ₀` with `Gʸₙ = girsanovKernel Gₙ yₙ`, the kernels being Markov and each `Gₙ(h)`
carried by `{T > Tₙ(h)} ∪ {T = ∞}`. For every `F ∈ 𝓕_t` and every `n`,
`Pʸ(F ∩ {Tₙ ≤ t < Tₙ₊₁}) = ∫_{F ∩ {Tₙ ≤ t < Tₙ₊₁}} L_t dP`. -/
theorem mppLaw_girsanovKernel_inter_mppStratum [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {t : ℝ≥0∞}
    {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] F)
    (n : ℕ) :
    mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ (F ∩ mppStratum seqTime n t) =
      ∫⁻ ω in F ∩ mppStratum seqTime n t, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) := by
  have hincy : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (G n) (hy n) x).ae_le (hG n x)
  have hinc : ∀ᵐ ω ∂(mppLaw G μ₀), ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top hG
  obtain ⟨C, hC, hFC⟩ := mppFiltration_le_comapOn _ _ n t F hF
  rw [hFC]
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hS := (hY hC).inter (measurableSet_seqStratum n t)
  have hI := measurableSet_mppIncreasing (measurable_seqTime (E := E))
  have hsplit : mppHist seqTime seqMark n ⁻¹' C ∩ mppStratum seqTime n t =
      (mppHist seqTime seqMark n ⁻¹' C ∩ seqStratum n t) ∩ mppIncreasing seqTime := by
    rw [mppStratum_seqTime]
    ext ω
    simp only [mem_inter_iff]
    tauto
  rw [hsplit, setLIntegral_congr_fun (hS.inter hI)
    (g := fun ω => mppGirsanovDensity G y n (mppHist seqTime seqMark n ω) *
      mppGirsanovSurvivalRatio G y n t (mppHist seqTime seqMark n ω)) (fun ω hω =>
        mppGirsanovDensityAt_of_mem (by rw [mppStratum_seqTime]; exact ⟨hω.2, hω.1.2⟩)),
    measure_inter_conull (ae_iff.1 hincy),
    setLIntegral_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 (ae_iff.1 hinc))),
    ← setLIntegral_one]
  have h1 := setLIntegral_mppHist_preimage_inter_seqStratum
    (G := fun n => girsanovKernel (G n) (y n)) (μ₀ := μ₀) n t hC (g := fun _ => 1) measurable_const
  have h2 := setLIntegral_mppHist_preimage_inter_seqStratum (G := G) (μ₀ := μ₀) n t hC
    ((measurable_mppGirsanovDensity (G := G) hy n).mul
      (measurable_mppGirsanovSurvivalRatio (G := G) (y := y) n t))
  simp only [one_mul] at h1
  simp only [Pi.mul_apply] at h2
  rw [h1, h2, map_mppHist_mppLaw_girsanovKernel hy n, setLIntegral_withDensity_eq_setLIntegral_mul
    _ (measurable_mppGirsanovDensity (G := G) hy n) (Kernel.measurable_coe _
      (measurableSet_Ioi.prod MeasurableSet.univ)) (hC.inter (measurableSet_histLe n t))]
  refine lintegral_congr fun h => ?_
  simp only [Pi.mul_apply]
  rw [mul_assoc, mppGirsanovSurvivalRatio_mul hy]

/-- **Girsanov's theorem on `𝓕_t`** (Jacod 1975, §5). Under the hypotheses of
`mppLaw_girsanovKernel_inter_mppStratum`, for every `F ∈ 𝓕_t`,
`Pʸ(F) = ∫_F L_t dP + Pʸ(F ∩ {Tₙ ≤ t for all n})`: the density `L_t` accounts for all of `Pʸ` on
`𝓕_t` except the explosion of `Pʸ` before `t`. -/
theorem mppLaw_girsanovKernel_eq_setLIntegral_add [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {t : ℝ≥0∞}
    {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] F) :
    mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ F =
      ∫⁻ ω in F, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) +
        mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ (F ∩ {ω | ∀ n, seqTime n ω ≤ t}) := by
  have hincy : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (G n) (hy n) x).ae_le (hG n x)
  have hFm : MeasurableSet F :=
    (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t F hF
  have hSn : ∀ n, MeasurableSet (F ∩ mppStratum seqTime n t) := fun n =>
    hFm.inter (measurableSet_mppStratum_of_measurable measurable_seqTime n t)
  have hU : MeasurableSet (⋃ n, mppStratum (seqTime (E := E)) n t) :=
    MeasurableSet.iUnion fun n => measurableSet_mppStratum_of_measurable measurable_seqTime n t
  have hd : Pairwise (Function.onFun Disjoint fun n => F ∩ mppStratum (seqTime (E := E)) n t) :=
    fun i j hij => ((pairwise_disjoint_mppStratum t) hij).mono inter_subset_right
      inter_subset_right
  have hL : ∫⁻ ω in F, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) =
      ∑' n, mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ (F ∩ mppStratum seqTime n t) := by
    rw [← lintegral_inter_add_sdiff _ F hU, setLIntegral_eq_zero (hFm.diff hU)
      fun ω hω => mppGirsanovDensityAt_of_notMem hω.2, add_zero, inter_iUnion,
      lintegral_iUnion hSn hd]
    exact tsum_congr fun n => (mppLaw_girsanovKernel_inter_mppStratum hy hG hF n).symm
  have hE : F \ ⋃ n, mppStratum (seqTime (E := E)) n t =ᵐ[mppLaw (fun n => girsanovKernel (G n)
      (y n)) μ₀] F ∩ {ω | ∀ n, seqTime n ω ≤ t} := by
    filter_upwards [hincy] with ω hω
    exact and_congr_right fun _ => notMem_iUnion_mppStratum_iff hω t
  rw [hL, ← measure_inter_add_sdiff F hU, measure_congr hE, inter_iUnion, measure_iUnion hd hSn]

/-- **Girsanov's theorem on `𝓕_t`, non-explosive case.** If moreover `Pʸ` does not explode
before `t` (`t < Tₙ` for some `n`, `Pʸ`-almost surely), then `Pʸ(F) = ∫_F L_t dP` for every
`F ∈ 𝓕_t`. -/
theorem mppLaw_girsanovKernel_eq_setLIntegral [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {t : ℝ≥0∞}
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀), ∃ n, t < seqTime n ω)
    {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] F) :
    mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ F =
      ∫⁻ ω in F, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) := by
  have h0 : mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀
      (F ∩ {ω | ∀ n, seqTime n ω ≤ t}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hexpl)
    rintro ⟨n, hn⟩
    exact not_lt.2 (hω.2 n) hn
  rw [mppLaw_girsanovKernel_eq_setLIntegral_add hy hG hF, h0, add_zero]

/-- **The density of `Pʸ` on `𝓕_t` is `L_t`**: if `Pʸ` does not explode before `t`, the
restrictions of `Pʸ` and of `L_t · P` to `𝓕_t` coincide. -/
theorem trim_mppLaw_girsanovKernel [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {t : ℝ≥0∞}
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀), ∃ n, t < seqTime n ω) :
    (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) =
      ((mppLaw G μ₀).withDensity (mppGirsanovDensityAt G y t)).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) := by
  refine @Measure.ext _ (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t) _ _
    fun F hF => ?_
  rw [trim_measurableSet_eq _ hF, trim_measurableSet_eq _ hF,
    withDensity_apply _ ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t F
      hF)]
  exact mppLaw_girsanovKernel_eq_setLIntegral hy hG hexpl hF

/-- **Absolute continuity on `𝓕_t`**: if `Pʸ` does not explode before `t`, then `Pʸ ≪ P` on
`𝓕_t`. -/
theorem trim_mppLaw_girsanovKernel_absolutelyContinuous [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {t : ℝ≥0∞}
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀), ∃ n, t < seqTime n ω) :
    (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) ≪
      (mppLaw G μ₀).trim
        ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le t) := by
  refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
  rw [trim_measurableSet_eq _ hF] at h0 ⊢
  rw [mppLaw_girsanovKernel_eq_setLIntegral hy hG hexpl hF]
  exact setLIntegral_measure_zero _ _ h0

/-- **Total mass**: `E[L_t] = Pʸ(t < Tₙ for some n)`. -/
theorem lintegral_mppGirsanovDensityAt [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) (t : ℝ≥0∞) :
    ∫⁻ ω, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) =
      mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ {ω | ∃ n, t < seqTime n ω} := by
  have h := mppLaw_girsanovKernel_eq_setLIntegral_add (μ₀ := μ₀) hy hG (t := t)
    (@MeasurableSet.univ _ (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t))
  have hm : MeasurableSet {ω : ℕ → ℝ≥0∞ × E | ∀ n, seqTime n ω ≤ t} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (measurable_seqTime n) measurable_const
  rw [univ_inter, Measure.restrict_univ, ← measure_add_measure_compl hm] at h
  have hc : {ω : ℕ → ℝ≥0∞ × E | ∀ n, seqTime n ω ≤ t}ᶜ = {ω | ∃ n, t < seqTime n ω} := by
    ext ω
    simp
  rw [← hc]
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 (by rw [add_comm, ← h, add_comm])

/-- **`L` is a supermartingale** (in integrated form): for `s ≤ t` and `F ∈ 𝓕_s`,
`∫_F L_t dP ≤ ∫_F L_s dP`; the defect is the mass of the explosions of `Pʸ` in `(s, t]`. -/
theorem setLIntegral_mppGirsanovDensityAt_le [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {s t : ℝ≥0∞} (hst : s ≤ t)
    {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark s] F) :
    ∫⁻ ω in F, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) ≤
      ∫⁻ ω in F, mppGirsanovDensityAt G y s ω ∂(mppLaw G μ₀) := by
  have hFt := (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).mono hst F hF
  have hs := mppLaw_girsanovKernel_eq_setLIntegral_add (μ₀ := μ₀) hy hG hF
  have ht := mppLaw_girsanovKernel_eq_setLIntegral_add (μ₀ := μ₀) hy hG hFt
  refine ENNReal.le_of_add_le_add_right (measure_ne_top
    (mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀) (F ∩ {ω | ∀ n, seqTime n ω ≤ s})) ?_
  rw [← hs]
  calc _ ≤ ∫⁻ ω in F, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) +
        mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ (F ∩ {ω | ∀ n, seqTime n ω ≤ t}) :=
      add_le_add_right (measure_mono (inter_subset_inter_right _
        (show {ω | ∀ n, seqTime n ω ≤ s} ⊆ {ω : ℕ → ℝ≥0∞ × E | ∀ n, seqTime n ω ≤ t} from
          fun ω hω n => (hω n).trans hst))) _
    _ = _ := ht.symm

/-- **Martingale property** (in integrated form): if `Pʸ` does not explode before `t`, then for
`s ≤ t` and `F ∈ 𝓕_s`, `∫_F L_t dP = ∫_F L_s dP`. -/
theorem setLIntegral_mppGirsanovDensityAt_eq [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] [IsProbabilityMeasure μ₀]
    (hy : ∀ n, Measurable (y n))
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {s t : ℝ≥0∞} (hst : s ≤ t)
    (hexpl : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀), ∃ n, t < seqTime n ω)
    {F : Set (ℕ → ℝ≥0∞ × E)}
    (hF : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark s] F) :
    ∫⁻ ω in F, mppGirsanovDensityAt G y t ω ∂(mppLaw G μ₀) =
      ∫⁻ ω in F, mppGirsanovDensityAt G y s ω ∂(mppLaw G μ₀) := by
  have hexpl' : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀),
      ∃ n, s < seqTime n ω := by
    filter_upwards [hexpl] with ω ⟨n, hn⟩
    exact ⟨n, hst.trans_lt hn⟩
  rw [← mppLaw_girsanovKernel_eq_setLIntegral hy hG hexpl
    ((mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).mono hst F hF),
    ← mppLaw_girsanovKernel_eq_setLIntegral hy hG hexpl' hF]

end Girsanov

end ProbabilityTheory.MarkedPointProcess
