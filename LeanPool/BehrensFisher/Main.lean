/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.BehrensFisher.Measurability
public import LeanPool.BehrensFisher.Student

/- Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution",
   arXiv:2611.06987 v2 (2026). -/

/-!
# Main results

* `BehrensFisher.plugin_inequality` — Taraldsen's Theorem 1 (the plug-in inequality), for real
  location errors and any measurable nonnegative positively homogeneous `N`.  The threshold `d`
  need not be measurable.
  `BehrensFisher.plugin_inequality_measurable` is the same statement for a measurable `d`, as in
  the paper, with the measurability of the event exported.
* `BehrensFisher.gaussian_concentration` — Proposition 1.
* `BehrensFisher.measurable_fiducialHalfWidth`, `BehrensFisher.measurable_fiducialUpperWidth`,
  `BehrensFisher.measurable_threshold` (`BehrensFisher/Measurability.lean`) — Lemma 1,
  measurability of `d*`, by Taraldsen's argument (Tonelli and sections).
* `BehrensFisher.behrensFisher_conservative_samples` — **the main result**: for independent
  normal samples `Y_i = (Y_{i1}, …, Y_{in_i})`, `n_i ≥ 2`, from `N(μ_i, σ_i²)`, the fiducial
  interval `∑ a_i xbar_i ± d*(S)` for `θ = ∑ a_i μ_i` has measurable coverage event `E`.
  For any finite collection of groups, coefficients `a` and positive `σ_i`, Taraldsen's
  normal-sample result gives `1 - ε` as a lower bound for coverage when `0 < ε < 1`.
  The Lean bound `ENNReal.ofReal (1 - ε) ≤ P E` also covers `ε ≥ 1`, where its left side is zero.
* `BehrensFisher.behrensFisher_interval_samples`, `BehrensFisher.behrensFisher_lowerBound_samples`
  — the same with the event written as `θ ∈ [∑ a_i xbar_i - d*(S), ∑ a_i xbar_i + d*(S)]` and
  `θ ∈ [∑ a_i xbar_i - d₊(S), ∞)`.
* `BehrensFisher.behrensFisher_conservative_oneSided_samples` — the one-sided version.
* `BehrensFisher.behrensFisher_conservative`, `BehrensFisher.behrensFisher_conservative_oneSided`
  — the same statements from the sufficient statistics: the pairs `(xbar_i, s_i)` are independent
  across groups, `xbar_i ⊥ s_i`, `xbar_i ~ N(μ_i, σ_i²/n_i)`, `(n_i-1) s_i²/σ_i² ~ χ²_{n_i-1}`,
  `s_i ≥ 0`.  For normal samples these facts are Student's theorem
  (`BehrensFisher/Student.lean`), which turns the sample statements into these.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

/-- **Theorem 1 (Taraldsen's plug-in inequality).** Let `X` and `S` be independent random vectors,
`S > 0` almost surely, and let the law of `X` satisfy the concentration condition.  If a threshold
`d` controls the scaled sum of pivots pointwise in the scale vector, display (1),
then it controls the sum with the observed scales plugged in, display (2). -/
theorem plugin_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → ℝ} (hN : PosHom N) {X S : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hS : ∀ i, Measurable (S i))
    (hSpos : ∀ᵐ ω ∂P, ∀ i, 0 < S i ω)
    (hXS : IndepFun (fun ω i => X i ω) (fun ω i => S i ω) P)
    {w : ι → ℝ} (hconc : Concentration N (P.map fun ω i => X i ω) w)
    (ε : ℝ) (d : (ι → ℝ) → ℝ)
    (h1 : ∀ s : ι → ℝ, (∀ i, 0 < s i) →
      ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, s i * (X i ω / S i ω)) ≤ d s}) :
    ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, X i ω) ≤ d (fun i => S i ω)} := by
  exact plugin_inequality' hN hX hS hSpos hXS hconc ε d h1

/-- **Proposition 1.** Independent centred normal errors with variances `v_i > 0` satisfy the
concentration condition with weights `w_i = v_i / ∑_j v_j`. -/
theorem gaussian_concentration {N : ℝ → ℝ} (hN : PosHom N) (hk : Nonempty ι)
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Concentration N (Measure.pi fun i => gaussianReal 0 (v i))
      (fun i => (v i : ℝ) / ∑ j, (v j : ℝ)) := by
  exact gaussian_concentration' hN hk v hv

/-- The Behrens–Fisher statement for the smallest admissible threshold `d*` of a general `N`,
for any coefficients `a` (zero coefficients allowed).  The groups with `a_i = 0` are dropped:
they do not enter the error `∑ a_i (xbar_i - μ_i)`, and `S_i = 0` makes them drop out of `d*`.
The event is measurable, by Lemma 1 (`measurable_threshold`). -/
theorem bf_threshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ → ℝ} (hN : PosHom N)
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i)
    (μ : ι → ℝ) (σ : ι → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (xbar s : ι → Ω → ℝ) (hxm : ∀ i, Measurable (xbar i)) (hsm : ∀ i, Measurable (s i))
    (hindep : iIndepFun (fun i ω => (xbar i ω, s i ω)) P)
    (hwithin : ∀ i, IndepFun (xbar i) (s i) P)
    (hxbar : ∀ i, HasLaw (xbar i) (gaussianReal (μ i) (σ i ^ 2 / n i)) P)
    (hs : ∀ i, HasLaw (fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((n i - 1 : ℕ) : ℝ)) P)
    (hs0 : ∀ i ω, 0 ≤ s i ω)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | N (∑ i, a i * xbar i ω - ∑ i, a i * μ i) ≤
      threshold N (studentTVec fun i => n i - 1) (ENNReal.ofReal (1 - ε))
        (fun i => |a i| * s i ω / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, a i * xbar i ω - ∑ i, a i * μ i) ≤
      threshold N (studentTVec fun i => n i - 1) (ENNReal.ofReal (1 - ε))
        (fun i => |a i| * s i ω / Real.sqrt (n i))} := by
  classical
  have hν : ∀ i, 0 < n i - 1 := fun i => by have := hn i; omega
  have := isProbabilityMeasure_studentTVec hν
  refine ⟨measurableSet_threshold_event hN.measurable _ _
    ((Finset.measurable_sum _ fun i _ => measurable_const.mul (hxm i)).sub measurable_const)
    (fun i => (measurable_const.mul (hsm i)).div measurable_const), ?_⟩
  have ha' : ENNReal.ofReal (1 - ε) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  set ι' := {i // a i ≠ 0}
  have key := bf_general (ι := ι') hN (fun j => n j) (fun j => hn j) (fun j => μ j)
    (fun j => σ j) (fun j => hσ j) (fun j => a j) (fun j => j.property) (fun j => xbar j)
    (fun j => s j) (fun j => hxm j) (fun j => hsm j) (hindep.precomp Subtype.val_injective)
    (fun j => hwithin j) (fun j => hxbar j) (fun j => hs j) (fun j => hs0 j) ε
    (threshold N (studentTVec fun j : ι' => n j - 1) (ENNReal.ofReal (1 - ε)))
    (fun s' _ => by
      have := isProbabilityMeasure_studentTVec (fun j : ι' => hν j)
      exact (threshold_mem hN ha' s').2)
  refine key.trans (le_of_eq (congrArg P (Set.ext fun ω => ?_)))
  simp only [Set.mem_ofPred_eq]
  have hz : ∀ i, ¬ a i ≠ 0 → a i = 0 := fun i hi => not_not.1 hi
  rw [sum_eq_sum_subtype (p := fun i => a i ≠ 0) (f := fun i => a i * xbar i ω)
      (fun i hi => by simp [hz i hi]),
    sum_eq_sum_subtype (p := fun i => a i ≠ 0) (f := fun i => a i * μ i)
      (fun i hi => by simp [hz i hi]),
    threshold, threshold, sInf_studentTVec_restrict (p := fun i => a i ≠ 0) hν hN.measurable _
      (fun i hi => by simp [hz i hi])]

lemma threshold_max_eq (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) :
    threshold (fun x => max x 0) (studentTVec ν) (ENNReal.ofReal (1 - ε)) s =
      fiducialUpperWidth ν ε s := by
  unfold threshold fiducialUpperWidth
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  have hset : 0 ≤ t → {T : ι → ℝ | max (∑ i, s i * T i) 0 ≤ t} = {T | ∑ i, s i * T i ≤ t} :=
    fun ht => Set.ext fun T => by simp [max_le_iff, ht]
  constructor
  · rintro ⟨ht, h⟩; exact ⟨ht, by rwa [hset ht] at h⟩
  · rintro ⟨ht, h⟩; exact ⟨ht, by rwa [hset ht]⟩

/-- **Validity of the Behrens–Fisher solution (Taraldsen 2026), sufficient-statistic form.**
For independent groups with sample means `xbar_i ~ N(μ_i, σ_i²/n_i)` and sample standard deviations
`s_i ≥ 0`, `(n_i-1) s_i²/σ_i² ~ χ²_{n_i-1}`, `xbar_i ⊥ s_i`, `n_i ≥ 2`, `σ_i > 0`, and any
coefficients `a_i`, the fiducial interval `∑ a_i xbar_i ± d*(S)`, `S_i = |a_i| s_i / √n_i`, covers
`θ = ∑ a_i μ_i` with probability at least `1 - ε` for the published range `0 < ε < 1`.
The coverage event is measurable, and the Lean statement also covers `ε ≥ 1`, in which case
`ENNReal.ofReal (1 - ε)` is zero. -/
theorem behrensFisher_conservative {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i)
    (μ : ι → ℝ) (σ : ι → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (xbar s : ι → Ω → ℝ) (hxm : ∀ i, Measurable (xbar i)) (hsm : ∀ i, Measurable (s i))
    (hindep : iIndepFun (fun i ω => (xbar i ω, s i ω)) P)
    (hwithin : ∀ i, IndepFun (xbar i) (s i) P)
    (hxbar : ∀ i, HasLaw (xbar i) (gaussianReal (μ i) (σ i ^ 2 / n i)) P)
    (hs : ∀ i, HasLaw (fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((n i - 1 : ℕ) : ℝ)) P)
    (hs0 : ∀ i ω, 0 ≤ s i ω)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | |∑ i, a i * xbar i ω - ∑ i, a i * μ i| ≤
      fiducialHalfWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | |∑ i, a i * xbar i ω - ∑ i, a i * μ i| ≤
      fiducialHalfWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} := by
  exact bf_threshold posHom_abs n hn μ σ hσ a xbar s hxm hsm hindep hwithin hxbar hs hs0 ε hε

/-- **One-sided version, sufficient-statistic form.**  The event `θ ≥ ∑ a_i xbar_i - d₊(S)` is
measurable and has probability at least `1 - ε`.  For `0 < ε ≤ 1/2` this is the one-sided fiducial
bound; for `ε > 1/2`, `d₊` is truncated at `0` and is no longer the fiducial bound, but the
inequality still holds. -/
theorem behrensFisher_conservative_oneSided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i)
    (μ : ι → ℝ) (σ : ι → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (xbar s : ι → Ω → ℝ) (hxm : ∀ i, Measurable (xbar i)) (hsm : ∀ i, Measurable (s i))
    (hindep : iIndepFun (fun i ω => (xbar i ω, s i ω)) P)
    (hwithin : ∀ i, IndepFun (xbar i) (s i) P)
    (hxbar : ∀ i, HasLaw (xbar i) (gaussianReal (μ i) (σ i ^ 2 / n i)) P)
    (hs : ∀ i, HasLaw (fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((n i - 1 : ℕ) : ℝ)) P)
    (hs0 : ∀ i ω, 0 ≤ s i ω)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | ∑ i, a i * xbar i ω - ∑ i, a i * μ i ≤
      fiducialUpperWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | ∑ i, a i * xbar i ω - ∑ i, a i * μ i ≤
      fiducialUpperWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} := by
  have hν : ∀ i, 0 < n i - 1 := fun i => by have := hn i; omega
  refine ⟨measurableSet_le
    ((Finset.measurable_sum _ fun i _ => measurable_const.mul (hxm i)).sub measurable_const)
    ((measurable_fiducialUpperWidth hν ε).comp (measurable_pi_iff.2 fun i =>
      (measurable_const.mul (hsm i)).div measurable_const)), ?_⟩
  have key := (bf_threshold posHom_pos n hn μ σ hσ a xbar s hxm hsm hindep hwithin hxbar hs hs0
    ε hε).2
  refine key.trans (measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, threshold_max_eq] at hω ⊢
  exact le_trans (le_max_left _ _) hω

/-! ## From the raw samples -/

section Samples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ι → ℕ} {μ : ι → ℝ} {σ : ι → ℝ≥0} {Y : (i : ι) → Ω → Fin (n i) → ℝ}

omit [Fintype ι] in
/-- Student's theorem turns normal samples into the sufficient-statistic hypotheses. -/
lemma sufficient_of_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P) :
    (∀ i, Measurable fun ω => sampleMean (Y i ω)) ∧
    (∀ i, Measurable fun ω => Real.sqrt (sampleVariance (Y i ω))) ∧
    iIndepFun (fun i ω => (sampleMean (Y i ω), Real.sqrt (sampleVariance (Y i ω)))) P ∧
    (∀ i, IndepFun (fun ω => sampleMean (Y i ω)) (fun ω => Real.sqrt (sampleVariance (Y i ω))) P) ∧
    (∀ i, HasLaw (fun ω => sampleMean (Y i ω)) (gaussianReal (μ i) (σ i ^ 2 / n i)) P) ∧
    (∀ i, HasLaw (fun ω => ((n i - 1 : ℕ) : ℝ) * Real.sqrt (sampleVariance (Y i ω)) ^ 2 /
      (σ i : ℝ) ^ 2) (TauCeti.Probability.chiSquaredMeasure ((n i - 1 : ℕ) : ℝ)) P) := by
  have hv : ∀ i, σ i ^ 2 ≠ 0 := fun i => pow_ne_zero 2 (hσ i)
  refine ⟨fun i => (measurable_sampleMean _).comp (hYm i),
    fun i => ((measurable_sampleVariance _).comp (hYm i)).sqrt,
    hindep.comp (fun i y => (sampleMean y, Real.sqrt (sampleVariance y))) (fun i => by fun_prop),
    fun i => ((hY i).indepFun_sampleMean_sampleVariance (hn i) (hv i)).comp measurable_id
      (by fun_prop : Measurable Real.sqrt),
    fun i => (hY i).sampleMean_gaussianSample (hn i) (hv i), fun i => ?_⟩
  refine ((hY i).sampleVariance_gaussianSample (hn i) (hv i)).congr (ae_of_all _ fun ω => ?_)
  simp only [Real.sq_sqrt (sampleVariance_nonneg _), NNReal.coe_pow]

/-- **Validity of the Behrens–Fisher solution (Taraldsen 2026).**  Let `Y_i = (Y_{i1}, …, Y_{in_i})`
be independent samples, `Y_{ij}` i.i.d. `N(μ_i, σ_i²)` with `σ_i > 0` and `n_i ≥ 2`, with sample
means `xbar_i` and sample standard deviations `s_i` (divisor `n_i - 1`).  For any linear combination
`θ = ∑ a_i μ_i`, the fiducial interval `∑ a_i xbar_i ± d*(S)`, `S_i = |a_i| s_i / √n_i`, where
`d*` is the `(1-ε)`-quantile of `|∑ S_i T_i|` for independent `T_i ~ t_{n_i-1}`, covers `θ`
with probability at least `1 - ε` for `0 < ε < 1` and every value of the unknown variances, as
in Taraldsen's paper. The coverage event is measurable. The Lean statement also covers
`ε ≥ 1`, where `ENNReal.ofReal (1 - ε)` is zero. -/
theorem behrensFisher_conservative_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω |
      |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω |
      |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sufficient_of_samples hn hσ hYm hindep hY
  exact behrensFisher_conservative n hn μ σ hσ a _ _ h1 h2 h3 h4 h5 h6
    (fun _ _ => Real.sqrt_nonneg _) ε hε

/-- **One-sided version from the raw samples.**  The event `θ ≥ ∑ a_i xbar_i - d₊(S)` is measurable
and has probability at least `1 - ε`, where `d₊` is the `(1-ε)`-quantile of `∑ S_i T_i` truncated at
`0` (the one-sided fiducial bound when `0 < ε ≤ 1/2`). -/
theorem behrensFisher_conservative_oneSided_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0)
    (a : ι → ℝ) (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω |
      ∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i ≤
        fiducialUpperWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω |
      ∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i ≤
        fiducialUpperWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sufficient_of_samples hn hσ hYm hindep hY
  exact behrensFisher_conservative_oneSided n hn μ σ hσ a _ _ h1 h2 h3 h4 h5 h6
    (fun _ _ => Real.sqrt_nonneg _) ε hε

/-- **Coverage of the fiducial interval, from the raw samples.**  The event
`θ ∈ [∑ a_i xbar_i - d*(S), ∑ a_i xbar_i + d*(S)]`, `θ = ∑ a_i μ_i`, is measurable and has
probability at least `1 - ε` for `0 < ε < 1`, the range of Taraldsen's normal-sample result.
For `ε ≥ 1` the formal lower bound `ENNReal.ofReal (1 - ε)` is zero. -/
theorem behrensFisher_interval_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | ∑ i, a i * μ i ∈ Set.Icc
      (∑ i, a i * sampleMean (Y i ω) - fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))
      (∑ i, a i * sampleMean (Y i ω) + fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | ∑ i, a i * μ i ∈ Set.Icc
      (∑ i, a i * sampleMean (Y i ω) - fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))
      (∑ i, a i * sampleMean (Y i ω) + fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} := by
  have hset : {ω | ∑ i, a i * μ i ∈ Set.Icc
      (∑ i, a i * sampleMean (Y i ω) - fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))
      (∑ i, a i * sampleMean (Y i ω) + fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} =
      {ω | |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset]
  exact behrensFisher_conservative_samples hn hσ a hYm hindep hY ε hε

/-- **Kao's one-sided lower bound, from the raw samples.** The event
`θ ∈ [∑ a_i xbar_i - d₊(S), ∞)` is measurable and has probability at least `1 - ε`.
This is the fiducial lower bound for `0 < ε ≤ 1/2`. The formal statement uses the width
truncated at zero for all positive `ε`. -/
theorem behrensFisher_lowerBound_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | ∑ i, a i * μ i ∈ Set.Ici
      (∑ i, a i * sampleMean (Y i ω) - fiducialUpperWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | ∑ i, a i * μ i ∈ Set.Ici
      (∑ i, a i * sampleMean (Y i ω) - fiducialUpperWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} := by
  have hset : {ω | ∑ i, a i * μ i ∈ Set.Ici
      (∑ i, a i * sampleMean (Y i ω) - fiducialUpperWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} =
      {ω | ∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i ≤
        fiducialUpperWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact behrensFisher_conservative_oneSided_samples hn hσ a hYm hindep hY ε hε

end Samples

end BehrensFisher
