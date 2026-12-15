/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.BehrensFisher.Model

/- Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution",
   arXiv:2611.06987 v2 (2026). -/

/-!
# Measurability of the smallest admissible threshold (Taraldsen, Lemma 1)

Taraldsen's argument: the indicator `(s, t, T) ↦ 1{N(∑ s_i T_i) ≤ t}` is measurable, so
`(s, t) ↦ F_s(t) = pr(N(∑ s_i T_i) ≤ t)` is measurable by Tonelli, and `A = {(s, t) : F_s(t) ≥ a}`
is a measurable set.  Since the infimum in (5) is attained,
`{s : d*(s) ≤ t} = {s : F_s(t) ≥ a}` is the `t`-section of `A`, hence measurable.

* `measurable_cdf_scaledSum` — joint measurability of `(s, t) ↦ F_s(t)`.
* `threshold_le_iff_of_lt_one` — `d*(s) ≤ t ↔ 0 ≤ t ∧ F_s(t) ≥ a`.
* `measurable_threshold` — `d*` is measurable on all of `ℝ^k` (so also on `(0,∞)^k`).
* `measurable_fiducialHalfWidth`, `measurable_fiducialUpperWidth` — the Behrens–Fisher widths.
* `measurableSet_threshold_event` — events `{N(Z) ≤ d*(S)}` are measurable for measurable `Z`, `S`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

section Threshold

variable {N : ℝ → ℝ} {ν : Measure (ι → ℝ)} {a : ℝ≥0∞}

/-- **Tonelli step.** The distribution function `(s, t) ↦ F_s(t) = ν {T | N(∑ s_i T_i) ≤ t}` is
jointly measurable in the scale vector `s` and the level `t`. -/
theorem measurable_cdf_scaledSum (hN : Measurable N) (ν : Measure (ι → ℝ)) [SFinite ν] :
    Measurable fun p : (ι → ℝ) × ℝ => ν {T | N (∑ i, p.1 i * T i) ≤ p.2} := by
  have hE : MeasurableSet
      {q : ((ι → ℝ) × ℝ) × (ι → ℝ) | N (∑ i, q.1.1 i * q.2 i) ≤ q.1.2} := by
    refine measurableSet_le (hN.comp (Finset.measurable_sum _ fun i _ => ?_))
      (measurable_snd.comp measurable_fst)
    exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_measure_prodMk_left hE

/-- The `t`-section: `s ↦ F_s(t)` is measurable for each fixed `t`. -/
lemma measurable_cdf_scaledSum_left (hN : Measurable N) (ν : Measure (ι → ℝ)) [SFinite ν]
    (t : ℝ) : Measurable fun s : ι → ℝ => ν {T | N (∑ i, s i * T i) ≤ t} :=
  (measurable_cdf_scaledSum hN ν).comp
    (f := fun s : ι → ℝ => (s, t)) (measurable_id.prodMk measurable_const)

/-- The sublevel sets of `d*` for a finite measure and any level `a`.  The second alternative is
the convention `inf ∅ = 0`, when no `t` is admissible; it does not occur for a probability measure
and `a < 1` (`threshold_le_iff_of_lt_one`). -/
lemma threshold_le_iff (hN : Measurable N) [IsFiniteMeasure ν] (s : ι → ℝ) (t : ℝ) :
    threshold N ν a s ≤ t ↔ 0 ≤ t ∧ (a ≤ ν {T | N (∑ i, s i * T i) ≤ t} ∨
      ∀ n : ℕ, ¬ a ≤ ν {T | N (∑ i, s i * T i) ≤ (n : ℝ)}) := by
  have hg : Measurable fun T : ι → ℝ => N (∑ i, s i * T i) :=
    hN.comp (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i))
  have hthr : threshold N ν a s = sInf (admissible ν (fun T => N (∑ i, s i * T i)) a) := rfl
  rw [hthr]
  constructor
  · intro h
    refine ⟨(sInf_admissible_nonneg _ _ _).trans h, ?_⟩
    by_cases hne : (admissible ν (fun T => N (∑ i, s i * T i)) a).Nonempty
    · left
      exact (sInf_admissible_mem hg hne).2.trans (measure_mono fun T hT => le_trans hT h)
    · right
      intro n hn
      exact hne ⟨n, Nat.cast_nonneg n, hn⟩
  · rintro ⟨ht, h | h⟩
    · exact sInf_admissible_le ⟨ht, h⟩
    · have hempty : admissible ν (fun T => N (∑ i, s i * T i)) a = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨n, hn⟩ := exists_nat_ge x
        exact h n (hx.2.trans (measure_mono fun T hT => le_trans hT hn))
      rw [hempty, Real.sInf_empty]
      exact ht

/-- **Lemma 1, sections.** For a probability measure and `a < 1` the infimum is attained, so
`{s : d*(s) ≤ t} = {s : F_s(t) ≥ a}` for `t ≥ 0` (and is empty for `t < 0`). -/
theorem threshold_le_iff_of_lt_one (hN : Measurable N) [IsProbabilityMeasure ν] (ha : a < 1)
    (s : ι → ℝ) (t : ℝ) :
    threshold N ν a s ≤ t ↔ 0 ≤ t ∧ a ≤ ν {T | N (∑ i, s i * T i) ≤ t} := by
  rw [threshold_le_iff hN]
  refine and_congr_right fun _ => or_iff_left fun h => ?_
  obtain ⟨x, hx⟩ := admissible_nonempty (ν := ν) (g := fun T => N (∑ i, s i * T i)) ha
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact h n (hx.2.trans (measure_mono fun T hT => le_trans hT hn))

/-- **Lemma 1, measurability.** The smallest admissible threshold
`d*(s) = inf {t ≥ 0 : pr(N(∑ s_i T_i) ≤ t) ≥ a}` is a measurable function of `s ∈ ℝ^k`, for any
measurable `N`, any finite law `ν` of `T` and any level `a`. -/
theorem measurable_threshold (hN : Measurable N) (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (a : ℝ≥0∞) : Measurable (threshold N ν a) := by
  refine measurable_of_Iic fun t => ?_
  have hF := measurable_cdf_scaledSum_left hN ν
  have hset : threshold N ν a ⁻¹' Iic t = {s : ι → ℝ | 0 ≤ t} ∩
      ({s | a ≤ ν {T | N (∑ i, s i * T i) ≤ t}} ∪
        ⋂ n : ℕ, {s | a ≤ ν {T | N (∑ i, s i * T i) ≤ (n : ℝ)}}ᶜ) := by
    ext s
    simp only [mem_preimage, mem_Iic, threshold_le_iff hN, mem_inter_iff, mem_ofPred_eq,
      mem_union, mem_iInter, mem_compl_iff]
  rw [hset]
  refine (MeasurableSet.const _).inter (MeasurableSet.union ?_ (MeasurableSet.iInter fun n => ?_))
  · exact measurableSet_le measurable_const (hF t)
  · exact (measurableSet_le measurable_const (hF n)).compl

/-- Events of the form `{N(Z) ≤ d*(S)}` are measurable when `Z` and `S` are. -/
theorem measurableSet_threshold_event {Ω : Type*} [MeasurableSpace Ω] (hN : Measurable N)
    (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] (a : ℝ≥0∞) {Z : Ω → ℝ} (hZ : Measurable Z)
    {S : ι → Ω → ℝ} (hS : ∀ i, Measurable (S i)) :
    MeasurableSet {ω | N (Z ω) ≤ threshold N ν a (fun i => S i ω)} :=
  measurableSet_le (hN.comp hZ) ((measurable_threshold hN ν a).comp (measurable_pi_iff.2 hS))

end Threshold

/-- **Lemma 1 for the two-sided fiducial half-width: `d*` is measurable.** -/
theorem measurable_fiducialHalfWidth {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) (ε : ℝ) :
    Measurable (fiducialHalfWidth ν ε) := by
  have := isProbabilityMeasure_studentTVec hν
  exact measurable_threshold (N := fun x => |x|) continuous_abs.measurable (studentTVec ν)
    (ENNReal.ofReal (1 - ε))

/-- **Lemma 1 for the one-sided fiducial width: `d₊` is measurable.** -/
theorem measurable_fiducialUpperWidth {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) (ε : ℝ) :
    Measurable (fiducialUpperWidth ν ε) := by
  have := isProbabilityMeasure_studentTVec hν
  exact measurable_threshold (N := fun x => x) measurable_id (studentTVec ν)
    (ENNReal.ofReal (1 - ε))

/-- The sublevel sets of the fiducial half-width are the sections of `{(s, t) : F_s(t) ≥ 1 - ε}`. -/
theorem fiducialHalfWidth_le_iff {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) {ε : ℝ} (hε : 0 < ε)
    (s : ι → ℝ) (t : ℝ) :
    fiducialHalfWidth ν ε s ≤ t ↔
      0 ≤ t ∧ ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | |∑ i, s i * T i| ≤ t} := by
  have := isProbabilityMeasure_studentTVec hν
  exact threshold_le_iff_of_lt_one (N := fun x => |x|) continuous_abs.measurable
    (by rw [ENNReal.ofReal_lt_one]; linarith) s t

/-- **Measurable plug-in coverage.** This is the real-valued form of Taraldsen’s Theorem 1,
extended from `0 < ε < 1` to arbitrary real `ε`. The event in display (2) is measurable and
has probability at least `1 - ε`. -/
theorem plugin_inequality_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → ℝ} (hN : PosHom N) {X S : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hS : ∀ i, Measurable (S i))
    (hSpos : ∀ᵐ ω ∂P, ∀ i, 0 < S i ω)
    (hXS : IndepFun (fun ω i => X i ω) (fun ω i => S i ω) P)
    {w : ι → ℝ} (hconc : Concentration N (P.map fun ω i => X i ω) w)
    (ε : ℝ) (d : (ι → ℝ) → ℝ) (hd : Measurable d)
    (h1 : ∀ s : ι → ℝ, (∀ i, 0 < s i) →
      ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, s i * (X i ω / S i ω)) ≤ d s}) :
    MeasurableSet {ω | N (∑ i, X i ω) ≤ d (fun i => S i ω)} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, X i ω) ≤ d (fun i => S i ω)} :=
  ⟨measurableSet_le (hN.measurable.comp (Finset.measurable_sum _ fun i _ => hX i))
      (hd.comp (measurable_pi_iff.2 hS)),
    plugin_inequality' hN hX hS hSpos hXS hconc ε d h1⟩

end BehrensFisher
