/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonClosePathProbabilityReduction
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Melon close path probability limit -/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace PathLaws.DL

/-- DOV E:brown-path': compactness and strict negativity of every subsequential limit
force the near-zero upper tails to vanish. -/
theorem eventually_small_negative_tail (Q : ℕ → ProbabilityMeasure ℝ)
    (hc : IsCompact (closure (Set.range Q)))
    (hneg : ∀ (f : ℕ → ℕ) (P : ProbabilityMeasure ℝ), Tendsto f atTop atTop →
      Tendsto (Q ∘ f) atTop (𝓝 P) → (P : Measure ℝ) (Ici 0) = 0)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ k : ℕ, ∀ᶠ n in atTop,
      (Q n : Measure ℝ) (Ici (-1 / (k + 1 : ℝ))) ≤ η := by
  classical
  -- Contradict the tail estimate by selecting a diverging sequence of bad ranks.
  by_contra! h
  have hf_exists (j : ℕ) :
      ∃ n, η < (Q n : Measure ℝ) (Ici (-1 / (j + 1 : ℝ))) ∧ j ≤ n := by
    exact ((h j).and_eventually (eventually_ge_atTop j)).exists
  choose f hfη hfj using hf_exists
  have hf : Tendsto f atTop atTop :=
    tendsto_atTop_mono hfj tendsto_id
  -- Compactness extracts a weakly convergent subsequence, whose limit has no nonnegative mass.
  obtain ⟨P, _, φ, hφ, hQ⟩ := hc.tendsto_subseq
    (x := fun n => Q (f n)) (fun n => subset_closure ⟨f n, rfl⟩)
  have hlim : Tendsto (fun n => Q (f (φ n))) atTop (𝓝 P) := by
    exact hQ
  have hzero : (P : Measure ℝ) (Ici 0) = 0 :=
    hneg (f ∘ φ) P (hf.comp hφ.tendsto_atTop) (by
      simpa only [Function.comp_def] using hlim)
  let b (k : ℕ) : ℝ := -1 / (k + 1 : ℝ)
  have hb : Monotone b := by
    intro i j hij
    dsimp [b]
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  -- Portmanteau fills the inference after E:brown-path' by transferring each fixed closed tail.
  have hmass (k : ℕ) : η ≤ (P : Measure ℝ) (Ici (b k)) := by
    have hlarge : ∀ᶠ j : ℕ in atTop, η ≤ (Q (f (φ j)) : Measure ℝ) (Ici (b k)) := by
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with j hj
      exact (hfη (φ j)).le.trans (measure_mono (Ici_subset_Ici.mpr (hb hj)))
    exact (le_limsup_of_frequently_le hlarge.frequently).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_Ici)
  -- The decreasing closed tails intersect in the nonnegative half-line.
  have hlimb : Tendsto b atTop (𝓝 0) := by
    simpa [b, neg_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hsets : (⋂ k, Ici (b k)) = Ici 0 := by
    ext x
    simp only [mem_iInter, mem_Ici]
    constructor
    · intro hx
      exact le_of_tendsto hlimb (Eventually.of_forall hx)
    · intro hx k
      exact (show b k ≤ 0 by dsimp [b]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by
        positivity)).trans hx
  have hanti : Antitone (fun k => Ici (b k)) :=
    fun _ _ hij => Ici_subset_Ici.mpr (hb hij)
  have hp := hanti.measure_iInter (μ := (P : Measure ℝ))
    (fun _ => isClosed_Ici.measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  rw [hsets, hzero] at hp
  exact (not_le_of_gt hη) (hp.symm ▸ le_iInf hmass)


local macro "topJumpOn(" d:term ", " B:term ", " k:term ", " ω:term ")" : term =>
  `(let h : ℝ := 2 * (($k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  let M : RowProfiles ($k + 1) := fun j =>
    ⟨fun t => pitmanCanonicalAction
      (fun i => forwardIncrementHalfPath 0 ($B i.rev $ω)) j.rev (Real.toNNReal t),
      (pitmanCanonicalAction
        (fun i => forwardIncrementHalfPath 0 ($B i.rev $ω)) j.rev).continuous.comp
          continuous_real_toNNReal⟩
  ((greatestOptimizer M $d).val (Fin.last $k) - 1) / h)

private theorem aemeasurable_melonCloseTopJumpOn {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {k : ℕ} (d : TimeInterval)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) :
    AEMeasurable (fun ω => topJumpOn(d, B, k, ω)) μ := by
  -- Brownian paths give measurable half-paths and then the Pitman rows.
  have hm : AEMeasurable (fun ω => pitmanCanonicalAction
      (fun i => forwardIncrementHalfPath 0 (B i.rev ω))) μ := by
    apply continuous_pitmanCanonicalAction.measurable.comp_aemeasurable
    apply AEMeasurable.of_eval
    intro i
    exact (continuous_forwardIncrementHalfPath 0).measurable.comp_aemeasurable
      (hB i.rev).aemeasurable_and_zero_provider.1
  have hr : AEMeasurable (fun ω : Ω => fun j : Fin (k + 2) =>
      (pitmanCanonicalAction (fun i => forwardIncrementHalfPath 0 (B i.rev ω)) j.rev).comp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩) μ := by
    apply AEMeasurable.of_eval
    intro j
    exact (ContinuousMap.continuous_precomp
      (⟨Real.toNNReal, continuous_real_toNNReal⟩ : C(ℝ, ℝ≥0))).measurable.comp_aemeasurable
      ((measurable_pi_apply j.rev).comp_aemeasurable hm)
  -- Project the measurable greatest optimizer and normalize its final coordinate.
  have ho := (measurable_greatestOptimizer (k := k + 1) d).comp_aemeasurable hr
  have hv := (measurable_pi_apply (Fin.last k)).comp_aemeasurable
    (measurable_subtype_coe.comp_aemeasurable ho)
  exact (hv.sub aemeasurable_const).div_const _

/-- DOV E:brown-path': the normalized top jump on the admissible source interval. -/
noncomputable def melonCloseTopJump {Ω : Type*} (y₁ y₂ : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (_hy : y₁ < y₂)
    (hd : 2 * (y₂ - y₁) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1) : Ω → ℝ :=
  fun ω => topJumpOn(⟨(2 * (y₂ - y₁) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)), 1), hd⟩, B, k, ω)

/-- DOV E:brown-path': the normalized top jump on the source interval is
almost everywhere measurable. -/
theorem aemeasurable_melonCloseTopJump {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y₁ y₂ : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (_hy : y₁ < y₂)
    (hd : 2 * (y₂ - y₁) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1) :
    AEMeasurable (melonCloseTopJump y₁ y₂ k B _hy hd) μ :=
  aemeasurable_melonCloseTopJumpOn μ _ B hB

/-- DOV E:brown-path': the probability law of the normalized top jump on
the admissible source interval. -/
noncomputable def melonCloseTopJumpLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (y₁ y₂ : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (_hy : y₁ < y₂)
    (hd : 2 * (y₂ - y₁) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨Measure.map (melonCloseTopJump y₁ y₂ k B _hy hd) μ,
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_melonCloseTopJump μ y₁ y₂ k B hB _hy hd)).2 inferInstance⟩

-- Keep the finite-prefix extension local while exposing its formula in the limit types.
local macro "topJumpLawTotal(" μ:term ", " y₁:term ", " y₂:term ", " k:term ", " B:term
    ", " hB:term ")" : term =>
  `(let h : ℝ := 2 * (($k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  let d : TimeInterval := ⟨(min (2 * ($y₂ - $y₁) * h) 1, 1), min_le_right _ _⟩
  @Measure.toProbabilityMeasure ℝ _ (Measure.map (fun ω => topJumpOn(d, $B, $k, ω)) $μ)
    (private_decl% (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_melonCloseTopJumpOn $μ d $B $hB)).2 inferInstance))

private noncomputable def melonCloseTopJumpLawTotal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (y₁ y₂ : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) : ProbabilityMeasure ℝ :=
  topJumpLawTotal(μ, y₁, y₂, k, B, hB)

private theorem melonCloseTopJumpLawTotal_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (y₁ y₂ : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (_hy : y₁ < y₂)
    (hd : 2 * (y₂ - y₁) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1) :
    (melonCloseTopJumpLawTotal μ y₁ y₂ k B hB : Measure ℝ) =
      (melonCloseTopJumpLaw μ y₁ y₂ k B hB _hy hd : Measure ℝ) := by
  -- The guarded interval makes the two jump readouts agree before pushing forward.
  have hi : (⟨(min (2 * (y₂ - y₁) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3))) 1, 1), min_le_right _
    _⟩ : TimeInterval) =
      ⟨(2 * (y₂ - y₁) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)), 1), hd⟩ :=
    Subtype.ext (Prod.ext (min_eq_left hd) rfl)
  have hZ := congrArg (fun d => (fun ω => topJumpOn(d, B, k, ω))) hi
  exact congrArg (fun Z => Measure.map Z μ) hZ

/-- DOV E:close-not-dj: the finite disjointness probabilities vanish in the
iterated small-ε and large-rank limit, using
`melon_close_path_finite_probability_bound` and E:brown-path'. -/
theorem melon_close_path_probability_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x y₁ y₂ : ℝ) (hy : y₁ < y₂)
    (B : ∀ k, Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hB : ∀ k i, IsTwoSidedBrownianReal (B k i) μ)
    (hind : ∀ k, iIndepFun (B k) μ)
    (hc : IsCompact (closure (Set.range (fun k => topJumpLawTotal(μ, y₁, y₂, k, B k, hB k)))))
    (hneg : ∀ (f : ℕ → ℕ) (P : ProbabilityMeasure ℝ), Tendsto f atTop atTop →
      Tendsto ((fun k => topJumpLawTotal(μ, y₁, y₂, k, B k, hB k)) ∘ f) atTop (𝓝 P) →
      (P : Measure ℝ) (Ici 0) = 0) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < min ε₀ x →
      ∀ᶠ k : ℕ in atTop,
        let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
        ∃ (ha : (x - ε) * h ≤ 1 + y₁ * h) (hb : (x + ε) * h ≤ 1 + y₂ * h),
          let a : TimeInterval := ⟨((x - ε) * h, 1 + y₁ * h), ha⟩
          let b : TimeInterval := ⟨((x + ε) * h, 1 + y₂ * h), hb⟩
          let M : Ω → RowProfiles (k + 1) := fun ω j =>
            ⟨fun t => pitmanCanonicalAction
              (fun i => forwardIncrementHalfPath 0 (B k i.rev ω)) j.rev (Real.toNNReal t),
              (pitmanCanonicalAction
                (fun i => forwardIncrementHalfPath 0 (B k i.rev ω)) j.rev).continuous.comp
                  continuous_real_toNNReal⟩
          μ {ω | ∃ (p : Path (k + 1) (k + 2 : ℕ) a) (q : Path (k + 1) (k + 2 : ℕ) b),
            HasJumpTimes p (greatestOptimizer (M ω) a) ∧
            HasJumpTimes q (greatestOptimizer (M ω) b) ∧ AdjacentDisjoint p q} ≤ η := by
  intro η hη
  -- The compactness argument supplies one fixed negative threshold.
  let Q := fun k => topJumpLawTotal(μ, y₁, y₂, k, B k, hB k)
  obtain ⟨j, hj⟩ := eventually_small_negative_tail Q hc hneg η hη
  let ε₀ : ℝ := 1 / (3 * (j + 1 : ℝ))
  have hden : 0 < (j + 1 : ℝ) := by positivity
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεmin
  have hεx : ε < x := lt_of_lt_of_le hεmin (min_le_right _ _)
  have hthreshold : -1 / (j + 1 : ℝ) ≤ -3 * ε := by
    have he : ε < ε₀ := lt_of_lt_of_le hεmin (min_le_left _ _)
    dsimp [ε₀] at he
    have : 3 * ε < 1 / (j + 1 : ℝ) := by
      rw [lt_div_iff₀ hden]
      rw [lt_div_iff₀ (mul_pos (by norm_num) hden)] at he
      nlinarith
    rw [neg_div]
    linarith
  -- Apply the finite Brownian bound at the same rank as the tail estimate.
  filter_upwards [hj, melon_close_path_finite_probability_bound μ x y₁ y₂ ε hy hε hεx] with k hk
    hfinite
  obtain ⟨ha, hb, hd, hbound⟩ := hfinite
  refine ⟨ha, hb, ?_⟩
  have hh : 0 < 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) := by
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  let d : TimeInterval := ⟨(2 * (y₂ - y₁) * h, 1), hd⟩
  let M : Ω → RowProfiles (k + 1) := fun ω j =>
    ⟨fun t => pitmanCanonicalAction
      (fun i => forwardIncrementHalfPath 0 (B k i.rev ω)) j.rev (Real.toNNReal t),
      (pitmanCanonicalAction
        (fun i => forwardIncrementHalfPath 0 (B k i.rev ω)) j.rev).continuous.comp
          continuous_real_toNNReal⟩
  let Z : Ω → ℝ := fun ω => ((greatestOptimizer (M ω) d).val (Fin.last k) - 1) / h
  have hp : AEMeasurable Z μ :=
    aemeasurable_melonCloseTopJump μ y₁ y₂ k (B k) (hB k) hy hd
  -- Transfer the guarded jump law to the sequence used in the tail estimate.
  have hlaw : Measure.map Z μ = (Q k : Measure ℝ) :=
    (melonCloseTopJumpLawTotal_eq μ y₁ y₂ k (B k) (hB k) hy hd).symm
  -- Positive scaling identifies the physical jump event with the normalized tail.
  have hevent : {ω | 1 - 3 * ε * h ≤ (greatestOptimizer (M ω) d).val (Fin.last k)} =
      Z ⁻¹' Ici (-3 * ε) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Ici, Z]
    rw [le_div_iff₀ (show 0 < h from hh)]
    constructor <;> intro ht <;> nlinarith
  calc
    _ ≤ μ {ω | 1 - 3 * ε * h ≤ (greatestOptimizer (M ω) d).val (Fin.last k)} :=
      hbound (B k) (hB k) (hind k)
    _ = (Q k : Measure ℝ) (Ici (-3 * ε)) := by
      rw [hevent, ← Measure.map_apply_of_aemeasurable hp measurableSet_Ici, hlaw]
    _ ≤ (Q k : Measure ℝ) (Ici (-1 / (j + 1 : ℝ))) :=
      measure_mono (Ici_subset_Ici.mpr hthreshold)
    _ ≤ η := hk

local macro "disjointProbabilityOn(" μ:term ", " a:term ", " b:term ", " B:term ", " k:term ")" :
  term =>
  `(let M : _ → RowProfiles ($k + 1) := fun ω j =>
    ⟨fun t => pitmanCanonicalAction
      (fun i => forwardIncrementHalfPath 0 ($B i.rev ω)) j.rev (Real.toNNReal t),
      (pitmanCanonicalAction
        (fun i => forwardIncrementHalfPath 0 ($B i.rev ω)) j.rev).continuous.comp
          continuous_real_toNNReal⟩
  $μ {ω | ∃ (p : Path ($k + 1) ($k + 2 : ℕ) $a) (q : Path ($k + 1) ($k + 2 : ℕ) $b),
    HasJumpTimes p (greatestOptimizer (M ω) $a) ∧
    HasJumpTimes q (greatestOptimizer (M ω) $b) ∧ AdjacentDisjoint p q})

/-- DOV E:close-not-dj: the finite-rank disjointness probability on the
two admissible source intervals. -/
noncomputable def melonCloseDisjointProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y₁ y₂ ε : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (_hy : y₁ < y₂) (_hε : 0 < ε) (_hεx : ε < x)
    (ha : (x - ε) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1 + y₁ * (2 * ((k + 2 : ℕ) : ℝ) ^
      (-(1 : ℝ) / 3)))
    (hb : (x + ε) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1 + y₂ * (2 * ((k + 2 : ℕ) : ℝ) ^
      (-(1 : ℝ) / 3))) : ℝ≥0∞ :=
  let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  let a : TimeInterval := ⟨((x - ε) * h, 1 + y₁ * h), ha⟩
  let b : TimeInterval := ⟨((x + ε) * h, 1 + y₂ * h), hb⟩
  disjointProbabilityOn(μ, a, b, B, k)

local macro "disjointProbabilityTotal(" μ:term ", " x:term ", " y₁:term ", " y₂:term
    ", " ε:term ", " k:term ", " B:term ")" : term =>
  `(let h : ℝ := 2 * (($k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  let a : TimeInterval := ⟨(min (($x - $ε) * h) (1 + $y₁ * h), 1 + $y₁ * h),
    min_le_right _ _⟩
  let b : TimeInterval := ⟨(min (($x + $ε) * h) (1 + $y₂ * h), 1 + $y₂ * h),
    min_le_right _ _⟩
  disjointProbabilityOn($μ, a, b, $B, $k))

private noncomputable def melonCloseDisjointProbabilityTotal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y₁ y₂ ε : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ)) : ℝ≥0∞ :=
  disjointProbabilityTotal(μ, x, y₁, y₂, ε, k, B)

private theorem melonCloseDisjointProbabilityTotal_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y₁ y₂ ε : ℝ) (k : ℕ)
    (B : Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hy : y₁ < y₂) (hε : 0 < ε) (hεx : ε < x)
    (ha : (x - ε) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1 + y₁ * (2 * ((k + 2 : ℕ) : ℝ) ^
      (-(1 : ℝ) / 3)))
    (hb : (x + ε) * (2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1 + y₂ * (2 * ((k + 2 : ℕ) : ℝ) ^
      (-(1 : ℝ) / 3))) :
    melonCloseDisjointProbabilityTotal μ x y₁ y₂ ε k B =
      melonCloseDisjointProbability μ x y₁ y₂ ε k B hy hε hεx ha hb := by
  -- The endpoint guards identify both intervals and hence the event measure.
  let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  have hia : (⟨(min ((x - ε) * h) (1 + y₁ * h), 1 + y₁ * h),
      min_le_right _ _⟩ : TimeInterval) = ⟨((x - ε) * h, 1 + y₁ * h), ha⟩ :=
    Subtype.ext (Prod.ext (min_eq_left ha) rfl)
  have hib : (⟨(min ((x + ε) * h) (1 + y₂ * h), 1 + y₂ * h),
      min_le_right _ _⟩ : TimeInterval) = ⟨((x + ε) * h, 1 + y₂ * h), hb⟩ :=
    Subtype.ext (Prod.ext (min_eq_left hb) rfl)
  exact congrArg₂ (fun a b : TimeInterval => disjointProbabilityOn(μ, a, b, B, k)) hia hib

/-- DOV E:close-not-dj: along the admissible rank tail, the sequence in the
limsup agrees with the finite probability on the two source intervals. -/
theorem eventually_melonCloseDisjointProbability_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x y₁ y₂ ε : ℝ) (hy : y₁ < y₂) (hε : 0 < ε) (hεx : ε < x)
    (B : ∀ k, Fin (k + 2) → Ω → C(ℝ, ℝ)) :
    ∀ᶠ k : ℕ in atTop,
      let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
      ∃ (ha : (x - ε) * h ≤ 1 + y₁ * h) (hb : (x + ε) * h ≤ 1 + y₂ * h),
        (disjointProbabilityTotal(μ, x, y₁, y₂, ε, k, B k)) =
        melonCloseDisjointProbability μ x y₁ y₂ ε k (B k) hy hε hεx ha hb := by
  -- The finite reduction supplies the endpoint guards at all large ranks.
  filter_upwards [melon_close_path_finite_probability_bound μ x y₁ y₂ ε hy hε hεx] with k hk
  obtain ⟨ha, hb, _, _⟩ := hk
  exact ⟨ha, hb, melonCloseDisjointProbabilityTotal_eq μ x y₁ y₂ ε k (B k) hy hε hεx ha hb⟩

/-- DOV E:close-not-dj: the large-rank upper limit of the actual finite
probabilities tends to zero as ε decreases to zero. The compactness and
strictly negative support are the upstream joint optimizer coupling inputs. -/
theorem melon_close_path_iterated_probability_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x y₁ y₂ : ℝ) (hx : 0 < x) (hy : y₁ < y₂)
    (B : ∀ k, Fin (k + 2) → Ω → C(ℝ, ℝ))
    (hB : ∀ k i, IsTwoSidedBrownianReal (B k i) μ)
    (hind : ∀ k, iIndepFun (B k) μ)
    (hc : IsCompact (closure (Set.range (fun k => topJumpLawTotal(μ, y₁, y₂, k, B k, hB k)))))
    (hneg : ∀ (f : ℕ → ℕ) (P : ProbabilityMeasure ℝ), Tendsto f atTop atTop →
      Tendsto ((fun k => topJumpLawTotal(μ, y₁, y₂, k, B k, hB k)) ∘ f) atTop (𝓝 P) →
      (P : Measure ℝ) (Ici 0) = 0) :
    Tendsto (fun ε : ℝ => Filter.limsup
      (fun k => disjointProbabilityTotal(μ, x, y₁, y₂, ε, k, B k)) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  -- Bound each rank tail by an arbitrarily small positive tolerance.
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  let δ : ℝ≥0∞ := min η 1
  have hδ : 0 < δ := lt_min hη (by norm_num)
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨ε₀, hε₀, hbound⟩ :=
    melon_close_path_probability_limit μ x y₁ y₂ hy B hB hind hc hneg (δ / 2)
      (ENNReal.half_pos hδ.ne')
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < min ε₀ x := by
    exact (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min hε₀ hx)))
  filter_upwards [hsmall] with ε hε
  have hev : ∀ᶠ k : ℕ in atTop,
      melonCloseDisjointProbabilityTotal μ x y₁ y₂ ε k (B k) ≤ δ / 2 := by
    -- Apply the bound on the legal intervals and transfer it to the limsup sequence.
    filter_upwards [hbound ε hε.1 hε.2,
      eventually_melonCloseDisjointProbability_eq μ x y₁ y₂ ε hy hε.1
        (hε.2.trans_le (min_le_right _ _)) B] with k hk heq
    obtain ⟨ha, hb, hk⟩ := hk
    obtain ⟨_, _, heq⟩ := heq
    exact heq.le.trans hk
  -- Limsup preserves the eventual bound, and δ/2 is strictly below η.
  exact (lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault) hev)
    ((ENNReal.half_lt_self hδ.ne' hδtop).trans_le (min_le_left _ _))).le

end PathLaws.DL

end
