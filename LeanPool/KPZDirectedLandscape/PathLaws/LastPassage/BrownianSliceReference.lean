/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMarginal

/-! # Brownian slice reference -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The physical prefix vanishes at zero duration, by `lastPassage_prefix_readout`
and `shortExitBulkValue_zero_duration`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem prefixSliceValue_zero {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ+) (ℓ : ℤ) (A : ℝ) (ω : Ω) :
    prefixSliceValue B k ℓ A 0 ω = 0 := by
  -- Read the collapsed physical interval as a zero-duration bulk value.
  have h := lastPassage_prefix_readout k (fun i => B i ω) ℓ 0 A A (le_refl A)
  have he : (⟨A - A, sub_nonneg.mpr (le_refl A)⟩ : ℝ≥0) = 0 := by
    apply Subtype.ext
    simp
  rw [he] at h
  simpa [prefixSliceValue] using h.trans (shortExitBulkValue_zero_duration k _)

/-- The physical suffix vanishes at zero duration, by `lastPassage_suffix_readout`
and `shortExitBulkValue_zero_duration`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem suffixSliceValue_zero {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ+) (j : ℤ) (C : ℝ) (ω : Ω) :
    suffixSliceValue B k j C 0 ω = 0 := by
  -- Read the collapsed physical interval as a zero-duration bulk value.
  have h := lastPassage_suffix_readout k (fun i => B i ω) j 0 C C (le_refl C)
  have he : (⟨C - C, sub_nonneg.mpr (le_refl C)⟩ : ℝ≥0) = 0 := by
    apply Subtype.ext
    simp
  rw [he] at h
  simpa [suffixSliceValue] using h.trans (shortExitBulkValue_zero_duration k _)

/-- The log-time crossing event remains measurable and has the same tail after
Brownian dilation, by `brownian_global_log_time_barrier`, `shortExitBulkValue_dilate`
and `shortExit_brownian_input_map_dilate`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_scaled_log_time_barrier :
    ∃ K c b : ℝ, 0 < K ∧ 0 < c ∧ 0 < b ∧
      ∀ (k : ℕ+) (P : Measure (StationaryOCY.LastPassageModel k.val))
        [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
      ∀ (r m : ℝ) (hr : 0 < r), 0 ≤ m →
      let E := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ u : ℝ,
        m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
        (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
          (shortExitBulkValue k 0 ((NNReal.mk r hr.le) ^ 2 *
            Real.toNNReal (Real.exp u)) zero_le g / r) - 2 * Real.sqrt k.val)}
      MeasurableSet E ∧ (rectangleBrownianInputLaw k P).real E ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, b, hK, hc, hb, ht⟩ := brownian_global_log_time_barrier
  refine ⟨K, c, b, hK, hc, hb, ?_⟩
  intro k P _ hP hPi r m hr hm
  dsimp only
  let D := fun (g : Fin (k.val + 1) → C(ℝ≥0, ℝ)) i => rectanglePathDilation r hr (g i)
  let F := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ u : ℝ,
    m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
    (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
      shortExitBulkValue k 0 (Real.toNNReal (Real.exp u)) zero_le g - 2 * Real.sqrt k.val)}
  -- The whole crossing event is the preimage of the normalized event.
  have hevent : {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ u : ℝ,
      m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
      (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
        (shortExitBulkValue k 0 ((NNReal.mk r hr.le) ^ 2 * Real.toNNReal (Real.exp u))
          zero_le g / r) - 2 * Real.sqrt k.val)} = D ⁻¹' F := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, D, shortExitBulkValue_dilate]
  -- Dilation is measurable and preserves the rectangle Brownian input law.
  have hD : Measurable D := measurable_pi_iff.mpr fun i =>
    (((ContinuousMap.continuous_precomp
      ⟨fun t : ℝ≥0 => (NNReal.mk r hr.le) ^ 2 * t,
        continuous_const.mul continuous_id⟩).const_smul r⁻¹).measurable).comp
      (measurable_pi_apply i)
  have htail := ht k P hP hPi m hm
  change MeasurableSet F ∧ _ at htail
  refine ⟨hevent ▸ hD htail.1, ?_⟩
  have hmap := shortExit_brownian_input_map_dilate k r hr P hP hPi
  change (rectangleBrownianInputLaw k P).map D = _ at hmap
  have hmeasure : (rectangleBrownianInputLaw k P).real (D ⁻¹' F) =
      (rectangleBrownianInputLaw k P).real F := by
    unfold Measure.real
    exact congrArg ENNReal.toReal ((Measure.map_apply hD htail.1).symm.trans
      (congrArg (fun μ : Measure _ => μ F) hmap))
  -- Apply the normalized tail to the transported event.
  rw [hevent, hmeasure]
  exact htail.2

/-- Each physical slice inherits the scaled log-time crossing bound from
`brownian_slice_marginal_event`, `lastPassage_prefix_readout`, `lastPassage_suffix_readout`,
`brownian_prefix_block_laws` and `brownian_suffix_block_laws`;
see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_scaled_log_time_barrier :
    ∃ K c b : ℝ, 0 < K ∧ 0 < c ∧ 0 < b ∧
      ∀ (k : ℕ+) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (ℓ j extra : ℤ) (A C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
      ∀ (r m : ℝ) (hr : 0 < r), 0 ≤ m →
      ((∀ i : Fin k.val, extra ≠ ℓ - (i.val : ℤ)) →
      NullMeasurableSet {ω | ∃ u : ℝ,
        m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
        (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
          (prefixSliceValue B k ℓ A ((NNReal.mk r hr.le) ^ 2 * Real.toNNReal (Real.exp u)) ω / r) -
            2 * Real.sqrt k.val)} μ ∧
      μ.real {ω | ∃ u : ℝ,
        m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
        (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
          (prefixSliceValue B k ℓ A ((NNReal.mk r hr.le) ^ 2 * Real.toNNReal (Real.exp u)) ω / r) -
            2 * Real.sqrt k.val)} ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) ∧
      ((∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) →
      NullMeasurableSet {ω | ∃ u : ℝ,
        m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
        (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
          (suffixSliceValue B k j C ((NNReal.mk r hr.le) ^ 2 * Real.toNNReal (Real.exp u)) ω / r) -
            2 * Real.sqrt k.val)} μ ∧
      μ.real {ω | ∃ u : ℝ,
        m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
        (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
          (suffixSliceValue B k j C ((NNReal.mk r hr.le) ^ 2 * Real.toNNReal (Real.exp u)) ω / r) -
            2 * Real.sqrt k.val)} ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) := by
  obtain ⟨K, c, b, hK, hc, hb, ht⟩ := brownian_scaled_log_time_barrier
  refine ⟨K, c, b, hK, hc, hb, ?_⟩
  intro k Ω _ μ _ B hB hind ℓ j extra A C P _ hP hPi r m hr hm
  let E := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ u : ℝ,
    m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
    (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
      (shortExitBulkValue k 0 ((NNReal.mk r hr.le) ^ 2 * Real.toNNReal (Real.exp u))
        zero_le g / r) - 2 * Real.sqrt k.val)}
  have htail := ht k P hP hPi r m hr hm
  change MeasurableSet E ∧ _ at htail
  -- The physical readouts identify every time in the single crossing event.
  have hp_read (t : ℝ≥0) (ω : Ω) : prefixSliceValue B k ℓ A t ω =
      shortExitBulkValue k 0 t zero_le (fun i => forwardIncrementHalfPath A
        (B (@Fin.cons k.val (fun _ => ℤ) extra (fun i : Fin k.val => ℓ - (i.val : ℤ)) i) ω)) := by
    have h := lastPassage_prefix_readout k (fun i => B i ω) ℓ extra A (A + t)
      (le_add_of_nonneg_right t.coe_nonneg)
    have he : (⟨A + (t : ℝ) - A, sub_nonneg.mpr (le_add_of_nonneg_right t.coe_nonneg)⟩ : ℝ≥0) = t
      := by
      apply Subtype.ext
      simp
    rw [he] at h
    exact h
  have hs_read (t : ℝ≥0) (ω : Ω) : suffixSliceValue B k j C t ω =
      shortExitBulkValue k 0 t zero_le (fun i => reversedIncrementHalfPath C
        (B (@Fin.cons k.val (fun _ => ℤ) extra (fun i : Fin k.val => j + (i.val : ℤ)) i) ω)) := by
    have h := lastPassage_suffix_readout k (fun i => B i ω) j extra C (C - t)
      (sub_le_self C t.coe_nonneg)
    have he : (⟨C - (C - (t : ℝ)), sub_nonneg.mpr (sub_le_self C t.coe_nonneg)⟩ : ℝ≥0) = t := by
      apply Subtype.ext
      simp
    rw [he] at h
    exact h
  constructor
  · intro hp
    -- A disjoint auxiliary suffix lets the accepted marginal event transfer apply.
    have hs : ∀ i : Fin k.val, extra ≠ (extra + 1) + (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k ℓ (extra + 1) extra hp hs A C P hP hPi
      E htail.1
    constructor
    · convert (brownian_prefix_block_laws μ B hB hind k ℓ extra hp A P hP
      hPi).1.nullMeasurableSet_preimage htail.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, hp_read]
    · convert hmap.1.le.trans htail.2 using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, hp_read]
  · intro hs
    -- A disjoint auxiliary prefix similarly transfers the suffix event.
    have hp : ∀ i : Fin k.val, extra ≠ (extra - 1) - (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k (extra - 1) j extra hp hs A C P hP hPi
      E htail.1
    constructor
    · convert (brownian_suffix_block_laws μ B hB hind k j extra hs C P hP
      hPi).2.1.nullMeasurableSet_preimage htail.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, hs_read]
    · convert hmap.2.le.trans htail.2 using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, hs_read]

private theorem reference_normalization (k : ℕ+) (T t : ℝ≥0) (hT : 0 < T) (ht : 0 < t)
    (a w : ℝ) :
    2 * Real.sqrt ((k.val : ℝ) * (t : ℝ)) +
      Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) * a < w →
    a < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.exp (-Real.log ((t : ℝ) / (T : ℝ)) / 2) * (w / Real.sqrt (T : ℝ)) -
        2 * Real.sqrt k.val) := by
  intro h
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have hr : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTr
  have hratio : 0 < (t : ℝ) / (T : ℝ) := div_pos htr hTr
  have hrt : Real.sqrt (t : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) := by
    rw [← Real.sqrt_mul hTr.le]
    congr 1
    field_simp
  have hrnt : Real.sqrt ((k.val : ℝ) * (t : ℝ)) =
      Real.sqrt (T : ℝ) * Real.sqrt ((k.val : ℝ) * ((t : ℝ) / (T : ℝ))) := by
    rw [← Real.sqrt_mul hTr.le]
    congr 1
    field_simp
  -- Divide the physical crossing inequality by the positive Brownian amplitude.
  rw [hrt, hrnt] at h
  have hd : 2 * Real.sqrt ((k.val : ℝ) * ((t : ℝ) / (T : ℝ))) +
      Real.sqrt ((t : ℝ) / (T : ℝ)) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) * a <
        w / Real.sqrt (T : ℝ) := by
    apply (lt_div_iff₀ hr).2
    nlinarith only [h]
  -- The accepted normalization converts this crossing to log time.
  have hn := (brownian_time_barrier_normalization k (Real.log ((t : ℝ) / (T : ℝ)))
    a (w / Real.sqrt (T : ℝ))).mp
  rw [Real.exp_log hratio] at hn
  exact hn hd

private theorem reference_upper (k : ℕ+) (T : ℝ≥0) (hT : 0 < T)
    (V : ℝ≥0 → ℝ) (m b : ℝ)
    (h : ∀ u : ℝ, ¬ m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^
      ((2 : ℝ) / 3) < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.exp (-u / 2) * (V ((NNReal.mk (Real.sqrt (T : ℝ))
          (Real.sqrt_nonneg _)) ^ 2 * Real.toNNReal (Real.exp u)) / Real.sqrt (T : ℝ)) -
            2 * Real.sqrt k.val)) :
    ∀ t : ℝ≥0, 0 < t → V t ≤ 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ)) +
      Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) *
        (m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) *
          |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3)) := by
  intro t ht
  by_contra hv
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have hr : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTr
  have hratio : 0 < (t : ℝ) / (T : ℝ) := div_pos htr hTr
  -- The logarithmic coordinate sends the scaled exponential time back to t.
  have htime : (NNReal.mk (Real.sqrt (T : ℝ)) hr.le) ^ 2 *
      Real.toNNReal (Real.exp (Real.log ((t : ℝ) / (T : ℝ)))) = t := by
    apply Subtype.ext
    change (Real.sqrt (T : ℝ)) ^ 2 * (Real.toNNReal (Real.exp (Real.log ((t : ℝ) / (T : ℝ)))) : ℝ)
      = (t : ℝ)
    rw [Real.exp_log hratio, Real.coe_toNNReal _ hratio.le, Real.sq_sqrt hTr.le]
    field_simp
  -- A physical crossing would contradict the single log-time event complement.
  have hc := reference_normalization k T t hT ht _ (V t) (lt_of_not_ge hv)
  have hh := h (Real.log ((t : ℝ) / (T : ℝ)))
  rw [htime] at hh
  exact hh hc

private theorem reference_good {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ+) (T : ℝ≥0) (hT : 0 < T)
    (V : ℝ≥0 → Ω → ℝ) (m b K c : ℝ)
    (hupper : NullMeasurableSet {ω | ∃ u : ℝ,
      m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
      (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
        (V ((NNReal.mk (Real.sqrt (T : ℝ)) (Real.sqrt_nonneg _)) ^ 2 *
          Real.toNNReal (Real.exp u)) ω / Real.sqrt (T : ℝ)) - 2 * Real.sqrt k.val)} μ)
    (hlower : NullMeasurableSet {ω | m * (Real.sqrt (T : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
      |V T ω - 2 * Real.sqrt ((k.val : ℝ) * (T : ℝ))|} μ)
    (hprob : μ.real ({ω | ∃ u : ℝ,
      m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
      (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
        (V ((NNReal.mk (Real.sqrt (T : ℝ)) (Real.sqrt_nonneg _)) ^ 2 *
          Real.toNNReal (Real.exp u)) ω / Real.sqrt (T : ℝ)) - 2 * Real.sqrt k.val)} ∪
      {ω | m * (Real.sqrt (T : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
      |V T ω - 2 * Real.sqrt ((k.val : ℝ) * (T : ℝ))|}) ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) :
    ∃ G : Set Ω, NullMeasurableSet G μ ∧ μ.real Gᶜ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ∧
      ∀ ω ∈ G, V T ω ≥ 2 * Real.sqrt ((k.val : ℝ) * (T : ℝ)) -
        Real.sqrt (T : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) * m ∧
      ∀ t : ℝ≥0, 0 < t → V t ω ≤ 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ)) +
        Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) *
        (m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) *
          |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3)) := by
  -- Exclude the single simultaneous upper crossing and the one-point bad event.
  refine ⟨_, (hupper.union hlower).compl, ?_, ?_⟩
  · simpa only [compl_compl] using hprob
  · intro ω hω
    have hu : ∀ u : ℝ, ¬ m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^
        ((2 : ℝ) / 3) < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.exp (-u / 2) * (V ((NNReal.mk (Real.sqrt (T : ℝ))
          (Real.sqrt_nonneg _)) ^ 2 * Real.toNNReal (Real.exp u)) ω / Real.sqrt (T : ℝ)) -
          2 * Real.sqrt k.val) := by
      intro u hu
      exact hω (Or.inl ⟨u, hu⟩)
    have hl : ¬ m * (Real.sqrt (T : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |V T ω - 2 * Real.sqrt ((k.val : ℝ) * (T : ℝ))| := by
      intro hl
      exact hω (Or.inr hl)
    constructor
    · -- The absolute one-point estimate implies the lower anchor.
      have hh := (abs_lt.mp (lt_of_not_ge hl)).1
      nlinarith only [hh]
    · -- The complement controls all positive times through the log parameter.
      exact reference_upper k T hT (fun t => V t ω) m b hu

/-- At every positive reference duration each physical slice has a one-point
lower anchor and a simultaneous relative log-time upper barrier, by
`brownian_slice_scaled_log_time_barrier` and `brownian_slice_one_point_tail`;
see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_reference_bounds :
    ∃ K c b : ℝ, 0 < K ∧ 0 < c ∧ 0 < b ∧
      ∀ (k : ℕ+) (T : ℝ≥0), 0 < T →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (ℓ j extra : ℤ) (A C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
      ∀ m : ℝ, 1 ≤ m →
      ((∀ i : Fin k.val, extra ≠ ℓ - (i.val : ℤ)) →
        ∃ G : Set Ω, NullMeasurableSet G μ ∧ μ.real Gᶜ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ∧
        ∀ ω ∈ G, prefixSliceValue B k ℓ A T ω ≥ 2 * Real.sqrt ((k.val : ℝ) * (T : ℝ)) -
          Real.sqrt (T : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) * m ∧
        ∀ t : ℝ≥0, 0 < t → prefixSliceValue B k ℓ A t ω ≤ 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ)) +
          Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) *
          (m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) *
            |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3))) ∧
      ((∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) →
        ∃ G : Set Ω, NullMeasurableSet G μ ∧ μ.real Gᶜ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ∧
        ∀ ω ∈ G, suffixSliceValue B k j C T ω ≥ 2 * Real.sqrt ((k.val : ℝ) * (T : ℝ)) -
          Real.sqrt (T : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) * m ∧
        ∀ t : ℝ≥0, 0 < t → suffixSliceValue B k j C t ω ≤ 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ)) +
          Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6) *
          (m + b * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) *
            |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3))) := by
  obtain ⟨K₁, c₁, b, hK₁, hc₁, hb, hu⟩ := brownian_slice_scaled_log_time_barrier
  obtain ⟨K₂, c₂, hK₂, hc₂, hl⟩ := brownian_slice_one_point_tail
  refine ⟨K₁ + K₂, min c₁ c₂, b, by positivity, lt_min hc₁ hc₂, hb, ?_⟩
  intro k T hT Ω _ μ _ B hB hind ℓ j extra A C P _ hP hPi m hm
  have hm0 : 0 ≤ m := by linarith
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hr : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTreal
  have hup := hu k μ B hB hind ℓ j extra A C P hP hPi (Real.sqrt (T : ℝ)) m hr hm0
  have hlo := hl k T hT μ B hB hind ℓ j extra A C P hP hPi m hm0
  -- Replace both tail rates with their minimum and add their prefactors.
  have hmPow : 0 ≤ m ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hm0 _
  have hexp₁ : Real.exp (-c₁ * m ^ ((3 : ℝ) / 2)) ≤
      Real.exp (-(min c₁ c₂) * m ^ ((3 : ℝ) / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_left c₁ c₂]
  have hexp₂ : Real.exp (-c₂ * m ^ ((3 : ℝ) / 2)) ≤
      Real.exp (-(min c₁ c₂) * m ^ ((3 : ℝ) / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_right c₁ c₂]
  have hsum : K₁ * Real.exp (-c₁ * m ^ ((3 : ℝ) / 2)) +
      K₂ * Real.exp (-c₂ * m ^ ((3 : ℝ) / 2)) ≤
      (K₁ + K₂) * Real.exp (-(min c₁ c₂) * m ^ ((3 : ℝ) / 2)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hexp₁ hK₁.le,
      mul_le_mul_of_nonneg_left hexp₂ hK₂.le]
  constructor
  · intro hp
    -- Union the prefix crossing and its reference-time one-point bad event.
    have hU := hup.1 hp
    have hL := hlo.1 hp
    apply reference_good μ k T hT (prefixSliceValue B k ℓ A) m b (K₁ + K₂) (min c₁ c₂)
      hU.1 hL.1
    exact (measureReal_union_le _ _).trans ((add_le_add hU.2 hL.2).trans hsum)
  · intro hs
    -- Use the same construction with the reversed suffix block law.
    have hU := hup.2 hs
    have hL := hlo.2 hs
    apply reference_good μ k T hT (suffixSliceValue B k j C) m b (K₁ + K₂) (min c₁ c₂)
      hU.1 hL.1
    exact (measureReal_union_le _ _).trans ((add_le_add hU.2 hL.2).trans hsum)

end PathLaws.DL
end
