/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGeneralOnePointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGeneralIncrementTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGlobalLogTimeBarrier
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortSliceScaling

/-! # Brownian slice marginal -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- A measurable input event has the same real measure under either original-sample
block law. See `brownian_prefix_block_laws`, `brownian_suffix_block_laws` and
`runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_marginal_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (k : ℕ+) (ℓ j extra : ℤ)
    (hp : ∀ i : Fin k.val, extra ≠ ℓ - (i.val : ℤ))
    (hs : ∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) (A C : ℝ)
    (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P)
    (E : Set (Fin (k.val + 1) → C(ℝ≥0, ℝ))) (hE : MeasurableSet E) :
    μ.real ((fun ω i => forwardIncrementHalfPath A
      (B (@Fin.cons k.val (fun _ => ℤ) extra (fun i : Fin k.val => ℓ - (i.val : ℤ)) i) ω)) ⁻¹' E) =
        (rectangleBrownianInputLaw k P).real E ∧
    μ.real ((fun ω i => reversedIncrementHalfPath C
      (B (@Fin.cons k.val (fun _ => ℤ) extra (fun i : Fin k.val => j + (i.val : ℤ)) i) ω)) ⁻¹' E) =
        (rectangleBrownianInputLaw k P).real E := by
  have hf := brownian_prefix_block_laws μ B hB hind k ℓ extra hp A P hP hPi
  have hr := brownian_suffix_block_laws μ B hB hind k j extra hs C P hP hPi
  constructor
  · unfold Measure.real
    exact congrArg ENNReal.toReal ((Measure.map_apply_of_aemeasurable hf.1 hE).symm.trans
      (congrArg (fun ν : Measure _ => ν E) hf.2.2.1))
  · unfold Measure.real
    exact congrArg ENNReal.toReal ((Measure.map_apply_of_aemeasurable hr.2.1 hE).symm.trans
      (congrArg (fun ν : Measure _ => ν E) hr.2.2.2))

/-- The physical prefix last-passage value at a nonnegative duration. -/
noncomputable def prefixSliceValue {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ+) (ℓ : ℤ) (A : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lastPassage (fun i : Fin (k.val - 1 + 1) => B (ℓ - (i.val : ℤ)) ω)
    ⟨(A, A + t), by exact le_add_of_nonneg_right t.coe_nonneg⟩

/-- The physical suffix last-passage value at a nonnegative duration. -/
noncomputable def suffixSliceValue {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ+) (j : ℤ) (C : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lastPassage (fun i : Fin (k.val - 1 + 1) =>
    B (j + ((k.val - 1 - i.val : ℕ) : ℤ)) ω)
    ⟨(C - t, C), by exact sub_le_self C t.coe_nonneg⟩

private theorem prefix_eq {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ+) (ℓ extra : ℤ) (A : ℝ) (t : ℝ≥0) (ω : Ω) :
    prefixSliceValue B k ℓ A t ω = shortExitBulkValue k 0 t zero_le
      (fun i => forwardIncrementHalfPath A
        (B (@Fin.cons k.val (fun _ => ℤ) extra (fun i : Fin k.val => ℓ - (i.val : ℤ)) i) ω)) := by
  -- The prefix readout theorem evaluates the physical interval using its anchored increments.
  have h := lastPassage_prefix_readout k (fun i => B i ω) ℓ extra A (A + t)
    (le_add_of_nonneg_right t.coe_nonneg)
  have he : (⟨A + (t : ℝ) - A, sub_nonneg.mpr (le_add_of_nonneg_right t.coe_nonneg)⟩ : ℝ≥0) = t
    := by
    apply Subtype.ext
    simp
  rw [he] at h
  exact h

private theorem suffix_eq {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ+) (j extra : ℤ) (C : ℝ) (t : ℝ≥0) (ω : Ω) :
    suffixSliceValue B k j C t ω = shortExitBulkValue k 0 t zero_le
      (fun i => reversedIncrementHalfPath C
        (B (@Fin.cons k.val (fun _ => ℤ) extra (fun i : Fin k.val => j + (i.val : ℤ)) i) ω)) := by
  -- The suffix readout theorem uses reversed increments from the right endpoint of the interval.
  have h := lastPassage_suffix_readout k (fun i => B i ω) j extra C (C - t)
    (sub_le_self C t.coe_nonneg)
  have he : (⟨C - (C - (t : ℝ)), sub_nonneg.mpr (sub_le_self C t.coe_nonneg)⟩ : ℝ≥0) = t := by
    apply Subtype.ext
    simp
  rw [he] at h
  exact h

/-- Physical prefix and suffix one-point marginal bounds, from
`lastPassage_prefix_readout`, `lastPassage_suffix_readout`,
`brownian_prefix_block_laws`, `brownian_suffix_block_laws`, and
`brownian_bulk_general_one_point_tail`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (k : ℕ+) (t : ℝ≥0), 0 < t →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (ℓ j extra : ℤ),
      ∀ (A C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
      ∀ m : ℝ, 0 ≤ m →
      ((∀ i : Fin k.val, extra ≠ ℓ - (i.val : ℤ)) →
      NullMeasurableSet {ω | m * (Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |prefixSliceValue B k ℓ A t ω - 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ))|} μ ∧
      μ.real {ω | m * (Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |prefixSliceValue B k ℓ A t ω - 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) ∧
      ((∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) →
      NullMeasurableSet {ω | m * (Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |suffixSliceValue B k j C t ω - 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ))|} μ ∧
      μ.real {ω | m * (Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |suffixSliceValue B k j C t ω - 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_bulk_general_one_point_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro k t htime Ω _ μ _ B hB hind ℓ j extra A C P _ hP hPi m hm
  let E := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) |
    m * (Real.sqrt (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
      |shortExitBulkValue k 0 t zero_le g - 2 * Real.sqrt ((k.val : ℝ) * (t : ℝ))|}
  -- Continuity of the bulk readout makes the threshold event measurable for marginal transport.
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_shortExitBulkValue k 0 t zero_le).sub_const _))
  have htail := ht k t htime P hP hPi m hm
  constructor
  · intro hp
    -- A one-step later suffix block avoids the extra row while retaining the prefix marginal.
    have hs : ∀ i : Fin k.val, extra ≠ (extra + 1) + (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k ℓ (extra + 1) extra hp hs A C P hP hPi
      E hE
    constructor
    -- Pull back measurability through the prefix map, then identify its physical readout.
    · convert (brownian_prefix_block_laws μ B hB hind k ℓ extra hp A P hP
      hPi).1.nullMeasurableSet_preimage hE using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A t ω]
    -- Equality of event measures transfers the bulk tail bound to the physical prefix slice.
    · convert hmap.1.le.trans htail using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A t ω]
  · intro hs
    -- A one-step earlier prefix block avoids the extra row while retaining the suffix marginal.
    have hp : ∀ i : Fin k.val, extra ≠ (extra - 1) - (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k (extra - 1) j extra hp hs A C P hP hPi
      E hE
    -- The suffix marginal equality transfers the bulk strict-increment estimate to this slice.
    constructor
    -- Pull back measurability through the suffix map, then identify its physical readout.
    · convert (brownian_suffix_block_laws μ B hB hind k j extra hs C P hP
      hPi).2.1.nullMeasurableSet_preimage hE using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C t ω]
    -- Equality of event measures transfers the bulk tail bound to the physical suffix slice.
    · convert hmap.2.le.trans htail using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C t ω]

/-- The strict increment bound transports separately to the two physical slices,
including zero increments, by `brownian_bulk_increment_general_strict_tail`,
`lastPassage_prefix_readout`, `lastPassage_suffix_readout`,
`brownian_prefix_block_laws`, and `brownian_suffix_block_laws`;
see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_increment_tail (A₀ : ℝ) (hA₀ : 0 < A₀) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (k : ℕ+) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (ℓ j extra : ℤ),
      ∀ (A C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
      ∀ (t h : ℝ≥0), 0 < t →
      (h : ℝ) ≤ A₀ * (t : ℝ) * (k.val : ℝ) ^ (-(1 : ℝ) / 3) →
      ∀ m : ℝ, 0 ≤ m →
      ((∀ i : Fin k.val, extra ≠ ℓ - (i.val : ℤ)) →
      NullMeasurableSet {ω | m * Real.sqrt (h : ℝ) <
        |prefixSliceValue B k ℓ A (t + h) ω - prefixSliceValue B k ℓ A t ω -
          (h : ℝ) * Real.sqrt ((k.val : ℝ) / (t : ℝ))|} μ ∧
      μ.real {ω | m * Real.sqrt (h : ℝ) <
        |prefixSliceValue B k ℓ A (t + h) ω - prefixSliceValue B k ℓ A t ω -
          (h : ℝ) * Real.sqrt ((k.val : ℝ) / (t : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) ∧
      ((∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) →
      NullMeasurableSet {ω | m * Real.sqrt (h : ℝ) <
        |suffixSliceValue B k j C (t + h) ω - suffixSliceValue B k j C t ω -
          (h : ℝ) * Real.sqrt ((k.val : ℝ) / (t : ℝ))|} μ ∧
      μ.real {ω | m * Real.sqrt (h : ℝ) <
        |suffixSliceValue B k j C (t + h) ω - suffixSliceValue B k j C t ω -
          (h : ℝ) * Real.sqrt ((k.val : ℝ) / (t : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_bulk_increment_general_strict_tail A₀ hA₀
  refine ⟨K, c, hK, hc, ?_⟩
  intro k Ω _ μ _ B hB hind ℓ j extra A C P _ hP hPi t h htime hscale m hm
  let E := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | m * Real.sqrt (h : ℝ) <
    |shortExitBulkValue k 0 (t + h) zero_le g - shortExitBulkValue k 0 t zero_le g -
      (h : ℝ) * Real.sqrt ((k.val : ℝ) / (t : ℝ))|}
  -- Continuous bulk values at both times make the strict increment event measurable.
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (((measurable_shortExitBulkValue k 0 (t + h) zero_le).sub
      (measurable_shortExitBulkValue k 0 t zero_le)).sub_const _))
  have htail := ht k P hP hPi t h htime hscale m hm
  constructor
  · intro hp
    have hs : ∀ i : Fin k.val, extra ≠ (extra + 1) + (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k ℓ (extra + 1) extra hp hs A C P hP hPi
      E hE
    -- The marginal equality applies the bulk strict-increment estimate on the physical slice.
    constructor
    · convert (brownian_prefix_block_laws μ B hB hind k ℓ extra hp A P hP
      hPi).1.nullMeasurableSet_preimage hE using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A]
    · convert hmap.1.le.trans htail using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A]
  · intro hs
    have hp : ∀ i : Fin k.val, extra ≠ (extra - 1) - (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k (extra - 1) j extra hp hs A C P hP hPi
      E hE
    constructor
    · convert (brownian_suffix_block_laws μ B hB hind k j extra hs C P hP
      hPi).2.1.nullMeasurableSet_preimage hE using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C]
    · convert hmap.2.le.trans htail using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C]

/-- The global log-time barrier transports to each physical slice by
`brownian_global_log_time_barrier`, `lastPassage_prefix_readout`,
`lastPassage_suffix_readout`, `brownian_prefix_block_laws` and
`brownian_suffix_block_laws`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_global_log_time_barrier :
    ∃ D c Q : ℝ, 0 < D ∧ 0 < c ∧ 0 < Q ∧
      ∀ (k : ℕ+) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (ℓ j extra : ℤ),
      ∀ (A C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
      ∀ m : ℝ, 0 ≤ m →
      ((∀ i : Fin k.val, extra ≠ ℓ - (i.val : ℤ)) →
      NullMeasurableSet {ω | ∃ u : ℝ,
        m + Q * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
          (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
            prefixSliceValue B k ℓ A (Real.toNNReal (Real.exp u)) ω - 2 * Real.sqrt k.val)} μ ∧
      μ.real {ω | ∃ u : ℝ,
        m + Q * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
          (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
            prefixSliceValue B k ℓ A (Real.toNNReal (Real.exp u)) ω - 2 * Real.sqrt k.val)} ≤
        D * Real.exp (-c * m ^ ((3 : ℝ) / 2))) ∧
      ((∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) →
      NullMeasurableSet {ω | ∃ u : ℝ,
        m + Q * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
          (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
            suffixSliceValue B k j C (Real.toNNReal (Real.exp u)) ω - 2 * Real.sqrt k.val)} μ ∧
      μ.real {ω | ∃ u : ℝ,
        m + Q * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
          (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
            suffixSliceValue B k j C (Real.toNNReal (Real.exp u)) ω - 2 * Real.sqrt k.val)} ≤
        D * Real.exp (-c * m ^ ((3 : ℝ) / 2))) := by
  obtain ⟨D, c, Q, hD, hc, hQ, ht⟩ := brownian_global_log_time_barrier
  refine ⟨D, c, Q, hD, hc, hQ, ?_⟩
  intro k Ω _ μ _ B hB hind ℓ j extra A C P _ hP hPi m hm
  let E := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ u : ℝ,
    m + Q * (Real.log (1 + (k.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
      (k.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
        shortExitBulkValue k 0 (Real.toNNReal (Real.exp u)) zero_le g - 2 * Real.sqrt k.val)}
  have htail := ht k P hP hPi m hm
  change MeasurableSet E ∧ _ at htail
  constructor
  · intro hp
    -- The shifted suffix block gives the prefix marginal needed to transfer the bulk barrier tail.
    have hs : ∀ i : Fin k.val, extra ≠ (extra + 1) + (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k ℓ (extra + 1) extra hp hs A C P hP hPi
      E htail.1
    constructor
    · convert (brownian_prefix_block_laws μ B hB hind k ℓ extra hp A P hP
      hPi).1.nullMeasurableSet_preimage htail.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A]
    · convert hmap.1.le.trans htail.2 using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A]
  · intro hs
    -- The shifted prefix block gives the suffix marginal needed to transfer the bulk barrier tail.
    have hp : ∀ i : Fin k.val, extra ≠ (extra - 1) - (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k (extra - 1) j extra hp hs A C P hP hPi
      E htail.1
    constructor
    · convert (brownian_suffix_block_laws μ B hB hind k j extra hs C P hP
      hPi).2.1.nullMeasurableSet_preimage htail.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C]
    · convert hmap.2.le.trans htail.2 using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C]

/-- The scaled short-slice bound transports to either physical slice by
`brownian_short_slice_scaled_tail`, `lastPassage_prefix_readout`,
`lastPassage_suffix_readout`, `brownian_prefix_block_laws` and
`brownian_suffix_block_laws`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_short_scaled_tail :
    ∃ D c Q : ℝ, 0 < D ∧ 0 < c ∧ 0 ≤ Q ∧
      ∀ (k : ℕ+) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (ℓ j extra : ℤ),
      ∀ (A C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
      ∀ r a : ℝ, 0 < r → 0 ≤ a →
      ((∀ i : Fin k.val, extra ≠ ℓ - (i.val : ℤ)) →
      NullMeasurableSet {ω | ∃ t : ℝ≥0, Q + a < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B k ℓ A t ω / r - Real.sqrt k.val * (1 + (t : ℝ) / r ^ 2))} μ ∧
      μ.real {ω | ∃ t : ℝ≥0, Q + a < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B k ℓ A t ω / r - Real.sqrt k.val * (1 + (t : ℝ) / r ^ 2))} ≤
        D * Real.exp (-c * min (a ^ ((3 : ℝ) / 2))
          (((k.val : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4)))) ∧
      ((∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) →
      NullMeasurableSet {ω | ∃ t : ℝ≥0, Q + a < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
        (suffixSliceValue B k j C t ω / r - Real.sqrt k.val * (1 + (t : ℝ) / r ^ 2))} μ ∧
      μ.real {ω | ∃ t : ℝ≥0, Q + a < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
        (suffixSliceValue B k j C t ω / r - Real.sqrt k.val * (1 + (t : ℝ) / r ^ 2))} ≤
        D * Real.exp (-c * min (a ^ ((3 : ℝ) / 2))
          (((k.val : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4)))) := by
  obtain ⟨D, c, Q, hD, hc, hQ, ht⟩ := brownian_short_slice_scaled_tail
  refine ⟨D, c, Q, hD, hc, hQ, ?_⟩
  intro k Ω _ μ _ B hB hind ℓ j extra A C P _ hP hPi r a hr ha
  let E := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
    Q + a < (k.val : ℝ) ^ ((1 : ℝ) / 6) *
      (shortExitBulkValue k 0 t zero_le g / r - Real.sqrt k.val * (1 + (t : ℝ) / r ^ 2))}
  have htail := ht k P hP hPi r a hr ha
  change MeasurableSet E ∧ _ at htail
  constructor
  · intro hp
    -- The later auxiliary block avoids the extra row before applying the prefix tail bound.
    have hs : ∀ i : Fin k.val, extra ≠ (extra + 1) + (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k ℓ (extra + 1) extra hp hs A C P hP hPi
      E htail.1
    constructor
    · convert (brownian_prefix_block_laws μ B hB hind k ℓ extra hp A P hP
      hPi).1.nullMeasurableSet_preimage htail.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A]
    · convert hmap.1.le.trans htail.2 using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, prefix_eq B k ℓ extra A]
  · intro hs
    -- The earlier auxiliary block avoids the extra row before applying the suffix tail bound.
    have hp : ∀ i : Fin k.val, extra ≠ (extra - 1) - (i.val : ℤ) := by
      intro i; have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _; omega
    have hmap := brownian_slice_marginal_event μ B hB hind k (extra - 1) j extra hp hs A C P hP hPi
      E htail.1
    constructor
    · convert (brownian_suffix_block_laws μ B hB hind k j extra hs C P hP
      hPi).2.1.nullMeasurableSet_preimage htail.1 using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C]
    · convert hmap.2.le.trans htail.2 using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, suffix_eq B k j extra C]

end PathLaws.DL
end
