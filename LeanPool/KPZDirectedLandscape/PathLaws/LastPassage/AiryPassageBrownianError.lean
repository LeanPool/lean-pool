/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGeneralOnePointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonEntranceLaw
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTimeTailEstimates
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageSummableError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-! # Airy passage brownian error -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace PathLaws.DL

/-- The forward halves of the independent rows have the joint law of rectangle
rows 1 through n+1, by `rectangle_input_law` and
`forward_wiener_rows_map_eq_brownianRowLaw`. This joint-law comparison is
part of the Lean derivation using the authorized bulk estimate. -/
theorem brownian_forward_rows_eq_rectangle_bulk_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [hμ : IsProbabilityMeasure μ]
    (n : ℕ) (W : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hi : iIndepFun W μ)
    (P : Measure (StationaryOCY.LastPassageModel (n + 1))) [hprob : IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (n + 1) => M.val i) P) :
    μ.map (fun ω i => forwardIncrementHalfPath 0 (W i ω)) =
      P.map (fun M (i : Fin (n + 1)) => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M
        i.succ) := by
  obtain ⟨_, hgi, hG, _⟩ := @rectangle_input_law ⟨n + 1, Nat.succ_pos n⟩ P hprob hP hPi
  have hm (i : Fin (n + 1)) :
      AEMeasurable (fun M => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i.succ) P :=
    brownian_continuousPath_aemeasurable P _ (hG i.succ)
  have hlaw (i : Fin (n + 1)) :
      P.map (fun M => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i.succ) =
        (standardWienerPathLaw : Measure NonnegativePath) := by
    let V : ProbabilityMeasure NonnegativePath := ⟨_,
      (Measure.isProbabilityMeasure_map_iff (hm i)).2 hprob⟩
    have hv : V = standardWienerPathLaw := Provider.brownian_coordinate_law_eq V _
      (brownian_continuousPath_map P _ (hG i.succ)) standardWienerPathLaw_isBrownian
    exact congrArg (fun ν : ProbabilityMeasure NonnegativePath => (ν : Measure NonnegativePath)) hv
  rw [forward_wiener_rows_map_eq_brownianRowLaw μ W hW hi,
    (hgi.precomp (Fin.succ_injective _)).map_fun_eq_pi_map hm]
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  exact (hlaw i).symm

/-- Read the last passage of an array of nonnegative-time paths on `[0,T]`.
The rows agree with the bulk coordinates in `shortExitBulkProfiles_apply`. -/
noncomputable def forwardRowsPassage {n : ℕ} (T : ℝ≥0)
    (g : Fin (n + 1) → C(ℝ≥0, ℝ)) : ℝ :=
  lastPassage (fun i => (g i).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩)
    (horizontalInterval T T.val_nonneg)

/-- The common passage readout is measurable by `measurable_lastPassage_profiles`. -/
theorem measurable_forwardRowsPassage {n : ℕ} (T : ℝ≥0) :
    Measurable (forwardRowsPassage (n := n) T) := by
  apply (measurable_lastPassage_profiles _).comp
  apply (continuous_pi fun i => (ContinuousMap.continuous_precomp
    ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply i)).measurable

private theorem passage_eq_on_nonnegative {n : ℕ} (T : ℝ≥0) (f g : RowProfiles n)
    (h : ∀ i t, 0 ≤ t → f i t = g i t) :
    lastPassage f (horizontalInterval T T.val_nonneg) =
      lastPassage g (horizontalInterval T T.val_nonneg) := by
  have hunit (i : Fin (n + 1)) (t : ℝ) (ht : 0 ≤ t) :
      f i t = g i (((1 : ℝ≥0) : ℝ) * t) / 1 := by
    simpa only [NNReal.coe_one, one_mul, div_one] using h i t ht
  simpa only [NNReal.coe_one, one_mul, div_one] using
    lastPassage_dilate_of_profiles 1 T zero_lt_one 1 zero_lt_one f g hunit

/-- The original rows and their forward increment readout have the same passage
almost surely, by `IsTwoSidedBrownianReal.aemeasurable_and_zero_provider` and the unit-scale
specialization of `lastPassage_dilate_of_profiles`. -/
theorem brownian_rows_passage_ae_eq_forward {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ)
    (W : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (T : ℝ≥0) :
    (fun ω => lastPassage (fun i => W i ω) (horizontalInterval T T.val_nonneg)) =ᵐ[μ]
      (fun ω => forwardRowsPassage T (fun i => forwardIncrementHalfPath 0 (W i ω))) := by
  have hz : ∀ᵐ ω ∂μ, ∀ i, W i ω 0 = 0 :=
    ae_all_iff.mpr fun i => (hW i).aemeasurable_and_zero_provider.2
  filter_upwards [hz] with ω hzero
  apply passage_eq_on_nonnegative
  intro i t ht
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Real.coe_toNNReal t ht, forwardIncrementHalfPath_apply, zero_add, hzero, sub_zero]

/-- The common readout selects exactly the non-boundary bulk rows, by
`shortExitBulkProfiles_apply`. -/
theorem forwardRowsPassage_eq_rectangle_bulk (n : ℕ) (T : ℝ≥0)
    (g : Fin (n + 2) → C(ℝ≥0, ℝ)) :
    forwardRowsPassage T (fun i : Fin (n + 1) => g i.succ) =
      shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 T zero_le g := by
  change lastPassage _ (horizontalInterval T T.val_nonneg) =
    lastPassage _ (horizontalInterval T T.val_nonneg)
  apply passage_eq_on_nonnegative
  intro i t ht
  have hrow := shortExitBulkProfiles_apply ⟨n + 1, Nat.succ_pos n⟩ g i t.toNNReal
  rw [Real.coe_toNNReal t ht] at hrow
  exact hrow.symm

/-- The actual passage has the stationary rectangle bulk law. Lean transports
the joint forward row law through `measurable_forwardRowsPassage` to apply the
authorized bulk estimate for the fluctuation in DOV `E:Wk-2`. -/
theorem brownian_rows_passage_eq_rectangle_bulk_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [hμ : IsProbabilityMeasure μ]
    (n : ℕ) (W : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hi : iIndepFun W μ)
    (P : Measure (StationaryOCY.LastPassageModel (n + 1))) [hprob : IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (n + 1) => M.val i) P)
    (T : ℝ≥0) :
    μ.map (fun ω => lastPassage (fun i => W i ω) (horizontalInterval T T.val_nonneg)) =
      (rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P).map
        (shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 T zero_le) := by
  obtain ⟨_, hgi, hG, _⟩ := @rectangle_input_law ⟨n + 1, Nat.succ_pos n⟩ P hprob hP hPi
  have hm : AEMeasurable (fun M i => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i) P :=
    AEMeasurable.of_eval fun i => brownian_continuousPath_aemeasurable P _ (hG i)
  have hf : AEMeasurable (fun ω i => forwardIncrementHalfPath 0 (W i ω)) μ :=
    AEMeasurable.of_eval fun i => brownian_continuousPath_aemeasurable μ _
      ((isBrownianReal_increment_half_families hW 0).1 i)
  have he : P.map (fun M i => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i) =
      rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P := by
    exact hgi.map_fun_eq_pi_map (fun i => brownian_continuousPath_aemeasurable P _ (hG i))
  calc
    _ = μ.map (fun ω => forwardRowsPassage T (fun i => forwardIncrementHalfPath 0 (W i ω))) :=
      Measure.map_congr (brownian_rows_passage_ae_eq_forward μ n W hW T)
    _ = (μ.map (fun ω i => forwardIncrementHalfPath 0 (W i ω))).map (forwardRowsPassage T) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_forwardRowsPassage T).aemeasurable hf).symm
    _ = (P.map (fun M (i : Fin (n + 1)) => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M
      i.succ)).map (forwardRowsPassage T) := by
      rw [brownian_forward_rows_eq_rectangle_bulk_law μ n W hW hi P hP hPi]
    _ = P.map (fun M => forwardRowsPassage T (fun i : Fin (n + 1) => rectangleBrownianInput (n := ⟨n
      + 1, Nat.succ_pos n⟩) M i.succ)) := by
      exact AEMeasurable.map_map_of_aemeasurable (measurable_forwardRowsPassage T).aemeasurable
        (AEMeasurable.of_eval fun i => brownian_continuousPath_aemeasurable P _ (hG i.succ))
    _ = P.map (fun M => shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 T zero_le
        (fun i => rectangleBrownianInput (n := ⟨n + 1, Nat.succ_pos n⟩) M i)) := by
      congr 1
      funext M
      exact forwardRowsPassage_eq_rectangle_bulk n T _
    _ = _ := by
      rw [← he, AEMeasurable.map_map_of_aemeasurable
        (measurable_shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 T zero_le).aemeasurable hm]
      rfl

/-- Positive scaling commutes with last passage by
`brownian_fixed_slab_lastPassage_affine` with the identity clock and zero row offsets. -/
theorem lastPassage_positive_smul {n : ℕ} (f : RowProfiles n) (xy : TimeInterval)
    (c : ℝ) (hc : 0 < c) :
    lastPassage (fun i => c • f i) xy = c * lastPassage f xy := by
  rcases xy with ⟨⟨a, b⟩, hab⟩
  have hprofile (i : Fin (n + 1)) (u : ℝ) :
      f i u = (c • f i) (0 + 1 * u) / c - 0 := by
    simp only [smul_apply, smul_eq_mul, one_mul, zero_add, sub_zero]
    rw [mul_comm, mul_div_cancel_right₀ _ hc.ne']
  simpa only [one_mul, zero_add] using
    brownian_fixed_slab_lastPassage_affine (fun i => c • f i) f
      0 1 a b c zero_lt_one hc hab (fun _ => 0) hprofile

/-- In the derivation of DOV `E:Wk-2`, the one-path case of `E:Wf-one` identifies
passage with the melon top line, which is bounded by `T:top-bd`. Lean uses
`brownian_rows_passage_eq_rectangle_bulk_law` to apply the authorized
`brownian_bulk_general_one_point_tail` on the given rows. -/
theorem brownian_actual_rows_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (W : Fin (n + 1) → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : Measure (StationaryOCY.LastPassageModel (n + 1))) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (n + 1) => M.val i) P →
      ∀ (T : ℝ≥0), 0 < T → ∀ m : ℝ, 0 ≤ m →
      μ.real {ω | m * (Real.sqrt (T : ℝ) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |lastPassage (fun i => W i ω) (horizontalInterval T T.val_nonneg) -
          2 * Real.sqrt ((n + 1 : ℝ) * (T : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_bulk_general_one_point_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω _ μ hμ n W hW hi P hprob hP hPi T hT m hm
  let S : Set ℝ := {z | m * (Real.sqrt (T : ℝ) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
    |z - 2 * Real.sqrt ((n + 1 : ℝ) * (T : ℝ))|}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hF : AEMeasurable (fun ω => lastPassage (fun i => W i ω) (horizontalInterval T T.val_nonneg))
      μ := by
    apply AEMeasurable.congr
      ((measurable_forwardRowsPassage T).comp_aemeasurable (AEMeasurable.of_eval fun i =>
        brownian_continuousPath_aemeasurable μ _ ((isBrownianReal_increment_half_families hW 0).1
          i)))
    exact (brownian_rows_passage_ae_eq_forward μ n W hW T).symm
  have hG := measurable_shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 T zero_le
  have he := congrArg (fun ν : Measure ℝ => ν.real S)
    (@brownian_rows_passage_eq_rectangle_bulk_law Ω _ μ hμ n W hW hi P hprob hP hPi T)
  simp only [measureReal_def, Measure.map_apply_of_aemeasurable hF hS,
    Measure.map_apply hG hS] at he
  change μ.real _ = (rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P).real _ at he
  change μ.real ((fun ω => lastPassage (fun i => W i ω) (horizontalInterval T T.val_nonneg)) ⁻¹' S)
      ≤ _
  rw [he]
  have ht := @htail ⟨n + 1, Nat.succ_pos n⟩ T hT P hprob hP hPi m hm
  change (rectangleBrownianInputLaw ⟨n + 1, Nat.succ_pos n⟩ P).real
    {g | m * (Real.sqrt (T : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 6)) ≤
      |shortExitBulkValue ⟨n + 1, Nat.succ_pos n⟩ 0 T zero_le g -
        2 * Real.sqrt (((n + 1 : ℕ) : ℝ) * (T : ℝ))|} ≤ _ at ht
  simpa only [S, Set.preimage_ofPred_eq, Nat.cast_add, Nat.cast_one] using ht

/-- Scale the same rows and their centered passage by √2 using
`lastPassage_positive_smul`. At T = 1 and k = n+1, the centered readout on
these variance-two rows, multiplied by k^(1/6), is the fluctuation Yₖ of
DOV `E:Wk-2`. The displayed tail uses threshold √2 times m for Yₖ. -/
theorem brownian_varianceTwo_rows_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (W : Fin (n + 1) → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : Measure (StationaryOCY.LastPassageModel (n + 1))) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel (n + 1) => M.val i) P →
      ∀ (T : ℝ≥0), 0 < T → ∀ m : ℝ, 0 ≤ m →
      μ.real {ω | m * (Real.sqrt (2 * (T : ℝ)) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |lastPassage (fun i => Real.sqrt 2 • W i ω) (horizontalInterval T T.val_nonneg) -
          2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_actual_rows_one_point_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω _ μ hμ n W hW hi P hprob hP hPi T hT m hm
  have htwo : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hcenter : 2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ)) =
      Real.sqrt 2 * (2 * Real.sqrt ((n + 1 : ℝ) * (T : ℝ))) := by
    rw [show (2 : ℝ) * (n + 1) * (T : ℝ) = 2 * ((n + 1) * (T : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hscale : Real.sqrt (2 * (T : ℝ)) = Real.sqrt 2 * Real.sqrt (T : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hevent : {ω | m * (Real.sqrt (2 * (T : ℝ)) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |lastPassage (fun i => Real.sqrt 2 • W i ω) (horizontalInterval T T.val_nonneg) -
          2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|} =
      {ω | m * (Real.sqrt (T : ℝ) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |lastPassage (fun i => W i ω) (horizontalInterval T T.val_nonneg) -
          2 * Real.sqrt ((n + 1 : ℝ) * (T : ℝ))|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lastPassage_positive_smul _ _ _ htwo, hcenter, hscale,
      ← mul_sub, abs_mul, abs_of_pos htwo]
    rw [show m * (Real.sqrt 2 * Real.sqrt (T : ℝ) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) =
      Real.sqrt 2 * (m * (Real.sqrt (T : ℝ) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6))) by ring]
    exact mul_le_mul_iff_right₀ htwo
  rw [hevent]
  exact @htail Ω _ μ hμ n W hW hi P hprob hP hPi T hT m hm

private theorem exists_rectangle_brownian_reference (n : ℕ) :
    ∃ P : Measure (StationaryOCY.LastPassageModel n), IsProbabilityMeasure P ∧
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) ∧
      iIndepFun (fun i (M : StationaryOCY.LastPassageModel n) => M.val i) P := by
  -- Reindex the independent product coordinates without changing their laws.
  obtain ⟨Q, hQ, hIndep, hBrownian⟩ := exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure Q := hQ
  let B : ℤ → (ℕ → C(ℝ, ℝ)) → C(ℝ, ℝ) := fun i b => b (Equiv.intEquivNat i)
  have hB (i : ℤ) : IsTwoSidedBrownianReal (B i) Q := hBrownian _
  have hBI : iIndepFun B Q := hIndep.precomp Equiv.intEquivNat.injective
  -- Lift the finite coordinate law to the stationary model via the public interface.
  exact brownian_public_reference_model_law Q B hB hBI n

/-- The three-halves tail holds for the same variance-two Brownian rows with no
reference-law assumption, by `brownian_varianceTwo_rows_one_point_tail` and
`brownian_public_reference_model_law`. -/
theorem brownian_varianceTwo_passage_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (W : Fin (n + 1) → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (T : ℝ≥0), 0 < T → ∀ m : ℝ, 0 ≤ m →
      μ.real {ω | m * (Real.sqrt (2 * (T : ℝ)) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |lastPassage (fun i => Real.sqrt 2 • W i ω) (horizontalInterval T T.val_nonneg) -
          2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_varianceTwo_rows_one_point_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω _ μ hμ n W hW hi T hT m hm
  obtain ⟨P, hP, hB, hI⟩ := exists_rectangle_brownian_reference (n + 1)
  exact @ht Ω _ μ hμ n W hW hi P hP hB hI T hT m hm

/-- At threshold one, `brownian_varianceTwo_passage_tail` applies with the
reciprocal fluctuation scale, yielding the bound used for summation. -/
theorem brownian_varianceTwo_passage_threshold_one :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (W : Fin (n + 1) → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (T : ℝ≥0), 0 < T →
      μ.real {ω | 1 ≤ |lastPassage (fun i => Real.sqrt 2 • W i ω)
        (horizontalInterval T T.val_nonneg) - 2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|} ≤
        K * Real.exp (-c * ((Real.sqrt (2 * (T : ℝ)) *
          (n + 1 : ℝ) ^ (-(1 : ℝ) / 6))⁻¹) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_varianceTwo_passage_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω _ μ hμ n W hW hi T hT
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hs : 0 < Real.sqrt (2 * (T : ℝ)) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hN _)
  have h := @ht Ω _ μ hμ n W hW hi T hT _ (inv_nonneg.mpr hs.le)
  rw [inv_mul_cancel₀ hs.ne'] at h
  exact h


private theorem summable_quarter_exp (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4))) := by
  have hs : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ))) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by norm_num))
  apply hs.of_norm_bounded_eventually_nat
  have hb := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show 0 < a / 2 by positivity)
  have hk : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [hk.eventually hb] with n hn
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  have hpow : 0 ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hnpos.le _
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at hn
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he : -a * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ -2 * Real.log ((n : ℝ) + 1) := by
    nlinarith
  calc
    _ ≤ Real.exp (-2 * Real.log ((n : ℝ) + 1)) := Real.exp_le_exp.mpr he
    _ = _ := by rw [Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos hnpos]; congr 1; ring

private theorem reciprocal_scale_rpow (x k : ℝ) (hk : 0 < k) :
    ((Real.sqrt (2 * x) * k ^ (-(1 : ℝ) / 6))⁻¹) ^ ((3 : ℝ) / 2) =
      (Real.sqrt (2 * x))⁻¹ ^ ((3 : ℝ) / 2) * k ^ ((1 : ℝ) / 4) := by
  rw [mul_inv_rev, show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hk.le, inv_inv]
  rw [mul_comm, Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hk.le _), ← Real.rpow_mul hk.le]
  congr 1
  norm_num

/-- The requested threshold-one sum is a consequence of the marginal bound
`brownian_varianceTwo_passage_threshold_one` for the fluctuation in DOV
`E:Wk-2` at unit time and its extension to fixed positive duration. -/
theorem brownian_varianceTwo_passage_error_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (W : (n : ℕ) → Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) (μ n))
    (hi : ∀ n, iIndepFun (W n) (μ n)) (T : ℝ≥0) (hT : 0 < T) :
    (∑' n, μ n {ω | 1 < |lastPassage (fun i => Real.sqrt 2 • W n i ω)
      (horizontalInterval T T.val_nonneg) - 2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|}) < ⊤ := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_varianceTwo_passage_threshold_one
  let a : ℝ := c * (Real.sqrt (2 * (T : ℝ)))⁻¹ ^ ((3 : ℝ) / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos hc (Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _)
  have hsum : Summable (fun n : ℕ => K * Real.exp (-a * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4))) :=
    (summable_quarter_exp a ha).mul_left K
  have hbound (n : ℕ) : μ n {ω | 1 < |lastPassage (fun i => Real.sqrt 2 • W n i ω)
      (horizontalInterval T T.val_nonneg) - 2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|} ≤
      ENNReal.ofReal (K * Real.exp (-a * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4))) := by
    let : IsProbabilityMeasure (μ n) := hμ n
    let E := {ω | 1 ≤ |lastPassage (fun i => Real.sqrt 2 • W n i ω)
      (horizontalInterval T T.val_nonneg) - 2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|}
    have hreal := @ht Ω _ (μ n) (hμ n) n (W n) (hW n) (hi n) T hT
    have hk : 0 < (n + 1 : ℝ) := by positivity
    rw [reciprocal_scale_rpow (T : ℝ) (n + 1 : ℝ) hk] at hreal
    have hh : (μ n).real E ≤ K * Real.exp (-a * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) := by
      convert hreal using 1; dsimp [a, E]; ring_nf
    calc
      μ n {ω | 1 < |lastPassage (fun i => Real.sqrt 2 • W n i ω)
        (horizontalInterval T T.val_nonneg) - 2 * Real.sqrt (2 * (n + 1 : ℝ) *
            (T : ℝ))|} ≤ μ n E := by
          apply measure_mono
          intro ω h
          simp only [Set.mem_ofPred_eq] at h
          simpa only [E, Set.mem_ofPred_eq] using le_of_lt h
      _ = ENNReal.ofReal ((μ n).real E) := (ofReal_measureReal (measure_ne_top (μ n) E)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hh
  exact lt_of_le_of_lt (tsum_le_tsum hbound) hsum.tsum_ofReal_lt_top

/-- The Brownian input `hH` of `airy_passage_optimized_summable_error` follows
from `brownian_varianceTwo_passage_error_sum` for every logarithmic exponent
(DOV Theorem 6.3, Step 4). -/
theorem brownian_varianceTwo_passage_optimized_hH {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (W : (n : ℕ) → Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) (μ n))
    (hi : ∀ n, iIndepFun (W n) (μ n)) (T : ℝ≥0) (hT : 0 < T) (d : ℕ) :
    (∑' n, μ n {ω | (n : ℝ) ^ ((3 : ℝ) / 7) * Real.log n ^ d <
      |lastPassage (fun i => Real.sqrt 2 • W n i ω) (horizontalInterval T T.val_nonneg) -
        2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|}) < ⊤ := by
  have hsum := brownian_varianceTwo_passage_error_sum μ hμ W hW hi T hT
  -- Both factors in the optimized threshold are eventually at least one.
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((hlog.eventually_ge_atTop 1).and (eventually_ge_atTop (1 : ℕ)))
  let E : ℕ → Set Ω := fun n => {ω | (n : ℝ) ^ ((3 : ℝ) / 7) * Real.log n ^ d <
    |lastPassage (fun i => Real.sqrt 2 • W n i ω) (horizontalInterval T T.val_nonneg) -
      2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|}
  let F : ℕ → Set Ω := fun n => {ω | 1 < |lastPassage (fun i => Real.sqrt 2 • W n i ω)
    (horizontalInterval T T.val_nonneg) - 2 * Real.sqrt (2 * (n + 1 : ℝ) * (T : ℝ))|}
  have hEF : ∀ n ≥ N, E n ⊆ F n := by
    intro n hn ω hω
    obtain ⟨hnlog, hn1⟩ := hN n hn
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hp : 1 ≤ (n : ℝ) ^ ((3 : ℝ) / 7) := Real.one_le_rpow hnreal (by norm_num)
    have hl : 1 ≤ Real.log n ^ d := one_le_pow₀ hnlog
    have hscale : 1 ≤ (n : ℝ) ^ ((3 : ℝ) / 7) * Real.log n ^ d := by nlinarith
    exact lt_of_le_of_lt hscale hω
  have hpref := airy_passage_finite_prefix μ hμ E F N hEF
  exact lt_of_le_of_lt hpref (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top N, hsum⟩)

end PathLaws.DL
end
