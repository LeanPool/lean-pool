/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTimeBarrier
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageBrownianError
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteReversal
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReversedIncrements
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTimeTailEstimates
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReadout
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicStartTail

/-! # The Brownian time barrier for all start times (memo node SH11, probabilistic input)

DOV Proposition 2.7 (= [DV21a, Prop. 4.3]; package `brownian_time_barrier`) bounds the last
passage value from time `0` to every time `t ≥ 0`, simultaneously in `t`, across `N` independent
standard Brownian rows:
`B[0 → t] ≤ 2√(Nt) + √t N^{-1/6} (m + B log^{2/3}(1 + N^{1/3} |log t|))`
outside an event of probability at most `A e^{-c m^{3/2}}`.

The exit-point estimate of memo §3.3 needs the same bound for a fixed end time `T` and all start
times `z ≤ T`. We transfer the package bound to any family of independent two-sided Brownian rows
(`forward_barrier`) and then reverse time and the row order about `T` (`reversed_barrier`): the
reversed increments `t ↦ W_j(T) - W_j(T - t)` are again independent two-sided Brownian motions
(`IsTwoSidedBrownianReal.reversed_increments`), and last passage is invariant under the signed
reversal (`lastPassage_reverse`). We also record the one-point tail at a fixed time from `0`
without a reference model (`rows_one_point_tail`). -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

open PathLaws PathLaws.DL

/-- The DOV Proposition 2.7 barrier for `N` rows at duration `t`. -/
@[expose] noncomputable def lppBarrier (N m B t : ℝ) : ℝ :=
  2 * Real.sqrt (N * t) + Real.sqrt t * N ^ (-(1 : ℝ) / 6) *
    (m + B * (Real.log (1 + N ^ ((1 : ℝ) / 3) * |Real.log t|)) ^ ((2 : ℝ) / 3))

/-- A reference law on the stationary last-passage model with independent Brownian rows. -/
theorem exists_barrier_reference_model (n : ℕ) :
    ∃ P : Measure (StationaryOCY.LastPassageModel n), IsProbabilityMeasure P ∧
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) ∧
      iIndepFun (fun i (M : StationaryOCY.LastPassageModel n) => M.val i) P := by
  obtain ⟨Q, hQ, hIndep, hBrownian⟩ := exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure Q := hQ
  let B : ℤ → (ℕ → C(ℝ, ℝ)) → C(ℝ, ℝ) := fun i b => b (Equiv.intEquivNat i)
  exact brownian_public_reference_model_law Q B (fun _ => hBrownian _)
    (hIndep.precomp Equiv.intEquivNat.injective) n

/-- Last passage from time `0` is the forward-rows readout of the forward increment half-paths
(for every end time, with no condition at `0`). -/
theorem lastPassage_eq_forwardRowsPassage {n : ℕ} (W : Fin (n + 1) → C(ℝ, ℝ)) (t : ℝ)
    (ht : 0 ≤ t) :
    lastPassage W (horizontalInterval t ht) =
      forwardRowsPassage ⟨t, ht⟩ (fun i => forwardIncrementHalfPath 0 (W i)) := by
  have h := lastPassage_translate_rows W
    (fun i => (forwardIncrementHalfPath 0 (W i)).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩)
    0 t ht (fun i => W i 0) (fun i x hx => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, forwardIncrementHalfPath_apply,
        Real.coe_toNNReal x hx])
  have hint : (⟨(0, t - 0), sub_nonneg.mpr ht⟩ : TimeInterval) = horizontalInterval t ht :=
    Subtype.ext (by simp [horizontalInterval])
  rw [hint] at h
  exact h

/-- **Forward barrier**: DOV Proposition 2.7 for any independent two-sided Brownian rows. -/
theorem forward_barrier :
    ∃ A c B : ℝ, 0 < A ∧ 0 < c ∧ 0 < B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
        (W : Fin (n + 1) → Ω → C(ℝ, ℝ)), (∀ i, IsTwoSidedBrownianReal (W i) μ) →
        iIndepFun W μ → ∀ m : ℝ, 0 ≤ m →
        μ {ω | ∃ (t : ℝ) (ht : 0 ≤ t), lppBarrier ((n + 1 : ℕ) : ℝ) m B t <
          lastPassage (fun i => W i ω) (horizontalInterval t ht)} ≤
          ENNReal.ofReal (A * Real.exp (-c * m ^ ((3 : ℝ) / 2))) := by
  obtain ⟨A, c, B, hA, hc, hB, hbar⟩ := brownian_time_barrier
  refine ⟨A, c, B, hA, hc, hB, ?_⟩
  intro Ω _ μ _ n W hW hind m hm
  let n' : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  obtain ⟨P, hP, hPB, hPI⟩ := exists_barrier_reference_model (n + 1)
  let : IsProbabilityMeasure P := hP
  obtain ⟨hEm, hEP⟩ := @hbar n' P hP hPB hPI m hm
  -- The event on the bulk rows only.
  let E' : Set (Fin (n + 1) → C(ℝ≥0, ℝ)) :=
    {h | ∃ t : ℝ≥0, lppBarrier ((n + 1 : ℕ) : ℝ) m B t < forwardRowsPassage t h}
  have hsucc : Measurable (fun (g : Fin (n + 2) → C(ℝ≥0, ℝ)) (i : Fin (n + 1)) => g i.succ) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hEeq : {g : Fin (n' + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      2 * Real.sqrt ((n'.val : ℝ) * (t : ℝ)) + Real.sqrt (t : ℝ) * (n'.val : ℝ) ^ (-(1 : ℝ) / 6) *
        (m + B * (Real.log (1 + (n'.val : ℝ) ^ ((1 : ℝ) / 3) * |Real.log (t : ℝ)|)) ^
          ((2 : ℝ) / 3)) < shortExitBulkValue n' 0 t zero_le g} =
      (fun (g : Fin (n + 2) → C(ℝ≥0, ℝ)) (i : Fin (n + 1)) => g i.succ) ⁻¹' E' := by
    ext g
    refine exists_congr fun t => ?_
    rw [← forwardRowsPassage_eq_rectangle_bulk n t g]
    rfl
  simp only [hEeq] at hEm hEP
  have hcons : Measurable (fun h : Fin (n + 1) → C(ℝ≥0, ℝ) =>
      (Fin.cons 0 h : Fin (n + 2) → C(ℝ≥0, ℝ))) := by
    refine measurable_pi_iff.2 fun j => ?_
    cases j using Fin.cases with
    | zero => simp
    | succ i => simpa using measurable_pi_apply i
  have hE'm : MeasurableSet E' := by
    have := hcons hEm
    simp only [Set.preimage_preimage, Fin.cons_succ] at this
    exact this
  -- The forward half-paths.
  let F : Ω → Fin (n + 1) → C(ℝ≥0, ℝ) := fun ω i => forwardIncrementHalfPath 0 (W i ω)
  have hF : AEMeasurable F μ := AEMeasurable.of_eval fun i =>
    brownian_continuousPath_aemeasurable μ _ ((isBrownianReal_increment_half_families hW 0).1 i)
  have hsub : {ω | ∃ (t : ℝ) (ht : 0 ≤ t), lppBarrier ((n + 1 : ℕ) : ℝ) m B t <
      lastPassage (fun i => W i ω) (horizontalInterval t ht)} ⊆ F ⁻¹' E' := by
    rintro ω ⟨t, ht, hlt⟩
    rw [lastPassage_eq_forwardRowsPassage _ t ht] at hlt
    exact ⟨⟨t, ht⟩, hlt⟩
  -- Transport to the rectangle input law.
  obtain ⟨_, hgi, hG, _⟩ := @rectangle_input_law n' P hP hPB hPI
  have hm : AEMeasurable (fun M i => rectangleBrownianInput (n := n') M i) P :=
    AEMeasurable.of_eval fun i => brownian_continuousPath_aemeasurable P _ (hG i)
  have hlaw : P.map (fun M i => rectangleBrownianInput (n := n') M i) =
      rectangleBrownianInputLaw n' P :=
    hgi.map_fun_eq_pi_map (fun i => brownian_continuousPath_aemeasurable P _ (hG i))
  have hfwd := @brownian_forward_rows_eq_rectangle_bulk_law Ω _ μ _ n W hW hind P hP hPB hPI
  calc μ _ ≤ μ (F ⁻¹' E') := measure_mono hsub
    _ = (μ.map F) E' := (Measure.map_apply_of_aemeasurable hF hE'm).symm
    _ = (P.map (fun M (i : Fin (n + 1)) => rectangleBrownianInput (n := n') M i.succ)) E' :=
        by rw [← hfwd]
    _ = P ((fun M (i : Fin (n + 1)) => rectangleBrownianInput (n := n') M i.succ) ⁻¹' E') :=
        Measure.map_apply_of_aemeasurable (hsucc.comp_aemeasurable hm) hE'm
    _ = (P.map (fun M i => rectangleBrownianInput (n := n') M i))
          ((fun (g : Fin (n + 2) → C(ℝ≥0, ℝ)) (i : Fin (n + 1)) => g i.succ) ⁻¹' E') :=
        (Measure.map_apply_of_aemeasurable hm (hsucc hE'm)).symm
    _ = ENNReal.ofReal ((rectangleBrownianInputLaw n' P).real
          ((fun (g : Fin (n + 2) → C(ℝ≥0, ℝ)) (i : Fin (n + 1)) => g i.succ) ⁻¹' E')) := by
        have : IsProbabilityMeasure (rectangleBrownianInputLaw n' P) :=
          @isProbabilityMeasure_rectangleBrownianInputLaw n' P hP hPB hPI
        rw [hlaw, ofReal_measureReal]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hEP

/-- Reversal of rows and time about `T`: `V_j(t) = W_{n-j}(T) - W_{n-j}(T - t)`. -/
@[expose] noncomputable def reversedRows {n : ℕ} (T : ℝ) (W : Fin (n + 1) → C(ℝ, ℝ)) :
    Fin (n + 1) → C(ℝ, ℝ) :=
  fun j => reversedIncrementPath T (W j.rev)

/-- Last passage from `z` to `T` is last passage of the reversed rows from `0` to `T - z`. -/
theorem lastPassage_eq_reversedRows {n : ℕ} (W : Fin (n + 1) → C(ℝ, ℝ)) {z T : ℝ}
    (hzT : z ≤ T) :
    lastPassage W ⟨(z, T), hzT⟩ =
      lastPassage (reversedRows T W) (horizontalInterval (T - z) (sub_nonneg.2 hzT)) := by
  rw [← lastPassage_reverse T W ⟨(z, T), hzT⟩]
  rw [← lastPassage_add_row_constants (RZ T W) (reversedRows T W) _ (fun j => W j.rev T)
    (fun j x => by
      simp only [reversedRows, reversedIncrementPath_apply, R_z_apply]
      ring)]
  congr 1
  exact Subtype.ext (by simp [reverseTimeInterval, horizontalInterval])

/-- **Reversed barrier** (memo §3.3, step 2): for a fixed end time `T`, the barrier holds for all
start times `z ≤ T` simultaneously, outside an event of probability at most `A e^{-c m^{3/2}}`. -/
theorem reversed_barrier :
    ∃ A c B : ℝ, 0 < A ∧ 0 < c ∧ 0 < B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
        (W : Fin (n + 1) → Ω → C(ℝ, ℝ)), (∀ i, IsTwoSidedBrownianReal (W i) μ) →
        iIndepFun W μ → ∀ m : ℝ, 0 ≤ m → ∀ T : ℝ,
        μ {ω | ∃ (z : ℝ) (hz : z ≤ T), lppBarrier ((n + 1 : ℕ) : ℝ) m B (T - z) <
          lastPassage (fun i => W i ω) ⟨(z, T), hz⟩} ≤
          ENNReal.ofReal (A * Real.exp (-c * m ^ ((3 : ℝ) / 2))) := by
  obtain ⟨A, c, B, hA, hc, hB, hfwd⟩ := forward_barrier
  refine ⟨A, c, B, hA, hc, hB, ?_⟩
  intro Ω _ μ _ n W hW hind m hm T
  let V : Fin (n + 1) → Ω → C(ℝ, ℝ) := fun j ω => reversedIncrementPath T (W j.rev ω)
  have hV : ∀ j, IsTwoSidedBrownianReal (V j) μ := fun j =>
    ((hW j.rev).reversed_increments T).1
  have hVi : iIndepFun V μ := by
    have h1 := (hind.precomp Fin.rev_injective).comp (fun _ => reversedIncrementPath T)
      (fun _ => (continuous_reversedIncrementPath T).measurable)
    exact h1
  refine le_trans (measure_mono ?_) (hfwd μ n V hV hVi m hm)
  rintro ω ⟨z, hz, hlt⟩
  refine ⟨T - z, sub_nonneg.2 hz, ?_⟩
  rw [lastPassage_eq_reversedRows _ hz] at hlt
  exact hlt

/-- The one-point tail of DOV Theorem 2.5 for any independent two-sided Brownian rows, without a
reference model. -/
theorem rows_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
        (W : Fin (n + 1) → Ω → C(ℝ, ℝ)), (∀ i, IsTwoSidedBrownianReal (W i) μ) →
        iIndepFun W μ → ∀ (T : ℝ≥0), 0 < T → ∀ m : ℝ, 0 ≤ m →
        μ.real {ω | m * (Real.sqrt (T : ℝ) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
          |lastPassage (fun i => W i ω) (horizontalInterval T T.val_nonneg) -
            2 * Real.sqrt ((n + 1 : ℝ) * (T : ℝ))|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_actual_rows_one_point_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω _ μ _ n W hW hi T hT m hm
  obtain ⟨P, hP, hB, hI⟩ := exists_barrier_reference_model (n + 1)
  exact @ht Ω _ μ _ n W hW hi P hP hB hI T hT m hm

end KPZIdentification.StationaryHorizon
