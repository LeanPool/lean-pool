/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonEntranceLaw

/-! # Airy sheet brownian marginals -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

/-- The actual two-sided rows give the padded finite melon law, by
`hasLaw_sheetBrownianEnsemble_valid`, `forward_wiener_rows_map_eq_brownianRowLaw`,
and the measurable literal zero-padding map (DOV §8). -/
theorem sheetBrownianEnsemble_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hind : iIndepFun B P) :
    P.map (fun ω => sheetBrownianEnsemble n (fun i => B i ω)) =
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0) := by
  -- Reversal and negative integer labels select distinct two-sided rows.
  let W : Fin (n + 1) → Ω → C(ℝ, ℝ) := fun i => B (-(i.rev.val : ℤ))
  have hinj : Function.Injective (fun i : Fin (n + 1) => -(i.rev.val : ℤ)) := by
    intro i j hij
    have hv : i.rev.val = j.rev.val := by exact_mod_cast (neg_injective hij)
    have hr : i.rev = j.rev := Fin.ext hv
    simpa using congrArg Fin.rev hr
  have hi : iIndepFun W P := hind.precomp hinj
  have hw : ∀ i, IsTwoSidedBrownianReal (W i) P := fun i => hB _
  -- Their forward increments have the accepted independent Wiener product law.
  have hlaw := forward_wiener_rows_map_eq_brownianRowLaw P W hw hi
  let X := fun ω i => forwardIncrementHalfPath 0 (W i ω)
  have hXm : AEMeasurable X P := AEMeasurable.of_eval fun i =>
    brownian_continuousPath_aemeasurable P _
      ((isBrownianReal_increment_half_families hw 0).1 i)
  -- Project the accepted row law to recover each standard Wiener marginal.
  have hXlaw : ∀ i : Fin (n + 1), HasLaw (fun ω => X ω i)
      (standardWienerPathLaw : Measure NonnegativePath) P := by
    intro i
    refine ⟨hXm.eval i, ?_⟩
    calc
      P.map (fun ω => X ω i) = (P.map X).map (fun f => f i) :=
        (AEMeasurable.map_map_of_aemeasurable
          (measurable_pi_apply i).aemeasurable hXm).symm
      _ = (brownianRowLaw (n + 1) : Measure (Fin (n + 1) → NonnegativePath)).map
          (fun f => f i) := congrArg (fun μ : Measure (Fin (n + 1) → NonnegativePath) =>
            μ.map (fun f => f i)) hlaw
      _ = standardWienerPathLaw := by
        simp [brownianRowLaw, Measure.pi_map_eval]
  -- Independence passes through the forward half-path map on the selected rows.
  have hindX : iIndepFun (fun i ω => X ω i) P :=
    iIndepFun_forwardIncrementHalfPath hi 0
  -- The checked finite-law adapter gives the valid rescaled rows on this same environment.
  have hvalid := hasLaw_sheetBrownianEnsemble_valid P n
    (fun ω i => B i ω) (by
      intro i
      simpa [X, W, sheetBrownianRows] using hXlaw i) (by
      simpa [X, W, sheetBrownianRows] using hindX)
  -- Extend those valid rows by the literal zero-padding map.
  let S : (Fin (n + 1) → C(ℝ, ℝ)) → LineEnsemble := fun L i =>
    if h : i < n + 1 then L ⟨i, h⟩ else 0
  have hS : Measurable S := by
    apply Measurable.of_eval
    intro i
    by_cases h : i < n + 1
    · simp only [S, dite_eq_left h]
      exact measurable_pi_apply (⟨i, h⟩ : Fin (n + 1))
    · simp only [S, dite_eq_right h, measurable_const]
  have hpad : (fun ω => sheetBrownianEnsemble n (fun j => B j ω)) =
      fun ω => S (fun i => sheetBrownianEnsemble n (fun j => B j ω) i.val) := by
    funext ω i
    by_cases h : i < n + 1
    · have hle : i ≤ n := by omega
      simp [S, sheetBrownianEnsemble, h, hle]
    · have hn : ¬ i ≤ n := by omega
      simp [S, sheetBrownianEnsemble, h, hn]
  rw [hpad]
  exact ((hasLaw_map hS.aemeasurable).comp hvalid).map_eq

/-- The physical time guard holds eventually at each real point, by
`rescaledMelonTime_guard_on_window` (DOV T:airy-line). -/
theorem sheetBrownian_time_guard (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y := by
  filter_upwards [rescaledMelonTime_guard_on_window |y|] with n hn
  exact hn y le_rfl

/-- The zero row of the finite sheet is the top rescaled melon row, by
`pitman_greene_endpoint_sum` and `singleton_family_lastPassage` (DOV §8). -/
theorem sheetBrownianJointReadout_zero_row (n : ℕ) (B : SheetBrownianEnvironment)
    (y : ℝ) (hy : 0 ≤ rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y) :
    (sheetBrownianJointReadout n B).1 (0, y) =
      (sheetBrownianJointReadout n B).2.1 0 y := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let T : ℝ≥0 := ⟨rescaledMelonTime N y, hy⟩
  let f := sheetBrownianRows n B
  let g : Fin (n + 1) → NonnegativePath := fun i => forwardIncrementHalfPath 0 (f i.rev)
  let F : RowProfiles n := fun j => ⟨fun s => g j.rev (Real.toNNReal s),
    (g j.rev).continuous.comp continuous_real_toNNReal⟩
  have hz : ∀ i, g i 0 = 0 := by
    intro i
    simp [g, forwardIncrementHalfPath_apply]
  -- Row offsets do not affect passage from zero.
  have hp : lastPassage f ⟨(0, (T : ℝ)), T.coe_nonneg⟩ =
      lastPassage F ⟨(0, (T : ℝ)), T.coe_nonneg⟩ := by
    have h := lastPassage_translate_rows f F 0 (T : ℝ) T.coe_nonneg
      (fun i => f i 0) (by
        intro i x hx
        simp [F, g, forwardIncrementHalfPath_apply, max_eq_left hx])
    simpa using h
  -- The singleton family is ordinary passage, and Greene gives the first endpoint.
  obtain ⟨hfamily, hsingle⟩ := singleton_family_lastPassage 0 F
    ⟨(0, (T : ℝ)), T.coe_nonneg⟩
  have hg := pitman_greene_endpoint_sum n 1 (by omega) 0 T g hz
  have hend : lastPassage f ⟨(0, (T : ℝ)), T.coe_nonneg⟩ =
      pitmanCanonicalAction g ⟨0, Nat.succ_pos n⟩ T := by
    rw [hp, ← hsingle]
    change disjointFamilyLastPassage F (fun _ : Fin 1 => ⟨(0, (T : ℝ)), T.coe_nonneg⟩) hfamily
      = _ at hg
    simpa only [Fin.sum_univ_one, Fin.val_zero] using hg
  -- The two readouts use the same centering.
  have hstart : airySheetPhysicalStart N 0 = 0 := by simp [airySheetPhysicalStart]
  have horder : airySheetPhysicalStart N 0 ≤ rescaledMelonTime N y := by simpa [hstart] using hy
  change preliminaryAirySheet f (0, y) = sheetBrownianEnsemble n B 0 y
  rw [preliminaryAirySheet_apply f 0 y horder]
  rw [show sheetBrownianEnsemble n B 0 = rescaledBrownianMelonRow N
      (pitmanCanonicalAction g ⟨0, Nat.succ_pos n⟩) by
        simp [sheetBrownianEnsemble, sheetBrownianMelon, g, f, N]]
  rw [rescaledBrownianMelonRow_apply_of_nonneg N _ y hy]
  change rescaledMelonScale N * (lastPassage f
    ⟨(airySheetPhysicalStart N 0, rescaledMelonTime N y), horder⟩ - _ - _) = _
  simp only [hstart, sub_zero]
  change rescaledMelonScale N * (lastPassage f ⟨(0, (T : ℝ)), T.coe_nonneg⟩ -
    2 * Real.sqrt (N : ℝ) - 2 * y * rescaledMelonScale N) = _
  rw [hend]

end PathLaws.DL
