/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetTightnessInputs

/-! # Centered full Brownian melon passage in DOV §8 -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace PathLaws.DL

private theorem lastPassage_forward_rows {n : ℕ} (f : RowProfiles n)
    (a : TimeInterval) (ha : 0 ≤ a.val.1) :
    lastPassage f a = lastPassage (fun i =>
      (forwardIncrementHalfPath 0 (f i)).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩) a := by
  let g : RowProfiles n := fun i =>
    (forwardIncrementHalfPath 0 (f i)).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  let t : RowProfiles n := fun i => ⟨fun u => f i (a.val.1 + u) - f i a.val.1,
    ((f i).continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
  -- Translate both row systems to the same anchored increments.
  have hf := lastPassage_translate_rows f t a.val.1 a.val.2 a.property (fun i => f i a.val.1)
    (by intro i u _; rfl)
  have hg := lastPassage_translate_rows g t a.val.1 a.val.2 a.property (fun i => g i a.val.1)
    (by
      intro i u hu
      change f i (a.val.1 + u) - f i a.val.1 =
        forwardIncrementHalfPath 0 (f i) (Real.toNNReal (a.val.1 + u)) -
        forwardIncrementHalfPath 0 (f i) (Real.toNNReal a.val.1)
      simp only [forwardIncrementHalfPath_apply, zero_add,
        Real.coe_toNNReal _ (add_nonneg ha hu), Real.coe_toNNReal _ ha]
      ring)
  exact hf.trans hg.symm

/-- DOV §8 and `pitmanCanonicalAction_single_lastPassage`: the common-environment
melon and the original Brownian rows have the same sheet value on an ordered
interval with nonnegative start. -/
theorem sheetBrownianMelon_preliminaryAirySheet_eq (n : ℕ) (B : SheetBrownianEnvironment)
    (x y : ℝ) (hx : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x)
    (hxy : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y) :
    preliminaryAirySheet (sheetMelonRows (sheetBrownianMelon n B)) (x, y) =
      preliminaryAirySheet (sheetBrownianRows n B) (x, y) := by
  let a : TimeInterval := ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x,
    rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y), hxy⟩
  -- Restrict the original rows to forward increments, then preserve full passage.
  have hp : lastPassage (sheetBrownianRows n B) a =
      lastPassage (sheetMelonRows (sheetBrownianMelon n B)) a := by
    rw [lastPassage_forward_rows _ _ hx]
    unfold sheetMelonRows sheetBrownianMelon
    simpa only [sheetMelonRows, sheetBrownianMelon, Fin.rev_rev, ContinuousMap.comp,
      ContinuousMap.coe_mk, Function.comp_def] using
      pitmanCanonicalAction_single_lastPassage (n + 1 : ℕ)
        (fun i => forwardIncrementHalfPath 0 (sheetBrownianRows n B i.rev)) a hx
  -- Both sheets have exactly the same centering.
  rw [preliminaryAirySheet_apply _ x y hxy, preliminaryAirySheet_apply _ x y hxy]
  rw [← hp]

/-- The ordered preliminary sheet is the centered full passage H in DOV E:triangle2,
by `preliminaryAirySheet_apply`. -/
theorem preliminaryAirySheet_eq_centered_passage {n : ℕ} (f : RowProfiles n) (x y : ℝ)
    (hxy : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y) :
    let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    preliminaryAirySheet f (x, y) =
      (N : ℝ) ^ (1 / 6 : ℝ) * lastPassage f
        ⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), hxy⟩ -
        2 * (N : ℝ) ^ (2 / 3 : ℝ) - 2 * (y - x) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  intro N
  rw [preliminaryAirySheet_apply f x y hxy]
  have hN : 0 < (N : ℝ) := by positivity
  have h₁ : (N : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (N : ℝ) =
      (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    norm_num
  have h₂ : (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) =
      (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hN]
    norm_num
  unfold rescaledMelonScale
  change (N : ℝ) ^ (1 / 6 : ℝ) * (lastPassage f ⟨(airySheetPhysicalStart N x, rescaledMelonTime N
    y), hxy⟩ - 2 * Real.sqrt (N : ℝ) - 2 * (y - x) * (N : ℝ) ^ (1 / 6 : ℝ)) = _
  rw [← h₁, ← h₂]
  ring

/-- DOV T:top-bd and `preliminary_sheet_compact_point_tail`: the centered full
melon passage has uniform two-sided point tails on compact boxes, in the same
Brownian environment, including the boundary x = 0. -/
theorem brownian_melon_centered_passage_tail (b : ℝ) (hb : 0 ≤ b) :
    ∃ C₀ C₁ K c : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, 0 ≤ x → x ≤ b → |y| ≤ b →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ m : ℝ, 0 ≤ m →
      μ.real {ω | C₀ + C₁ * m <
        |preliminaryAirySheet (sheetMelonRows (sheetBrownianMelon n (fun i => B i ω))) (x,y)|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C₀, C₁, K, c, hC₀, hC₁, hK, hc, htail⟩ :=
    preliminary_sheet_compact_point_tail b hb
  refine ⟨C₀, C₁, K, c, hC₀, hC₁, hK, hc, ?_⟩
  -- The whole compact square eventually has ordered physical endpoints.
  have hguard := preliminaryAirySheet_guard_on_compact
    (Set.Icc (-b) b ×ˢ Set.Icc (-b) b) (isCompact_Icc.prod isCompact_Icc)
  filter_upwards [htail, hguard] with n hn hg
  intro x y hx hxb hy Ω _ μ _ B hB hind m hm
  have hxx : |x| ≤ b := abs_le.mpr ⟨by linarith, hxb⟩
  have hxy := hg (x,y) ⟨abs_le.mp hxx, abs_le.mp hy⟩
  have hstart : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x := by
    unfold airySheetPhysicalStart
    positivity
  -- The two exceedance events coincide pointwise in the common environment.
  have hevent : {ω | C₀ + C₁ * m <
      |preliminaryAirySheet (sheetMelonRows (sheetBrownianMelon n (fun i => B i ω))) (x,y)|} =
      {ω | C₀ + C₁ * m <
      |preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [sheetBrownianMelon_preliminaryAirySheet_eq n (fun i => B i ω) x y hstart hxy]
    rfl
  rw [hevent]
  exact hn x y hxx hy μ B hB hind m hm

end PathLaws.DL
