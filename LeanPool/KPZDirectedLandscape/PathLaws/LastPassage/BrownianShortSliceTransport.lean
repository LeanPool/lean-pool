/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortSliceScaling

/-! # Brownian short slice transport -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The finite-row center contributes exactly the correction `N ^ (-1/3)`
in the simultaneous short-slice tail. This transports
`brownian_short_slice_scaled_tail`; provenance: `runs/DL-PUBLIC-SLICE-447/spec.md`,
`E:ln-1`, and `L:tail-lpp`. -/
theorem brownian_short_slice_finite_center_tail :
    ∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (n k : ℕ+) (r : ℝ), 0 < r →
        (k.val : ℝ) = (n.val : ℝ) * r + 1 →
        ∀ (P : Measure (StationaryOCY.LastPassageModel k.val))
          [IsProbabilityMeasure P],
          (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
          iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P →
          ∀ a : ℝ, 0 ≤ a →
          let N : ℝ := n.val
          let K : ℝ := k.val
          let ρ := K / N
          let M := K ^ ((1 : ℝ) / 3)
          let E := {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
            N ^ (-(1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) * (C + a) <
              N ^ ((1 : ℝ) / 6) *
                (shortExitBulkValue k 0 t zero_le g - Real.sqrt N * (r + (t : ℝ)))}
          MeasurableSet E ∧ (rectangleBrownianInputLaw k P).real E ≤
            A * Real.exp (-c * min (a ^ ((3 : ℝ) / 2))
              (M ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4))) := by
  obtain ⟨A, c, C, hA, hc, hC, ht⟩ := brownian_short_slice_scaled_tail
  refine ⟨A, c, C, hA, hc, hC, ?_⟩
  intro n k r hr hk P _ hB hind a ha
  dsimp only
  let N : ℝ := n.val
  let K : ℝ := k.val
  let ρ : ℝ := K / N
  -- Positive row counts determine the dilation and its exact ratio.
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hK : 0 < K := by dsimp [K]; exact_mod_cast k.pos
  have hρ : 0 < ρ := div_pos hK hN
  have hKN : K = N * ρ := by dsimp [ρ]; field_simp
  have hρr : ρ = r + 1 / N := by dsimp [ρ, K, N] at *; rw [hk]; field_simp
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hsK : Real.sqrt K = Real.sqrt N * Real.sqrt ρ := by
    rw [hKN, Real.sqrt_mul hN.le]
  -- Convert the scaled fluctuation and finite-row centering corrections.
  have hscale : N ^ ((1 : ℝ) / 6) * Real.sqrt ρ * K ^ (-(1 : ℝ) / 6) =
      ρ ^ ((1 : ℝ) / 3) := by
    rw [hKN, Real.mul_rpow hN.le hρ.le, Real.sqrt_eq_rpow]
    rw [show N ^ ((1 : ℝ) / 6) * ρ ^ ((1 : ℝ) / 2) * (N ^ (-(1 : ℝ) / 6) * ρ ^ (-(1 : ℝ) / 6))
      = (N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6)) * (ρ ^ ((1 : ℝ) / 2) * ρ ^ (-(1 : ℝ) / 6)) by ring]
    rw [← Real.rpow_add hN, ← Real.rpow_add hρ]
    norm_num
  have hcorrection : N ^ ((1 : ℝ) / 6) / Real.sqrt N = N ^ (-(1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN]
    norm_num
  have htail := ht k P hB hind (Real.sqrt ρ) a hs ha
  dsimp only at htail
  -- The two strict simultaneous events agree pointwise in time.
  have hevent : {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      N ^ (-(1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) * (C + a) <
        N ^ ((1 : ℝ) / 6) * (shortExitBulkValue k 0 t zero_le g -
          Real.sqrt N * (r + (t : ℝ)))} =
      {g : Fin (k.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
        C + a < K ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue k 0 t zero_le g / Real.sqrt ρ -
            Real.sqrt K * (1 + (t : ℝ) / (Real.sqrt ρ) ^ 2))} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    apply exists_congr
    intro t
    have hp : 0 < N ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hN _
    have hkp : 0 < K ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hK _
    have hfactor : ρ ^ ((1 : ℝ) / 3) =
        N ^ ((1 : ℝ) / 6) * Real.sqrt ρ / K ^ ((1 : ℝ) / 6) := by
      rw [← hscale, show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hK.le]
      ring
    have hsq : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt hρ.le
    have hcenter : Real.sqrt N * ρ = Real.sqrt N * r + 1 / Real.sqrt N := by
      rw [hρr]
      field_simp [hs.ne', hkp.ne', hρ.ne', hsN.ne']
      nlinarith [Real.sq_sqrt hN.le]
    have hid : N ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue k 0 t zero_le g - Real.sqrt N * (r + (t : ℝ))) -
        N ^ (-(1 : ℝ) / 3) =
        ρ ^ ((1 : ℝ) / 3) * (K ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue k 0 t zero_le g / Real.sqrt ρ -
            Real.sqrt K * (1 + (t : ℝ) / (Real.sqrt ρ) ^ 2))) := by
      rw [hfactor, ← hcorrection, hsq, hsK]
      field_simp [hs.ne', hkp.ne', hρ.ne', hsN.ne']
      rw [hsq]
      field_simp [hsN.ne'] at hcenter
      nlinarith [congrArg (fun x : ℝ => x * ρ) hcenter]
    have hf : 0 < ρ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hρ _
    have hh : (ρ ^ ((1 : ℝ) / 3) * (C + a) <
        ρ ^ ((1 : ℝ) / 3) * (K ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue k 0 t zero_le g / Real.sqrt ρ -
            Real.sqrt K * (1 + (t : ℝ) / (Real.sqrt ρ) ^ 2)))) ↔
        (C + a < K ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue k 0 t zero_le g / Real.sqrt ρ -
            Real.sqrt K * (1 + (t : ℝ) / (Real.sqrt ρ) ^ 2))) :=
      mul_lt_mul_iff_right₀ hf
    rw [← hid] at hh
    constructor
    · intro h; exact hh.mp (by linarith)
    · intro h; have h' := hh.mpr h; linarith
  -- Transport measurability and the probability without changing the event.
  change MeasurableSet _ ∧ _ at htail
  rw [hevent]
  exact htail

end PathLaws.DL
end
