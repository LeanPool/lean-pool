/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLogTimeIncrementTail
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicCellTail

/-! Measurable dyadic log-time cells, Brownian tail route Step 6. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The Brownian bulk dyadic log-time cell event is measurable and has a uniform
three-halves tail (Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_log_time_dyadic_cell_event_tail :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∀ (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val))
        [IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
        ∀ (u m : ℝ), 0 ≤ m →
        let N : ℝ := n.val
        let δ := N ^ (-(1 : ℝ) / 3)
        let F := fun s (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
          (Real.exp (-(u + δ * s) / 2) *
            shortExitBulkValue n 0 (Real.toNNReal (Real.exp (u + δ * s))) zero_le g -
              2 * Real.sqrt N)
        MeasurableSet (⋃ (k : ℕ) (j : Fin (2 ^ k)),
          {g | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
            |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) g - F ((j.val : ℝ) / 2 ^ k) g|}) ∧
        (rectangleBrownianInputLaw n P).real (⋃ (k : ℕ) (j : Fin (2 ^ k)),
          {g | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
            |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) g - F ((j.val : ℝ) / 2 ^ k) g|}) ≤
          A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
  classical
  -- Choose the absolute increment and chaining constants before the model parameters.
  obtain ⟨K, c, hK, hc, hinc⟩ := brownian_bulk_log_time_increment_tail
  obtain ⟨A, b, hA, hb, hcell⟩ := PathLaws.dyadicCellEvent_tail K c hK hc
  refine ⟨A, b, hA, hb, ?_⟩
  intro n P _ hB hind u m hm
  dsimp only
  let N : ℝ := n.val
  let δ : ℝ := N ^ (-(1 : ℝ) / 3)
  let F := fun s (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
    (Real.exp (-(u + δ * s) / 2) *
      shortExitBulkValue n 0 (Real.toNNReal (Real.exp (u + δ * s))) zero_le g -
        2 * Real.sqrt N)
  let : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  -- Normalize the characteristic cell length and its dyadic endpoints.
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcancel : N ^ ((1 : ℝ) / 3) * δ = 1 := by
    dsimp [δ]; rw [← Real.rpow_add hN]; norm_num
  have hend (k : ℕ) (j : Fin (2 ^ k)) :
      u + δ * (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) =
        (u + δ * ((j.val : ℝ) / 2 ^ k)) + δ / 2 ^ k := by
    push_cast
    ring
  have hsqrt (k : ℕ) : Real.sqrt (1 / (2 : ℝ) ^ k) =
      (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) (by positivity)]
    rw [Real.one_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  -- Apply the pointwise measurability and increment tail at each adjacent pair.
  apply hcell (rectangleBrownianInputLaw n P) F m hm
  · intro k j r hr
    have h := measurableSet_brownian_log_time_increment n
      (u + δ * ((j.val : ℝ) / 2 ^ k)) (δ / 2 ^ k) r
    simpa only [F, N, ← hend k j] using h
  · intro k j r hr
    have hd0 : 0 ≤ δ / (2 : ℝ) ^ k := by positivity
    have hdle : δ / (2 : ℝ) ^ k ≤ δ := by
      exact div_le_self hδ.le (one_le_pow₀ (by norm_num))
    have h := hinc n P hB hind (u + δ * ((j.val : ℝ) / 2 ^ k))
      (δ / 2 ^ k) r hd0 hdle hr
    have hscale : N ^ ((1 : ℝ) / 3) * (δ / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
      rw [← mul_div_assoc, hcancel]
    rw [show (n.val : ℝ) ^ ((1 : ℝ) / 3) * (δ / (2 : ℝ) ^ k) =
      1 / (2 : ℝ) ^ k from hscale, hsqrt k] at h
    simpa only [F, N, ← hend k j] using h

end PathLaws.DL
end
