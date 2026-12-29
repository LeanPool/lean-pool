/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVComponentRigidityWindow

/-! # DV rigidity window union bound -/

@[expose] public section
open MeasureTheory Set
open PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
namespace PathLaws.DL

/-- DV Proposition 5.9, equation (49): split off strict confinement failure and
sum the exact half-block events over the ranks and endpoint clocks. -/
theorem component_rigidity_window_union_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ℓ m k : ℕ} {δ b : ℝ}
    (a : Ω → Vertex k ℓ → Vertex k ℓ → Bool)
    (x : ∀ ω, LegalFiber δ (a ω))
    (clock : Fin (ℓ + 1) → ℝ) (physical : Ω → LineEnsemble)
    (centered : Ω → (r : Fin (ℓ + 1)) → AiryIntervalSource (clock r))
    (hread : ∀ ω (q : Fin k) r, (x ω).val q r = physical ω q.val (clock r))
    (hcenter : ∀ ω r (j : ℕ),
      (centered ω r).val j (clock r) = physical ω j (clock r) + (clock r) ^ 2)
    (hm : 6 ≤ m) (hb : 0 ≤ b) :
    let κ : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
    let A (i : ℕ) := κ * (i : ℝ) ^ ((2 : ℝ) / 3) +
      b * (i : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)
    let L (i j : ℕ) := κ * m * (i : ℝ) ^ (-(1 : ℝ) / 3) +
      2 * b * (j : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)
    μ.real {ω | ∃ v : Vertex k ℓ, m ≤ (componentRows (a ω) v).card} ≤
      μ.real {ω | ∀ (q : Fin k) (r : Fin (ℓ + 1)),
        |(x ω).val q r + (clock r) ^ 2 +
          κ * ((q.val + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)| <
          b * ((q.val + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)}ᶜ +
      ∑ q : {q : Fin k // m ≤ q.val + 1}, ∑ r : Fin (ℓ + 1),
        let i := q.val.val + 1
        let j := i - m + 1
        μ.real {ω | m ≤ 2 * coordinateJammed
          (intervalConfiguration (clock r) (-A i) (-A i + L i j)
            (le_add_of_nonneg_right (by
              have hlog := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k))
              dsimp [L, κ, i, j]
              positivity)) (centered ω r)).2.val δ} := by
  classical
  intro κ A L
  -- The accepted event inclusion reduces the component event to confinement failure
  -- or one of the centered interval-count events.
  calc
    _ ≤ μ.real (_ ∪ ⋃ (q : {q : Fin k // m ≤ q.val + 1}) (r : Fin (ℓ + 1)),
        {ω | m ≤ 2 * coordinateJammed
          (intervalConfiguration (clock r) (-A (q.val.val + 1))
            (-A (q.val.val + 1) + L (q.val.val + 1) (q.val.val + 1 - m + 1))
            (le_add_of_nonneg_right (by
              have hlog := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k))
              dsimp [L, κ]
              positivity)) (centered ω r)).2.val δ}) :=
      measureReal_mono (component_event_subset_rigidity_windows a x clock physical centered
        hread hcenter hm hb) (by finiteness)
    _ ≤ _ := by
      -- Bound the union first, then sum over ranks and endpoint clocks.
      refine (measureReal_union_le _ _).trans ?_
      apply add_le_add
      · rfl
      · refine (measureReal_iUnion_fintype_le _).trans ?_
        apply Finset.sum_le_sum
        intro q hq
        exact measureReal_iUnion_fintype_le _

end PathLaws.DL
