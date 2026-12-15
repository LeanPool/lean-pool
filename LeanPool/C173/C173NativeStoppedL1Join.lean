/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedL1
public import LeanPool.C173.C173NativeGridSecondMoment

/-! Join to the separately replayed second moment for the actual native grid. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace C173.Call21

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- Fixed-radius convergence and unit mass for the actual stopped native
density, using the checked native finite-grid moment rather than a
supplied uniform-moment assumption in the public endpoint. -/
theorem native_stopped_L1 [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {a u R τ : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hu : 0 ≤ u) (hR : 0 < R) (hτ : 0 < τ)
    (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ k, StrictMono (t k)) (h0 : ∀ k, t k 0 = 0)
    (hend : ∀ k, (t k (n k) : ℝ) = τ) (hδ : ∀ k, 0 ≤ δ k)
    (hm : ∀ k j, j < n k → (t k (j + 1) : ℝ) - t k j ≤ δ k)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    let f := fun k w ↦ (gridDensity path u R τ (t k) (n k) w).toReal
    let r := nativeStoppedWeight path u R τ
    MemLp r 2 P ∧ (∀ k, Integrable (f k) P) ∧
      Tendsto (fun k ↦ ∫ w, |f k w - r w| ∂P) atTop (𝓝 0) ∧
      (∫ w, r w ∂P) = 1 ∧ P.withDensity (fun w ↦ ENNReal.ofReal (r w)) univ = 1 := by
  exact native_stopped_L1_and_mass path ha hT hu hR hτ hco ht h0 hend hδ hm hlim
    ENNReal.ofReal_lt_top (fun k ↦
      native_grid_second_moment path ha hT hu hR hco (ht k) (h0 k) (n k) (hend k).le)

end C173.Call21
