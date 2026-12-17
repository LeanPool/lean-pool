/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GlobalPhysical

/-! # The variational gap in the manuscript's own physical generator order -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Jump
open scoped ENNReal NNReal
/-- The complete physical generator bank in the spatial order of the paper, with arbitrary
normalized attempt frequencies bounded below by w₀. Only model inputs occur as hypotheses. -/
theorem physical_gap {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (w : PMF (PhysicalLabels d m)) (w₀ : ℝ≥0∞) (lower : ∀ i, w₀ ≤ w i)
    (f : (Fin (lengthSum (design d m)) → ℤ) → ℝ) :
    (rate (5 * (1 + d / m)) T w₀ : ℝ≥0∞) * spread (gibbsProduct u T) f ≤
      jumpEnergy (gibbsProduct u T) (nativeK u T w (physicalCol d m)) f :=
  by
  classical
  obtain ⟨e, eq⟩ := bank_exact hm hd
  let ν : PMF (Bank d m) := ⟨fun j => w (e.symm j), e.symm.hasSum_iff.mpr w.hasSum_coe_one⟩
  have h : proposal ν (bankCol d m) = proposal w (physicalCol d m) :=
    by
    apply PMF.ext; intro v
    simp only [proposal, PMF.bind_apply]
    rw [← e.tsum_eq (fun j => ν j * (pair (bankCol d m j) v))]
    apply tsum_congr; intro i
    change w (e.symm (e i)) * _ = _
    simp [eq]
  have g := global_gap hm hd u hT ν (crossingCol _) w₀ (fun i => lower (e.symm (.inl i))) f
  change
    _ ≤
      jumpEnergy (gibbsProduct u T) (row (gibbsProduct u T) (proposal ν (bankCol d m))) f at g
  rwa [h] at g
end C200.Physical.Patch.Array
