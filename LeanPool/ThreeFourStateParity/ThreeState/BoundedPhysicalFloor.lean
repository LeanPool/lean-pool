/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPhysicalData

/-! # C153 Theorem 5, bounded S branch only -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace C153.BoundedPhysical
open C153.ThreeStateC1 C153.PMFFourierRecursion C153.PhysicalTimeK

/-- Exact original three-state C.1 bounded-rate branch. For every fixed
cap B on the printed S=d₀+d₁+d₂ and every fixed negative parity margin r,
there is a uniform strictly positive full-circle sample defect witness.
The constant can depend on B: no unbounded-rate assertion is made. -/
theorem boundedS_sample_floor (B r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : PhysicalThree, diagonalTotal m ≤ B →
      (m.endpoint (-1) 1).re ≤ -r →
      ∃ z : ℂ, ‖z‖ = 1 ∧ ε ≤ sampleDefect m z := by
  classical
  by_contra hfloor
  have bad (d : ℝ) (hd : 0 < d) :
      ∃ m : PhysicalThree, diagonalTotal m ≤ B ∧ (m.endpoint (-1) 1).re ≤ -r ∧
        ∀ z : ℂ, ‖z‖ = 1 → sampleDefect m z < d := by
    by_contra hn
    apply hfloor
    refine ⟨d, hd, fun m hS hp => ?_⟩
    by_contra hm
    apply hn
    refine ⟨m, hS, hp, fun z hz => lt_of_not_ge ?_⟩
    intro hle
    exact hm ⟨z, hz, hle⟩
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have epos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose m hS hpar hsmall using (fun n => bad (e n) (epos n))
  obtain ⟨M, φ, hφ, _, hM⟩ := physical_boundedSequence_subsequence B m hS
  have hpM : (M.endpoint (-1) 1).re ≤ -r :=
    le_of_tendsto' ((Complex.continuous_re.tendsto _).comp (hM (-1) 1))
      (fun k => hpar (φ k))
  apply physical_zero_defect_negative_parity_impossible M (hpM.trans_lt (neg_lt_zero.mpr hr))
  intro z hz
  have hl₂ := ((hM z 2).sub ((hM z 1).pow 2)).norm
  have hl₃ := ((hM z 3).sub ((hM z 1).pow 3)).norm
  have hl : Tendsto (fun k => sampleDefect (m (φ k)) z) atTop (𝓝 (sampleDefect M z)) :=
    hl₂.max hl₃
  have hEt : Tendsto (fun k => e (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  exact le_antisymm (le_of_tendsto_of_tendsto' hl hEt (fun k => (hsmall (φ k) z hz).le))
    ((norm_nonneg _).trans (le_max_left _ _))

/-- Same floor stated using literal physical integer-displacement Fourier
laws of all three actual samples, rather than an auxiliary envelope. -/
theorem boundedS_actual_Fourier_floor (B r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : PhysicalThree, diagonalTotal m ≤ B →
      (pmfFourier (physicalTimeLaw m 1) (-1)).re ≤ -r →
      ∃ z : ℂ, ‖z‖ = 1 ∧
        ε ≤ max
          ‖pmfFourier (physicalTimeLaw m 2) z - (pmfFourier (physicalTimeLaw m 1) z) ^ 2‖
          ‖pmfFourier (physicalTimeLaw m 3) z - (pmfFourier (physicalTimeLaw m 1) z) ^ 3‖ := by
  obtain ⟨ε, hε, h⟩ := boundedS_sample_floor B r hr
  refine ⟨ε, hε, fun m hS hp => ?_⟩
  rw [physicalTimeLaw_fourier m 1 (-1) (by norm_num)] at hp
  obtain ⟨z, hz, hd⟩ := h m hS hp
  exact ⟨z, hz, by rwa [← sampleDefect_eq_actual_fourier m hz]⟩

end C153.BoundedPhysical
