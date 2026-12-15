/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic

/-! Splitting the shell test and invariance under the sample swaps. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- x:split (pl:4951): `E_r = A_r ∩ B_r`. -/
theorem shellTest_eq_inter (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D h : ℝ)
    (o ō : Site) (r : ℕ) :
    shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r =
      innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r ∩
        outerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r := by
  ext z
  constructor
  · intro hz
    exact ⟨fun I hI _ => hz I hI, fun I hI _ => hz I hI⟩
  · rintro ⟨hi, ho⟩ I hI
    by_cases hHole : InHole (k ^ 19) h r I
    · exact hi I hI hHole
    · exact ho I hI hHole

/-- The interval tests are invariant under every swap `σ_l`, `l ∈ 𝒟`, `l ≤ r` (pl:4954): the swaps
are commuting involutions and `E(I, r)` quantifies over all subsets. -/
theorem regionSwap_mem_intervalTest_iff (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (o ō : Site) (I : ℤ × ℤ) {l r : ℕ} (hl : l ∈ markRadii h₀ k)
    (hlr : l ≤ r) (z : PairSample) :
    regionSwap (swapRegion μ t k D o l) (siteShift (k ^ 19) (respShift μ k t) o ō) z ∈
        intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r ↔
      z ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r := by
  exact regionSwap_mem_arrangementTest_iff _ _ _ _ _ hl hlr z

/-- `A_r` is invariant under `σ_l`, `l ∈ 𝒟`, `l ≤ r` (pl:4954). -/
theorem regionSwap_mem_innerTest_iff (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D h : ℝ) (o ō : Site) {l r : ℕ} (hl : l ∈ markRadii h₀ k)
    (hlr : l ≤ r) (z : PairSample) :
    regionSwap (swapRegion μ t k D o l) (siteShift (k ^ 19) (respShift μ k t) o ō) z ∈
        innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r ↔
      z ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r := by
  constructor
  · intro hz I hI hHole
    exact (regionSwap_mem_intervalTest_iff μ t k h₀ c₁ uStar ε Cε lam Z D o ō I hl hlr z).mp
      (hz I hI hHole)
  · intro hz I hI hHole
    exact (regionSwap_mem_intervalTest_iff μ t k h₀ c₁ uStar ε Cε lam Z D o ō I hl hlr z).mpr
      (hz I hI hHole)

/-- `P_r` is invariant under `σ_l`, `l ∈ 𝒟`, `l ≤ r` (every `s` in `P_r` is `≥ r`). -/
theorem regionSwap_mem_guardTest_iff (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (B : ℕ) (o ō : Site) {l r : ℕ} (hl : l ∈ markRadii h₀ k)
    (hlr : l ≤ r) (z : PairSample) :
    regionSwap (swapRegion μ t k D o l) (siteShift (k ^ 19) (respShift μ k t) o ō) z ∈
        guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r ↔
      z ∈ guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r := by
  have hle : r ≤ 2 ^ B * r := by
    simpa only [one_mul] using Nat.mul_le_mul_right r (Nat.one_le_pow B 2 (by decide))
  constructor
  · intro hz s hs hrs I hI
    exact (regionSwap_mem_intervalTest_iff μ t k h₀ c₁ uStar ε Cε lam Z D o ō I hl
      (hlr.trans (hle.trans hrs)) z).mp (hz s hs hrs I hI)
  · intro hz s hs hrs I hI
    exact (regionSwap_mem_intervalTest_iff μ t k h₀ c₁ uStar ε Cε lam Z D o ō I hl
      (hlr.trans (hle.trans hrs)) z).mpr (hz s hs hrs I hI)

/-- `σ_r` permutes the second indices of the four assignments, so it preserves `J_r` (pl:4992). -/
theorem regionSwap_mem_successTest_iff (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ)
    (pr : LayerProblem) (D h b : ℝ) (o ō : Site) (r : ℕ) (z : PairSample) :
    regionSwap (swapRegion μ t k D o r) (siteShift (k ^ 19) (respShift μ k t) o ō) z ∈
        successTest μ t k h₀ B₀ pr D h b o ō r ↔
      z ∈ successTest μ t k h₀ B₀ pr D h b o ō r := by
  unfold successTest swapRegion
  exact regionSwap_mem_matchJoint_iff _ _ _ _ _ _ _ _ _ _ _ z

end FPPCurvature
