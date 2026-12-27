/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Evolution
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The squared signal-to-noise failure interval

Along the affine beam evolution, flux and total area each interpolate
linearly between any two steps. With positive total area, the squared
signal-to-noise failure criterion reduces to a convex quadratic inequality
along that interpolation. Its sublevel set is an interval of time steps.
-/

namespace LeanPool

namespace AgcBeamEvolution

public section

private theorem affine_step_weights {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k)
    (hik : i < k) :
    ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧ (j : Rat) = (1 - u) * (i : Rat) + u * (k : Rat) := by
  have hij' : (i : Rat) ≤ j := by exact_mod_cast hij
  have hjk' : (j : Rat) ≤ k := by exact_mod_cast hjk
  have hik' : (i : Rat) < k := by exact_mod_cast hik
  have hd : 0 < (k : Rat) - i := sub_pos.mpr hik'
  let u : Rat := ((j : Rat) - i) / ((k : Rat) - i)
  refine ⟨u, div_nonneg (sub_nonneg.mpr hij') (le_of_lt hd), ?_, ?_⟩
  · exact (div_le_iff₀ hd).2 (by linarith)
  · dsimp [u]
    field_simp [ne_of_gt hd]
    ring

/-- If the squared-SNR test fails at two steps of the specified evolution,
it fails at every intervening step. Positive total areas at the two
endpoints imply positivity throughout the window. -/
theorem snr_failure_between {sigma cut : Rat} (hSigma : sigma ≠ 0)
    (p : BeamParams) (s : BeamState) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k)
    (hAi : 0 < totalArea (evolve p s i)) (hAk : 0 < totalArea (evolve p s k))
    (hi : snrSq sigma (evolve p s i) < cut)
    (hk : snrSq sigma (evolve p s k) < cut) :
    snrSq sigma (evolve p s j) < cut := by
  by_cases he : i = k
  · have : j = i := by omega
    simpa only [this] using hi
  have hik : i < k := lt_of_le_of_ne (hij.trans hjk) he
  obtain ⟨u, hu, hu1, ht⟩ := affine_step_weights hij hjk hik
  have hArea : totalArea (evolve p s j) =
      (1 - u) * totalArea (evolve p s i) + u * totalArea (evolve p s k) := by
    simp only [evolve_totalArea]
    rw [ht]
    ring
  have hFlux : (evolve p s j).flux =
      (1 - u) * (evolve p s i).flux + u * (evolve p s k).flux := by
    simp only [evolve_flux]
    rw [ht]
    ring
  have hAreaPos : 0 < totalArea (evolve p s j) := by
    rw [hArea]
    by_cases hz : u = 0
    · simpa [hz] using hAi
    · have h1 := mul_nonneg (sub_nonneg.mpr hu1) (le_of_lt hAi)
      have h2 := mul_pos (lt_of_le_of_ne hu (Ne.symm hz)) hAk
      linarith
  have hn : 0 < sigma ^ 2 := by positivity
  simp only [snrSq, div_lt_iff₀ (mul_pos hn hAi),
    div_lt_iff₀ (mul_pos hn hAk), div_lt_iff₀ (mul_pos hn hAreaPos)] at hi hk ⊢
  rw [hFlux, hArea]
  have hJensen := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu1))
    (sq_nonneg ((evolve p s k).flux - (evolve p s i).flux))
  have hNonneg := mul_nonneg hu (sub_nonneg.mpr (le_of_lt hk))
  by_cases hzero : u = 1
  · simpa [hzero] using hk
  · have hStrict := mul_pos (sub_pos.mpr (lt_of_le_of_ne hu1 hzero)) (sub_pos.mpr hi)
    nlinarith only [hJensen, hNonneg, hStrict]

/-- With unit total area and noise, flux two passes the linear margin at
coefficient one and fails the squared-SNR cut at threshold five. -/
theorem margin_and_snr_disagree :
    let s : BeamState := ⟨1 / 2, 1 / 2, 2⟩
    0 ≤ margin 1 s ∧ snrSq 1 s < snrThreshold ^ 2 := by
  norm_num [margin, snrSq, totalArea, snrThreshold]

end

end AgcBeamEvolution

end LeanPool
