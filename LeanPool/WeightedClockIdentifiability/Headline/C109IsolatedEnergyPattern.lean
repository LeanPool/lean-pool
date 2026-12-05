/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109CycleEnergyJoin
public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedKernel
public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedStationary

/-! The positive normalized path pattern is derived from the exact isolated
generator, including the stationary mass and backward normalization. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109IsolatedEnergyPattern

open C109CycleReduction C109IsolatedRates C109IsolatedIncidence
open C109IsolatedKernel C109IsolatedStationary

/-- Total unnormalized stationary mass, including the unit mass of the sensor. -/
noncomputable def totalMass (n : ℕ) : ℝ := 1 + ∑ i : Vertex n, hiddenMass n i

/-- Stationary channel current after normalizing the total stationary mass to one. -/
noncomputable def current (n : ℕ) (i : Control n) : ℝ := rawCurrent n i / totalMass n

/-- Controlled-channel transfer matrix formed using the inverse hidden block. -/
noncomputable def transfer (n : ℕ) : Matrix (Control n) (Control n) ℝ :=
  rateRows n * (incidence n * rateRows n)⁻¹ * incidence n

/-- Transfer entries scaled by the row current and column potential. -/
noncomputable def normalized (n : ℕ) : Matrix (Control n) (Control n) ℝ :=
  CXS61.SharedRankOneCycles.normalizedEntries (transfer n) (current n) (edgePotential n)

private theorem totalMass_pos (n : ℕ) : 0 < totalMass n := by
  have hm : 0 ≤ ∑ i : Vertex n, hiddenMass n i :=
    Finset.sum_nonneg (fun i _ ↦ (mass_pos n i.val).le)
  unfold totalMass
  linarith only [hm]

private theorem current_path (n : ℕ) (i : Path n) :
    current n (path i) = pathCurrent n / totalMass n := by
  rw [current, (current_values n).2.2.2]

private theorem path_signal_neg (n : ℕ) : pathCurrent n / totalMass n < 0 :=
  div_neg_of_neg_of_pos (pathCurrent_neg n) (totalMass_pos n)

theorem current_ne_zero (n : ℕ) (i : Control n) : current n i ≠ 0 := by
  obtain ⟨ha, hb, hc, hP⟩ := current_values n
  apply div_ne_zero _ (ne_of_gt (totalMass_pos n))
  rcases i with i | i
  · fin_cases i
    · change rawCurrent n a ≠ 0
      rw [ha]
      exact ne_of_lt (add_neg (chordCurrent_neg n) (pathCurrent_neg n))
    · change rawCurrent n b ≠ 0
      rw [hb]
      exact ne_of_gt (by linarith only [chordCurrent_neg n, pathCurrent_neg n])
    · change rawCurrent n c ≠ 0
      rw [hc]
      exact ne_of_lt (chordCurrent_neg n)
  · change rawCurrent n (path i) ≠ 0
    rw [hP]
    exact ne_of_lt (pathCurrent_neg n)

theorem potential_ne_zero (n : ℕ) (i : Control n) : edgePotential n i ≠ 0 := by
  rcases i with i | i
  · fin_cases i
    · change (n : ℝ) + 3 ≠ 0
      positivity
    · change (1 : ℝ) ≠ 0
      norm_num
    · change -((n : ℝ) + 2) ≠ 0
      exact neg_ne_zero.mpr (by positivity)
  · norm_num [edgePotential]

theorem normalized_equations (n : ℕ) : Equations (normalized n) (edgePotential n) := by
  apply physical_equations (incidence n) (rateRows n * (incidence n * rateRows n)⁻¹)
    (backward n) (transfer n) (current n) (edgePotential n) rfl (potential_incidence n).symm
    (current_ne_zero n) (potential_ne_zero n) (incidence_cycle_zero n)

/-- Inverse pairing matrix between the rate-kernel rows and the cycle columns. -/
noncomputable def K (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (kernelRows n * cycleColumns n)⁻¹

private theorem Astar_pos (n : ℕ) : 0 < Astar n := by
  unfold Astar
  positivity [returnA_pos n, returnB_pos n, chordForward_pos n]

private theorem K01_ne_zero (n : ℕ) : K n 0 1 ≠ 0 := by
  have hu : IsUnit (kernelRows n * cycleColumns n).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (cycle_product_det_neg n))
  unfold K
  rw [Matrix.nonsing_inv_apply _ hu]
  change (↑hu.unit⁻¹ : ℝ) * (kernelRows n * cycleColumns n).adjugate 0 1 ≠ 0
  apply mul_ne_zero (Units.ne_zero _)
  rw [kernel_cycle_product, Matrix.adjugate_fin_two_of]
  norm_num

private theorem K11_ne_zero (n : ℕ) : K n 1 1 ≠ 0 := by
  have hu : IsUnit (kernelRows n * cycleColumns n).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (cycle_product_det_neg n))
  unfold K
  rw [Matrix.nonsing_inv_apply _ hu]
  change (↑hu.unit⁻¹ : ℝ) * (kernelRows n * cycleColumns n).adjugate 1 1 ≠ 0
  apply mul_ne_zero (Units.ne_zero _)
  rw [kernel_cycle_product, Matrix.adjugate_fin_two_of]
  change -Astar n ≠ 0
  exact neg_ne_zero.mpr (ne_of_gt (Astar_pos n))

private theorem transfer_from_cycles (n : ℕ) :
    transfer n = 1 - cycleColumns n * K n * kernelRows n := by
  have hp := (isolated_projection n).2
  change 1 - transfer n = cycleColumns n * K n * kernelRows n at hp
  rw [← hp, sub_sub_cancel]

theorem transfer_path_path (n : ℕ) (i j : Path n) :
    transfer n (path i) (path j) = (if j = i then 1 else 0) - K n 1 1 * tau j.val := by
  rw [transfer_from_cycles]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cycleColumns, kernelRows, cycle,
    Matrix.one_apply, eq_comm]

theorem transfer_anchor_path (n : ℕ) (i : Path n) :
    transfer n a (path i) = K n 0 1 * tau i.val := by
  rw [transfer_from_cycles]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cycleColumns, kernelRows, cycle]

theorem transfer_path_chord (n : ℕ) (i : Path n) :
    transfer n (path i) c = -K n 1 0 := by
  rw [transfer_from_cycles]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cycleColumns, kernelRows, cycle]

/-- Column contribution to normalized path-to-path entries in the isolated seed. -/
noncomputable def pathValue (n : ℕ) (i : Path n) : ℝ :=
  (K n 1 1 / (pathCurrent n / totalMass n)) * tau i.val

/-- Diagonal correction to the normalized path-to-path entries. -/
noncomputable def diagonal (n : ℕ) (_ : Path n) : ℝ :=
  (- (pathCurrent n / totalMass n))⁻¹

/-- Proportionality factor between the anchor-to-path row and the path column values. -/
noncomputable def kappa (n : ℕ) : ℝ :=
  -(K n 0 1 * (pathCurrent n / totalMass n)) / (current n a * K n 1 1)

/-- Common normalized entry from each path row to the chord column. -/
noncomputable def gamma (n : ℕ) : ℝ :=
  -K n 1 0 / ((pathCurrent n / totalMass n) * edgePotential n c)

theorem pathValue_injective (n : ℕ) : Function.Injective (pathValue n) := by
  intro i j h
  apply Fin.ext
  apply tau_injective
  exact mul_left_cancel₀
    (div_ne_zero (K11_ne_zero n) (ne_of_lt (path_signal_neg n))) h

theorem diagonal_pos (n : ℕ) (i : Path n) : 0 < diagonal n i :=
  inv_pos.mpr (neg_pos.mpr (path_signal_neg n))

theorem kappa_ne_zero (n : ℕ) : kappa n ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (K01_ne_zero n) (ne_of_lt (path_signal_neg n))))
    (mul_ne_zero (current_ne_zero n a) (K11_ne_zero n))

/-- Exact (B8) for every length `n + 3`, using the physical normalized
transfer from the literal rates in (B16)–(B18). -/
theorem normalized_path_pattern (n : ℕ) :
    (∀ i, normalized n a (path i) = kappa n * pathValue n i) ∧
    (∀ i, normalized n (path i) c = gamma n) ∧
    ∀ i j, normalized n (path i) (path j) =
      pathValue n j + (if j = i then diagonal n i else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold normalized CXS61.SharedRankOneCycles.normalizedEntries kappa pathValue
    rw [transfer_anchor_path]
    change K n 0 1 * tau i.val / (current n a * -1) = _
    field_simp [K11_ne_zero n, current_ne_zero n a, ne_of_lt (pathCurrent_neg n),
      ne_of_gt (totalMass_pos n)]
  · intro i
    unfold normalized CXS61.SharedRankOneCycles.normalizedEntries gamma
    rw [transfer_path_chord, current_path]
  · intro i j
    unfold normalized CXS61.SharedRankOneCycles.normalizedEntries pathValue diagonal
    rw [transfer_path_path, current_path]
    change ((if j = i then 1 else 0) - K n 1 1 * tau j.val) /
      ((pathCurrent n / totalMass n) * -1) = _
    by_cases h : j = i <;> simp only [h, ite_true, ite_false] <;>
      field_simp [ne_of_lt (pathCurrent_neg n), ne_of_gt (totalMass_pos n)] <;> ring

/-- The all-length seed supplies the exact (B10) identities used by the
homogeneous energy argument. -/
theorem isolated_energy_normalization (n : ℕ) :
    let r := edgePotential n b / edgePotential n a
    let s := r - 1
    let L := normalized n a c * s / kappa n
    let c₀ := gamma n * s - L
    c₀ ≠ 0 ∧ c₀ * (∑ i, (diagonal n i)⁻¹) = s ∧
      c₀ * (∑ i, pathValue n i * (diagonal n i)⁻¹) = L := by
  have ha := potential_ne_zero n a
  have he := normalized_equations n
  let r := edgePotential n b / edgePotential n a
  have hscale : edgePotential n c = edgePotential n a * (r - 1) := by
    dsimp only [r]
    field_simp
    linear_combination -he.anchorDiff
  have hr : r ≠ 1 := by
    intro h
    rw [h, sub_self, mul_zero] at hscale
    exact potential_ne_zero n c hscale
  obtain ⟨hA, hC, hP⟩ := normalized_path_pattern n
  exact C109CycleEnergyJoin.energy_normalization he ha (pathValue n) (diagonal n)
    (diagonal_pos n) r (kappa n) (gamma n) (kappa_ne_zero n) hr hscale hA hC hP

end C109IsolatedEnergyPattern

end
