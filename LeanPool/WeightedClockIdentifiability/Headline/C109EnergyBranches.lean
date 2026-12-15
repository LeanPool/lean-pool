/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedEnergyPattern
public import LeanPool.WeightedClockIdentifiability.Headline.C109BranchGuards

/-! The literal positive all-length seed rejects every nontrivial path-only
branch. The anchor pivot is shown directly from the printed seed rates. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109IsolatedRates
open C109IsolatedKernel C109IsolatedStationary C109IsolatedEnergyPattern
open C109BranchGuards
open scoped BigOperators

namespace C109EnergyBranches

private theorem norm_current_ne_zero (n : ℕ) : current n a ≠ 0 := by
  apply div_ne_zero
  · rw [(current_values n).1]
    exact ne_of_lt (add_neg (chordCurrent_neg n) (pathCurrent_neg n))
  · unfold totalMass
    have hp : 0 ≤ ∑ i : Vertex n, hiddenMass n i :=
      Finset.sum_nonneg (fun i _ ↦ (mass_pos n i.val).le)
    positivity

private theorem tau_mean_lt (n : ℕ) : ((n : ℝ) + 2) * tau (n + 1) < tauTotal n := by
  have ht : StrictAnti tau :=
    pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hl : (∑ _ : Path n, tau (n + 1)) < ∑ i : Path n, tau i.val := by
    apply Finset.sum_lt_sum
    · intro i _
      exact ht.antitone (by have hi := i.isLt; omega)
    · exact ⟨0, Finset.mem_univ _, ht (by simp)⟩
  simpa [tauTotal, nsmul_eq_mul] using hl

private theorem K_top (n : ℕ) :
    K n 0 1 ≠ 0 ∧ K n 0 0 = tauTotal n * K n 0 1 := by
  have hu : IsUnit (kernelRows n * cycleColumns n).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (cycle_product_det_neg n))
  unfold K
  rw [Matrix.nonsing_inv_apply _ hu]
  change (↑hu.unit⁻¹ : ℝ) * (kernelRows n * cycleColumns n).adjugate 0 1 ≠ 0 ∧
    (↑hu.unit⁻¹ : ℝ) * (kernelRows n * cycleColumns n).adjugate 0 0 =
      tauTotal n * ((↑hu.unit⁻¹ : ℝ) * (kernelRows n * cycleColumns n).adjugate 0 1)
  have h01 : (kernelRows n * cycleColumns n).adjugate 0 1 = 1 := by
    rw [kernel_cycle_product, Matrix.adjugate_fin_two_of]
    norm_num
  have h00 : (kernelRows n * cycleColumns n).adjugate 0 0 = tauTotal n := by
    rw [kernel_cycle_product, Matrix.adjugate_fin_two_of]
    rfl
  rw [h01,h00,mul_one]
  exact ⟨Units.ne_zero _, mul_comm _ _⟩

/-- The printed rates force a nonzero true anchor pivot for every length. -/
theorem isolated_anchor_pivot (n : ℕ) : normalized n a b - normalized n a c ≠ 0 := by
  have hp := (isolated_projection n).2
  change 1 - transfer n = cycleColumns n * K n * kernelRows n at hp
  have ht : transfer n = 1 - cycleColumns n * K n * kernelRows n := by
    rw [← hp, sub_sub_cancel]
  have hab : transfer n a b = -(K n 0 0 + tau (n + 1) * K n 0 1) / returnB n := by
    rw [ht]
    simp [Matrix.mul_apply, Fin.sum_univ_two, cycleColumns, kernelRows, cycle]
    ring
  have hac : transfer n a c = K n 0 0 := by
    rw [ht]
    simp [Matrix.mul_apply, cycleColumns, kernelRows, cycle]
  intro hz
  change transfer n a b / (current n a * 1) -
    transfer n a c / (current n a * (-((n : ℝ) + 2))) = 0 at hz
  rw [hab, hac, (K_top n).2] at hz
  have hcur := norm_current_ne_zero n
  have hs : (n : ℝ) + 2 ≠ 0 := by positivity
  have ht₁ : returnB n ≠ 0 := ne_of_gt (returnB_pos n)
  have hm : (2 * tauTotal n - ((n : ℝ) + 2) * tau (n + 1)) * K n 0 1 = 0 := by
    unfold returnB at ht₁ hz
    field_simp [hcur, hs, ht₁] at hz
    linear_combination hz
  have hpos : 0 < tauTotal n := Finset.sum_pos (fun i _ ↦ tau_pos i.val) Finset.univ_nonempty
  have hdiff : 0 < 2 * tauTotal n - ((n : ℝ) + 2) * tau (n + 1) := by
    linarith only [tau_mean_lt n, hpos]
  exact (mul_ne_zero (ne_of_gt hdiff) (K_top n).1) hm

/-- A path-only orientation changes no pairs involving any anchor. -/
def PathOnly {n : ℕ} (q : Branch (Path n)) : Prop :=
  ∀ (i : Fin 3) e, q.flip (.inl i) e = false

/-- The literal all-length positive seed is a nonzero Gram witness for each
path-only branch with at least one flipped pair. -/
theorem isolated_path_branch_gram (n : ℕ) (q : Branch (Path n)) (hq : PathOnly q)
    (hflip : ∃ i j : Path n, q.flip (path i) (path j) = true) :
    let Y := oriented (normalized n) q
    let M := CXS61.SharedRankOneCycles.cycleStack Y cycle
    (Mᵀ * M).det ≠ 0 := by
  let swap : Path n → Path n → Prop := fun i j ↦ q.flip (path i) (path j) = true
  let _ : DecidableRel swap := fun _ _ ↦ inferInstanceAs (Decidable (_ = true))
  have hsym : ∀ ⦃i j⦄, swap i j → swap j i := by
    intro i j hij
    change q.flip (path j) (path i) = true
    rw [q.symm (path j) (path i)]
    exact hij
  have hirr (i : Path n) : ¬ swap i i := by simp [swap,q.diag]
  have hAB (i : Fin 3) e : oriented (normalized n) q (.inl i) e = normalized n (.inl i) e := by
    simp [oriented,hq i e]
  have hBA (i : Fin 3) e : oriented (normalized n) q e (.inl i) = normalized n e (.inl i) := by
    have h := q.symm e (.inl i)
    rw [hq i e] at h
    simp [oriented,h]
  obtain ⟨hA,hC,hP⟩ := normalized_path_pattern n
  have hrows (i j : Path n) : oriented (normalized n) q (path i) (path j) =
      pathValue n j + (if j = i then diagonal n i else 0) +
        C109OrientationEnergy.swapEntry swap (pathValue n) i j := by
    by_cases hij : q.flip (path i) (path j) = true
    · have hn : i ≠ j := fun h ↦ by subst j; simp [q.diag] at hij
      simp [oriented,hij,swap,C109OrientationEnergy.swapEntry,hP,hn,Ne.symm hn]
    · simp [oriented,hij,swap,C109OrientationEnergy.swapEntry,hP]
  let r := edgePotential n b / edgePotential n a
  have ha : edgePotential n a ≠ 0 := by
    change (n : ℝ) + 3 ≠ 0
    positivity
  have hr :
      (normalized n a b - normalized n a c) * r + normalized n a c - normalized n a a = 0 := by
    have he := normalized_equations n
    apply (mul_left_inj' ha).mp
    unfold r
    field_simp
    linear_combination he.anchorRow a - normalized n a c * he.anchorDiff
  have ht := isolated_energy_normalization n
  apply C109CycleGram.flipped_cycle_gram_ne_zero _ swap hsym hirr hflip
    (pathValue n) (diagonal n) (pathValue_injective n) (diagonal_pos n) r
    (kappa n) (gamma n) (kappa_ne_zero n) a
  · simpa [hAB] using isolated_anchor_pivot n
  · simpa [hAB] using hr
  · intro i
    simpa [hAB] using hA i
  · intro i
    simpa [hBA] using hC i
  · exact hrows
  · simpa [hAB,r] using ht.1
  · simpa [hAB,r] using ht.2.1

end C109EnergyBranches

end
