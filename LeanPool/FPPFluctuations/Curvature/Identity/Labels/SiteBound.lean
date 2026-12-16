/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import Mathlib.Tactic.Ring

/-! The deterministic bound on the total site contribution at a fixed cut. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem labels_siteCell_index {d : ℕ} {a b z : ℤ}
    (ha : z ∈ siteCell d a) (hb : z ∈ siteCell d b) : a = b := by
  simp only [siteCell, Finset.mem_Ico, add_mul, one_mul] at ha hb
  have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  rcases lt_trichotomy a b with h | h | h
  · have hm := mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) hd
    rw [add_mul, one_mul] at hm
    omega
  · exact h
  · have hm := mul_le_mul_of_nonneg_right (show b + 1 ≤ a by omega) hd
    rw [add_mul, one_mul] at hm
    omega

private theorem labels_sum_le_of_unique_nonzero (S : Finset ℤ) (f : ℤ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ j ∈ S, f j ≤ M)
    (huniq : ∀ j ∈ S, ∀ j' ∈ S, f j ≠ 0 → f j' ≠ 0 → j = j') :
    ∑ j ∈ S, f j ≤ M := by
  classical
  by_cases h : ∃ j ∈ S, f j ≠ 0
  · obtain ⟨j, hj, hj0⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact hbound j hj
    · exact fun j' hj' hne => not_not.mp fun hj'0 => hne (huniq j' hj' j hj hj'0 hj0)
  · have hz : ∀ j ∈ S, f j = 0 := fun j hj => not_not.mp fun hj0 => h ⟨j, hj, hj0⟩
    rw [Finset.sum_eq_zero hz]
    exact hM

private theorem labels_siteXabs_sum_le (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (i : ℕ) (S : Finset ℤ) :
    ∑ j ∈ S, siteXabs μ t L d n pr bL ω (i, j) ≤ 4 * bL ^ 2 / d := by
  classical
  let f (j : ℤ) (v : ℝ) := |siteR μ t L d n pr bL ω (i, j) v|
  let T := S.filter fun j => IntervalIntegrable (f j) volume (-bL) bL
  have hb : -bL ≤ bL := by linarith
  have hint (j : ℤ) (hj : j ∈ T) : IntervalIntegrable (f j) volume (-bL) bL :=
    (Finset.mem_filter.mp hj).2
  have hpoint (v : ℝ) : ∑ j ∈ T, f j v ≤ 2 * bL := by
    let b := levelGap μ t L pr (primaryField ω) + v
    have hok (j : ℤ) (h : f j v ≠ 0) : ContribOK μ t L d n pr bL ω (i, j) b := by
      by_contra hn
      apply h
      change |siteR μ t L d n pr bL ω (i, j) v| = 0
      rw [siteR]
      change |if ContribOK μ t L d n pr bL ω (i, j) b then dStar μ t L d n pr ω i b
        else 0| = 0
      rw [ite_eq_right hn, abs_zero]
    apply labels_sum_le_of_unique_nonzero T _ _ (by positivity)
    · intro j _
      by_cases hj : f j v = 0
      · rw [hj]
        positivity
      have hh := hok j hj
      obtain ⟨r, rp, rm, _, hp, hm, hrp, hrm⟩ := hh.2
      change |siteR μ t L d n pr bL ω (i, j) v| ≤ 2 * bL
      rw [siteR, ite_eq_left hh, dStar, hp, hm, EReal.toReal_coe, EReal.toReal_coe]
      have htri := abs_sub_le rp r rm
      rw [abs_sub_comm r rm] at htri
      linarith only [htri, hrp, hrm]
    · intro j _ j' _ hj hj'
      obtain ⟨z, hz, heq, _⟩ := (hok j hj).1
      obtain ⟨z', hz', heq', _⟩ := (hok j' hj').1
      have hzz' : z = z' := by
        exact_mod_cast EReal.coe_eq_coe_iff.mp (heq.symm.trans heq')
      exact labels_siteCell_index hz (hzz' ▸ hz')
  have hsum : ∑ j ∈ S, (∫ v in (-bL)..bL, f j v) =
      ∫ v in (-bL)..bL, ∑ j ∈ T, f j v := by
    rw [intervalIntegral.integral_finsetSum hint]
    symm
    apply Finset.sum_subset (fun j hj => (Finset.mem_filter.mp hj).1)
    intro j hj hjT
    exact intervalIntegral.integral_undef (fun h => hjT (Finset.mem_filter.mpr ⟨hj, h⟩))
  have hInt : IntervalIntegrable (fun v => ∑ j ∈ T, f j v) volume (-bL) bL := by
    convert IntervalIntegrable.sum T hint using 1
    funext v
    rw [Finset.sum_apply]
  have hi := intervalIntegral.integral_mono_on hb hInt
    (intervalIntegrable_const (c := 2 * bL)) (fun v _ => hpoint v)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  change ∑ j ∈ S, (d : ℝ)⁻¹ * (∫ v in (-bL)..bL, f j v) ≤ _
  rw [← Finset.mul_sum, hsum, div_eq_mul_inv, mul_comm (4 * bL ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (bL - -bL) * (2 * bL) := hi
    _ = _ := by ring

/-- **i:det** (pl:3473–3475): at most one cutoff per lag and one selected `A` height per cut. -/
theorem sum_siteLambda_le (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ)
    (hbL : 0 ≤ bL) (ω : RSample)
    (huniq : ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W) (i : ℕ) (S : Finset ℤ) :
    ∑ j ∈ S, siteLambda μ t L d n pr bL ω (i, j) ≤ 1 + 4 * bL ^ 2 / d := by
  classical
  obtain ⟨W, _, hW⟩ := huniq
  have hY : ∑ j ∈ S, siteY μ t L d pr ω (i, j) ≤ 1 := by
    apply labels_sum_le_of_unique_nonzero S _ _ zero_le_one
    · intro j _
      unfold siteY
      split <;> norm_num
    · intro j _ j' _ hj hj'
      unfold siteY at hj hj'
      split at hj
      · rename_i h
        obtain ⟨WA, WB, hA, hB, hcuts, hnext, hmem⟩ := h
        split at hj'
        · rename_i h'
          obtain ⟨WA', WB', hA', hB', hcuts', hnext', hmem'⟩ := h'
          rw [hW WA hA] at hmem
          rw [hW WA' hA'] at hmem'
          exact labels_siteCell_index hmem hmem'
        · contradiction
      · contradiction
  simp only [siteLambda, Finset.sum_add_distrib]
  rw [add_comm (1 : ℝ)]
  exact add_le_add (labels_siteXabs_sum_le μ t L d n pr bL hbL ω i S) hY

end FPPCurvature
