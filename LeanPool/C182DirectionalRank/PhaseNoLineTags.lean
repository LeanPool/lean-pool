/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseNativeComparison
import all LeanPool.C182DirectionalRank.NativeTriadEnergy
public import LeanPool.C182DirectionalRank.C182FiniteTagTangentEnergy.ActualEnergy
import Mathlib.Tactic

/-! # Phase No Line Tags -/

@[expose] public section
noncomputable section

open C182TriadOp U22V
open scoped InnerProductSpace

namespace C182FiniteTag

private theorem pi_tag_independent_of_missing {I : Type*} [Finite I]
    (f : I → Fin 3) (hf : Function.Injective f)
    (miss : ∃ i, ∀ j, f j ≠ i) :
    LinearIndependent ℂ (fun i => unitPhaseTag (-1) (f i)) := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨i0, hi0⟩ := miss
  apply Fintype.linearIndependent_iff.mpr
  intro b h i
  let c : Fin 3 → ℂ := Function.extend f b 0
  have hc (j : I) : c (f j) = b j := hf.extend_apply _ _ _
  have hc_def (j : Fin 3) (hj : ¬ ∃ k, f k = j) : c j = 0 :=
    Function.extend_apply' _ _ _ hj
  have h0 : c i0 = 0 := hc_def i0 (by simpa only [not_exists] using hi0)
  have sum0 : (∑ j, c j • unitPhaseTag (-1) j) = 0 := by
    calc
      _ = ∑ j ∈ (Finset.univ : Finset I).image f, c j • unitPhaseTag (-1) j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hmiss : ¬ ∃ k, f k = j := by
          simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hj
        rw [hc_def j hmiss, zero_smul]
      _ = ∑ j : I, b j • unitPhaseTag (-1) (f j) := by
        rw [Finset.sum_image hf.injOn]
        simp only [hc]
      _ = 0 := h
  have ener0 : nativeTriadEnergy (-1) c = 0 := by
    have each (s : Fin 3) : ∑ j, unitPhaseTag (-1) j s * c j = 0 := by
      have e := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v s) sum0
      rw [Fin.sum_univ_three] at e ⊢
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_comm] using e
    simp only [nativeTriadEnergy, each, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_const_zero]
  rw [nativeTriadEnergy_expand] at ener0
  have h01 : Complex.normSq (c 0 + c 1) = 0 := by
    linarith only [ener0, Complex.normSq_nonneg (c 0 + c 1),
      Complex.normSq_nonneg (c 1 + c 2), Complex.normSq_nonneg ((-1:ℂ)*c 0 + c 2)]
  have h12 : Complex.normSq (c 1 + c 2) = 0 := by
    linarith only [ener0, Complex.normSq_nonneg (c 0 + c 1),
      Complex.normSq_nonneg (c 1 + c 2), Complex.normSq_nonneg ((-1:ℂ)*c 0 + c 2)]
  have hA := Complex.normSq_eq_zero.mp h01
  have hB := Complex.normSq_eq_zero.mp h12
  have allZero : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    fin_cases i0
    · change c 0 = 0 at h0
      exact ⟨h0, by linear_combination hA - h0, by linear_combination hB - hA + h0⟩
    · change c 1 = 0 at h0
      exact ⟨by linear_combination hA - h0, h0, by linear_combination hB - h0⟩
    · change c 2 = 0 at h0
      exact ⟨by linear_combination hA - hB + h0, by linear_combination hB - h0, h0⟩
  rw [← hc i]
  generalize hi : f i = j
  fin_cases j
  · exact allZero.1
  · exact allZero.2.1
  · exact allZero.2.2

/-- At the singular phase, every visible family on a line missing a probe
is independent. This concerns the literal tag vectors, not just a model Gram. -/
theorem no_transversal_pi_visible_independent {D : ℕ} (Ω : Fin 3 → Set (Site (D + 2)))
    (noHit : ∀ x nu : Site (D+2), ‖nu‖ = 1 → ¬ (∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i)) :
    ∀ x nu : Site (D+2), ‖nu‖ = 1 → LinearIndependent ℂ
      (fun i : actualLineVisible (Finset.univ : Finset (Fin 3)) Ω x nu =>
        unitPhaseTag (-1) i.val.val) := by
  classical
  intro x nu hnu
  let I := actualLineVisible (Finset.univ : Finset (Fin 3)) Ω x nu
  let f (i : I) : Fin 3 := i.val.val
  have hInj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (Subtype.ext h)
  have hMiss : ∃ i : Fin 3, ∀ j : I, f j ≠ i := by
    have hm := noHit x nu hnu
    push Not at hm
    obtain ⟨i, h⟩ := hm
    refine ⟨i, ?_⟩
    intro j hj
    have hj' : ∃ r : ℝ, x + r • nu ∈ Ω j.val.val := by
      simpa only [I, actualLineVisible, Finset.mem_filter, Finset.mem_univ,
          true_and] using j.property
    change j.val.val = i at hj
    rw [hj] at hj'
    obtain ⟨r, hr⟩ := hj'
    exact h r hr
  exact pi_tag_independent_of_missing f hInj hMiss

end C182FiniteTag
