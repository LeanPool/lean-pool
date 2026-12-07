/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenSliding
public import LeanPool.FiniteStateNormality.Agafonov.WeightedProduct

/-! Finite Bernoulli concentration supplies the lower observable in Niven's argument. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators
namespace LetterDistribution
variable {b : ℕ}

/-- Every finite probability vector supplies the simultaneous phase approximation.
The argument permits zero-probability letters and words. -/
theorem phaseApproximation (α : LetterDistribution b) (w : List (Fin b))
    (hw : 0 < w.length) : WeightedPhaseApproximation α w := by
  classical
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hnR : 0 < (n : ℝ) := lt_trans (one_div_pos.mpr hε) hn
  have hnN : 0 < n := by exact_mod_cast hnR
  have hεn : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hkR : 0 < (w.length : ℝ) := by exact_mod_cast hw
  let t := n ^ 2 * w.length + (w.length - 1)
  let q : ℝ := (n : ℝ) ^ 2 * α.wordMass w
  let F : List (Fin b) → ℝ := fun u =>
    q - ∑ s : Fin w.length, |(finiteResidueCount w u s : ℝ) - q|
  have ht : w.length ≤ t := by
    dsimp [t]
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have := Nat.mul_le_mul_right w.length hn2
    omega
  refine ⟨t, ht, F, ?_, ?_⟩
  · intro u _ s hs
    have habs : |(finiteResidueCount w u s : ℝ) - q| ≤
        ∑ r : Fin w.length, |(finiteResidueCount w u r : ℝ) - q| := by
      simpa using Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin w.length)))
        (f := fun r : Fin w.length => |(finiteResidueCount w u r : ℝ) - q|)
        (fun r _ => abs_nonneg _) (Finset.mem_univ (⟨s, hs⟩ : Fin w.length))
    have hneg := neg_abs_le ((finiteResidueCount w u s : ℝ) - q)
    dsimp [F]
    linarith
  · have hdev (s : Fin w.length) :
        ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) *
          |(finiteResidueCount w (List.ofFn u) s : ℝ) - q| ≤ (n : ℝ) := by
      dsimp only [t, q]
      convert α.phase_abs_deviation_le w (n ^ 2) s s.isLt using 1 <;>
        simp only [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)]
    have hsumdev :
        (∑ s : Fin w.length, ∑ u : Fin t → Fin b,
          α.wordMass (List.ofFn u) *
            |(finiteResidueCount w (List.ofFn u) s : ℝ) - q|) ≤
          (w.length : ℝ) * n := by
      calc
        _ ≤ ∑ _s : Fin w.length, (n : ℝ) :=
          Finset.sum_le_sum fun s _ => hdev s
        _ = _ := by simp
    have hEeq :
        (∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * F (List.ofFn u)) =
          q - ∑ s : Fin w.length, ∑ u : Fin t → Fin b,
            α.wordMass (List.ofFn u) *
              |(finiteResidueCount w (List.ofFn u) s : ℝ) - q| := by
      calc
        _ = (∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * q) -
            ∑ u : Fin t → Fin b, ∑ s : Fin w.length,
              α.wordMass (List.ofFn u) *
                |(finiteResidueCount w (List.ofFn u) s : ℝ) - q| := by
          simp only [F, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = _ := by
          rw [← Finset.sum_mul, α.sum_wordMass t, one_mul, Finset.sum_comm]
    have hE : q - (w.length : ℝ) * n ≤
        ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * F (List.ofFn u) := by
      rw [hEeq]
      linarith
    have hden : t - (w.length - 1) = n ^ 2 * w.length := by
      simp [t]
    rw [hden, Nat.cast_mul, Nat.cast_pow]
    apply (lt_div_iff₀ (mul_pos (sq_pos_of_pos hnR) hkR)).mpr
    apply lt_of_lt_of_le _ hE
    dsimp [q]
    have hmain : (w.length : ℝ) * n < ε * ((n : ℝ) ^ 2 * w.length) := by
      have hh := mul_lt_mul_of_pos_right hεn (mul_pos hnR hkR)
      nlinarith
    have hcancel : (α.wordMass w / (w.length : ℝ)) *
        ((n : ℝ) ^ 2 * w.length) = (n : ℝ) ^ 2 * α.wordMass w := by
      field_simp
    rw [sub_mul, hcancel]
    linarith

end LetterDistribution
end Agafonov
