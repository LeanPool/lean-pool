/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.CertificationChoice
public import LeanPool.BurnsideX.ART.Semicanonical.CertificationRebaseTerminal

/-! # Drop a uniformly marginal terminal at a closed common-prefix boundary

The complete first-row orientation and both terminal statuses are retained.
The matching rows and flat target boundary must be supplied by actual word
geometry; this finite deduction asserts no new matching or marginality fact.
-/

@[expose] public section

namespace ART

theorem exists_threshold_scan_prefix_after_marginal_terminal
    {α : Type*} [LinearOrder α] (cost otherCost : ℕ → Bool → Bool → Bool → α)
    (threshold : ℕ → α) (g : ℕ → Bool) (t : ℕ) (ht : 2 ≤ t)
    (hInitial : ∀ right,
      cost 1 (g 0) (g 1) right ≤ cost 1 (!(g 0)) (g 1) right ∧
        (cost 1 (g 0) (g 1) right = cost 1 (!(g 0)) (g 1) right → g 0 = false))
    (hRows : ∀ q, 1 ≤ q → q < t →
      cost q (g (q - 1)) (g q) (g (q + 1)) ≤ threshold q ∧
        threshold q < cost q (g (q - 1)) (g q) (!(g (q + 1))))
    (hProper : ∀ q, 1 ≤ q → q < t - 1 → ∀ l own right,
      otherCost q l own right = cost q l own right)
    (hBoundary : ∀ l own right,
      otherCost (t - 1) l own right = cost (t - 1) l own false)
    (hMarginal : ∀ l right,
      cost t l false right ≤ threshold t ∧ threshold t < cost t l true right) :
    ∃ g' : ℕ → Bool,
      (∀ q, q < t → g' q = g q) ∧
      (∀ q, t ≤ q → g' q = false) ∧
      (∀ right,
        otherCost 1 (g' 0) (g' 1) right ≤ otherCost 1 (!(g' 0)) (g' 1) right ∧
          (otherCost 1 (g' 0) (g' 1) right = otherCost 1 (!(g' 0)) (g' 1) right →
            g' 0 = false)) ∧
      (∀ q, 1 ≤ q → q < t - 1 →
        otherCost q (g' (q - 1)) (g' q) (g' (q + 1)) ≤ threshold q ∧
          threshold q < otherCost q (g' (q - 1)) (g' q) (!(g' (q + 1)))) ∧
      ∀ right,
        (otherCost (t - 1) (g' (t - 1 - 1)) (g' (t - 1)) right ≤ threshold (t - 1) ↔
          cost t (g (t - 1)) (g t) false ≤ threshold t) := by
  let g' := fun q => if q < t then g q else false
  have hKeep (q : ℕ) (hq : q < t) : g' q = g q := by simp only [g', hq, ↓reduceIte]
  have hAfter (q : ℕ) (hq : t ≤ q) : g' q = false := by simp only [g', show ¬q < t by omega,
      ↓reduceIte]
  have hFirst (l own right : Bool) :
      otherCost 1 l own right = cost 1 l own (if t = 2 then false else right) := by
    by_cases hTwo : t = 2
    · subst t
      simpa only [ite_true] using hBoundary l own right
    · simp only [hTwo, ↓reduceIte]
      exact hProper 1 (by omega) (by omega) l own right
  refine ⟨g', hKeep, hAfter, ?_, ?_, ?_⟩
  · intro right
    rw [hKeep 0 (by omega), hKeep 1 (by omega), hFirst, hFirst]
    exact hInitial _
  · intro q hq hqt
    rw [hKeep (q - 1) (by omega), hKeep q (by omega), hKeep (q + 1) (by omega),
      hProper q hq hqt, hProper q hq hqt]
    exact hRows q hq (by omega)
  · intro right
    rw [hKeep (t - 1 - 1) (by omega), hKeep (t - 1) (by omega), hBoundary]
    have hLastRow := hRows (t - 1) (by omega) (by omega)
    have hSucc : t - 1 + 1 = t := by omega
    rw [hSucc] at hLastRow
    exact (threshold_scan_outcome_before_marginal_terminal
      (fun own => cost t (g (t - 1)) own false)
      (fun bit => cost (t - 1) (g (t - 1 - 1)) (g (t - 1)) bit)
      (threshold t) (threshold (t - 1)) (g t) false
      (hMarginal _ false).1
      (by simpa only [Bool.not_false] using (hMarginal (g (t - 1)) false).2)
      hLastRow).symm

end ART
