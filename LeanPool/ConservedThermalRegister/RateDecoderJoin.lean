/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.RateMarginCore
public import LeanPool.ConservedThermalRegister.EntropyDecoder

/-! # Rate Decoder Join -/

@[expose] public section

namespace C200.Physical
open Finset U3 Filter
open scoped Topology
noncomputable section

/-- The true half-period on the next native cyclic charge is twice the old one. -/
theorem doubleLift_half (d : ℕ) : doubleLift (d + 1) (((2 : ℤ) ^ d : ℤ) : G (d + 1)) =
    (((2 : ℤ) ^ (d + 1) : ℤ) : G (d + 2)) := by
  rw [doubleLift_int]; exact congrArg (fun z : ℤ => (z : G (d + 2))) (by rw [pow_succ]; ring)

/-- Actual half-translate separation of the two physical lifts at depth d+1. -/
def levelSeparation (p : (d : ℕ) → G d → ℝ) (d : ℕ) : ℝ :=
  variation (p (d + 1)) (fun x => p (d + 1) (x + ((2 : ℤ) ^ d : ℤ)))

/-- Appending the genuine raw digit makes the discrimination margins decrease in depth. -/
theorem separation_antitone (p : (d : ℕ) → G d → ℝ)
    (r : (d : ℕ) → G (d + 1) → ℝ) (hr : ∀ d x, 0 ≤ r d x) (rn : ∀ d, ∑ x, r d x = 1)
    (app : ∀ d, p (d + 1) = appendLaw (doubleLift d) (p d) (r d)) : Antitone (levelSeparation p)
      := by
  apply antitone_nat_of_succ_le
  intro d
  unfold levelSeparation
  rw [app (d + 1), ←doubleLift_half]
  apply append_variation _ _ _ _ (hr _) (rn _)

/-- A normalized law on the singleton depth-zero register has exactly zero entropy in bits. -/
theorem entropy_at_zero (p : G 0 → ℝ) (pn : ∑ x, p x = 1) : Hfin p = 0 := by
  let _ : Subsingleton (G 0) := by simp only [G, pow_zero]; infer_instance
  have uq : (univ : Finset (G 0)) = {0} := by ext x; simp [Subsingleton.elim x 0]
  rw [uq, sum_singleton] at pn
  simp [Hfin, uq, pn, bitTerm]

/-- The spatial Shannon entropy rate supplies the full ideal origin-decoding estimate
on every true native group when the same families are consistent under actual first-site
deletion and independent last-site append. No levelwise TV or increment bound is assumed. -/
theorem native_origin_upper_of_rate (p : (d : ℕ) → G d → ℝ)
    (hp : ∀ d x, 0 ≤ p d x) (pn : ∀ d, ∑ x, p d x = 1)
    (r : (d : ℕ) → G (d + 1) → ℝ) (hr : ∀ d x, 0 ≤ r d x) (rn : ∀ d, ∑ x, r d x = 1)
    (proj : ∀ d, pushLaw (p (d + 1)) (nativeDrop d) = p d)
    (app : ∀ d, p (d + 1) = appendLaw (doubleLift d) (p d) (r d))
    {C : ℝ} (hC : 0 ≤ C) (lim : Tendsto (fun n : ℕ => Hfin (p n) / n) atTop (𝓝 (1 - C)))
    (K d : ℕ) : experiment K (p d) (fun g y => chargeLoss g (originDecoder K d (p d) y)) ≤
      d * (Real.sqrt (1 - C ^ 2) ^ K / 2) := by
  have pos (j) : 0 ≤ levelSeparation p j := by
    unfold levelSeparation variation; positivity
  have step (j) := bitIncrement_le_TV j (p (j + 1)) (hp _) (pn _)
  have hs (j) : C ≤ levelSeparation p j :=
    rate_margin (fun i => Hfin (p i)) _ C (entropy_at_zero _ (pn 0)) lim
      (separation_antitone p r hr rn app) pos (fun i => by
        simpa only [proj, levelSeparation] using step i) j
  apply native_origin_upper _ _ _ (hp _) (pn _) hC
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨hs d, by simpa only [proj] using ih⟩

end
end C200.Physical
