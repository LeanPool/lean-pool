/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187LaplaceUniqueness

/-! Real positive-time comparison at any common half-line of discounts. -/

@[expose] public section

open MeasureTheory Set

namespace C187.PassB

/-- Two continuous positive-time scalar evolutions agree when their
integrable Laplace transforms agree at all sufficiently large discounts. -/
theorem eqOn_positive_time_of_laplace {A B : ℝ → ℝ} {q : ℝ}
    (hA : ContinuousOn A (Ioi 0)) (hB : ContinuousOn B (Ioi 0))
    (h : ∀ d ≥ q,
      IntegrableOn (fun t => Real.exp (-d * t) * A t) (Ioi 0) ∧
      IntegrableOn (fun t => Real.exp (-d * t) * B t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * A t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * B t) :
    EqOn A B (Ioi 0) := by
  let weight (d t : ℝ) := Real.exp (-d * t)
  have hlin (d t : ℝ) : weight d t * (A - B) t = weight d t * A t - weight d t * B t := by
    change weight d t * (A t - B t) = _
    rw [mul_sub]
  have hInt : IntegrableOn (fun t => weight q t * (A - B) t) (Ioi 0) :=
    ((h q le_rfl).1.sub (h q le_rfl).2.1).congr (ae_of_all _ fun t => (hlin q t).symm)
  have hzero (n : ℕ) : (∫ t in Ioi (0 : ℝ), weight (q + n) t * (A - B) t) = 0 := by
    let d := q + (n : ℝ)
    obtain ⟨ha, hb, he⟩ := h d (le_add_of_nonneg_right (Nat.cast_nonneg n))
    calc
      _ = (∫ t in Ioi (0 : ℝ), weight d t * A t) - ∫ t in Ioi (0 : ℝ), weight d t * B t := by
        rw [← integral_sub ha hb]
        exact integral_congr_ae (ae_of_all _ (hlin d))
      _ = 0 := sub_eq_zero.mpr he
  intro t ht
  have hz := laplace_unique_on_positive_time (hA.sub hB) hInt hzero ht
  exact sub_eq_zero.mp hz

end C187.PassB
