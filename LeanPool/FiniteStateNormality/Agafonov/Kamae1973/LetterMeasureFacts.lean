/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFillStatement
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Letter measures and Bernoulli product cylinders

This file records the atomic letter masses and finite-cylinder formula for the
independent random fill used in Kamae (1973), statement (4.9) and Lemmas 4.2–4.3,
pp. 142–147.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The Bernoulli product measure used to fill the unselected coordinates in
Kamae (1973), statement (4.9), pp. 142–147. -/
noncomputable abbrev randomFillMeasure {b : ℕ}
    (P : LetterDistribution b) : Measure (ℕ → Fin b) :=
  Measure.infinitePi fun _ : ℕ => letterMeasure P

/-- The atomic measure attached to a letter assigns its prescribed probability
to that singleton, as used in Kamae (1973), statement (4.9), pp. 142–147. -/
@[simp] theorem letterMeasure_singleton {b : ℕ}
    (P : LetterDistribution b) (a : Fin b) :
    letterMeasure P {a} = ENNReal.ofReal (P.prob a) := by
  classical
  simp [letterMeasure, Pi.single_apply, Finset.sum_ite_eq']

/-- The finite atomic letter measure has total mass one, as required for the
random fill in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem letterMeasure_univ {b : ℕ}
    (P : LetterDistribution b) :
    letterMeasure P Set.univ = 1 := by
  classical
  have hsum :
      (∑ a : Fin b, ENNReal.ofReal (P.prob a)) = 1 := by
    calc
      (∑ a : Fin b, ENNReal.ofReal (P.prob a)) =
          ENNReal.ofReal (∑ a : Fin b, P.prob a) := by
        symm
        exact ENNReal.ofReal_sum_of_nonneg (fun a _ => P.nonneg a)
      _ = 1 := by
        rw [P.sum_eq_one]
        simp
  simpa [letterMeasure] using hsum

/-- The one-coordinate letter measure is a probability measure, providing the
coordinate laws for the random fill in Kamae (1973), statement (4.9),
pp. 142–147. -/
noncomputable instance letterMeasure_isProbabilityMeasure
    {b : ℕ} (P : LetterDistribution b) :
    IsProbabilityMeasure (letterMeasure P) :=
  ⟨letterMeasure_univ P⟩

/-- A finite cylinder under the random-fill product measure has the product of
its prescribed one-letter masses. This is the finite independence calculation
in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem randomFillMeasure_cylinder {b : ℕ}
    (P : LetterDistribution b) (s : Finset ℕ)
    (a : ℕ → Fin b) :
    randomFillMeasure P {z | ∀ k ∈ s, z k = a k} =
      ∏ k ∈ s, ENNReal.ofReal (P.prob (a k)) := by
  classical
  have hcylinder :
      {z : ℕ → Fin b | ∀ k ∈ s, z k = a k} =
        Set.pi (s : Set ℕ) (fun k => {a k}) := by
    ext z
    simp
  calc
    randomFillMeasure P {z | ∀ k ∈ s, z k = a k} =
        Measure.infinitePi (fun _ : ℕ => letterMeasure P)
          (Set.pi (s : Set ℕ) (fun k => {a k})) := by
      rw [hcylinder]
    _ = ∏ k ∈ s, letterMeasure P {a k} := by
      exact Measure.infinitePi_pi
        (fun _ : ℕ => letterMeasure P)
        (by
          intro k _
          exact measurableSet_singleton (a k))
    _ = ∏ k ∈ s, ENNReal.ofReal (P.prob (a k)) := by
      simp only [letterMeasure_singleton]

end

end Kamae1973
end Agafonov
