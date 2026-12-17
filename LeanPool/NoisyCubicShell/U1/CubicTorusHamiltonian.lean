/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTorusSyndrome

/-! # Cubic Torus Hamiltonian -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Binary spin interpreted as a ±1 physical spin. -/
def groundPhysicalSign (a : F₂) : ℝ :=
  if a = 1 then -1 else 1

theorem groundPhysicalSign_add (a b : F₂) :
    groundPhysicalSign (a + b) = groundPhysicalSign a * groundPhysicalSign b :=
  by
  have hf : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  have he : (1 : F₂) + 1 = 0 := by decide
  rcases hf a with rfl | rfl <;> rcases hf b with rfl | rfl <;>
      simp only [groundPhysicalSign, zero_add, add_zero, he, zero_ne_one, ite_false,
        ite_true] <;>
    norm_num

/-- The physical Hamiltonian's two spin triples, evaluated directly on the finite torus. -/
def torusSpinHamiltonian (N : ℕ) [NeZero N] (J : ℝ) (q : TorusSpin N) : ℝ :=
  (-J) *
    ∑ t : TorusSite N,
      (groundPhysicalSign (q t) * groundPhysicalSign (q (t + torusProject N (1, 0, 0))) *
          groundPhysicalSign (q (t + torusProject N (0, 1, 0))) +
        groundPhysicalSign (q t) * groundPhysicalSign (q (t + torusProject N (1, 1, 0))) *
          groundPhysicalSign (q (t + torusProject N (0, 0, 1))))

/-- Exact excess energy above the all-satisfied weight: each violation costs 2J. -/
theorem torusSpinHamiltonian_eq_mass (N : ℕ) [NeZero N] (J : ℝ) (q : TorusSpin N) :
    torusSpinHamiltonian N J q =
      -2 * J * (Fintype.card (TorusSite N) : ℝ) +
        2 * J * (torusSyndromeMass N (torusSyndrome N q) : ℝ) :=
  by
  classical
  have hsign (b : F₂) : groundPhysicalSign b = (1 : ℝ) - 2 * (if b = 1 then 1 else 0) := by
    by_cases he : b = 1 <;> norm_num [groundPhysicalSign, he]
  have hs (v : TorusSpin N) :
    (∑ t : TorusSite N, groundPhysicalSign (v t)) =
      (Fintype.card (TorusSite N) : ℝ) - 2 * ((univ.filter (fun t => v t = 1)).card : ℝ) :=
    by
    simp_rw [hsign, sum_sub_distrib, ← mul_sum]
    congr 2
    · simp
    · rw [← sum_filter]
      simp
  simp only [torusSpinHamiltonian, ← groundPhysicalSign_add, ← groundPhysicalSign_add,
    sum_add_distrib]
  change
    -J *
        ((∑ t, groundPhysicalSign ((torusSyndrome N q).1 t)) +
          (∑ t, groundPhysicalSign ((torusSyndrome N q).2 t))) =
      _
  rw [hs, hs]
  simp only [torusSyndromeMass, Nat.cast_add]
  ring

/-- Gibbs mass of one finite spin configuration, using the original Hamiltonian. -/
def torusGibbsMass (N : ℕ) [NeZero N] (J β : ℝ) (q : TorusSpin N) : ℝ :=
  Real.exp (-β * torusSpinHamiltonian N J q) /
    (∑ c : TorusSpin N, Real.exp (-β * torusSpinHamiltonian N J c))

theorem torusBoltzmann_eq_weight (N : ℕ) [NeZero N] (J β : ℝ) (q : TorusSpin N) :
    Real.exp (-β * torusSpinHamiltonian N J q) =
      Real.exp (2 * β * J * (Fintype.card (TorusSite N) : ℝ)) *
        torusSpinWeight N (Real.exp (-2 * β * J)) q :=
  by
  rw [torusSpinHamiltonian_eq_mass]
  rw [show
      -β *
          (-2 * J * (Fintype.card (TorusSite N) : ℝ) +
            2 * J * (torusSyndromeMass N (torusSyndrome N q) : ℝ)) =
        (2 * β * J * (Fintype.card (TorusSite N) : ℝ)) +
          (torusSyndromeMass N (torusSyndrome N q) : ℝ) * (-2 * β * J)
      by ring]
  rw [Real.exp_add, Real.exp_nat_mul]
  rfl

/-- The original finite Gibbs law is exactly the syndrome-weight law with activity
exp(-2βJ). Together with syndrome_weight_normalized this gives the product law;
no claim on the locality of a choice of filling is made. -/
theorem torusGibbsMass_eq_normalized_weight (N : ℕ) [NeZero N] (J β : ℝ) (q : TorusSpin N) :
    torusGibbsMass N J β q =
      torusSpinWeight N (Real.exp (-2 * β * J)) q /
        (∑ c : TorusSpin N, torusSpinWeight N (Real.exp (-2 * β * J)) c) :=
  by
  classical
  let u := Real.exp (-2 * β * J)
  let C := Real.exp (2 * β * J * (Fintype.card (TorusSite N) : ℝ))
  have hnum (c : TorusSpin N) :
    Real.exp (-β * torusSpinHamiltonian N J c) = C * torusSpinWeight N u c :=
    torusBoltzmann_eq_weight N J β c
  have hden :
    (∑ c : TorusSpin N, Real.exp (-β * torusSpinHamiltonian N J c)) =
      C * (∑ c : TorusSpin N, torusSpinWeight N u c) :=
    by
    rw [mul_sum]
    exact sum_congr rfl (fun c _ => hnum c)
  unfold torusGibbsMass
  rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

end
end U1.Chi
