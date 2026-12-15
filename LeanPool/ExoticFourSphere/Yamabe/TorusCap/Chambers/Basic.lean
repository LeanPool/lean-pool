/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.TorusWeights

/-!
# Arithmetic of the lifted alcove

Corners are cut with an axial reference connection specified by logarithms in turns.
For bookkeeping during transport of degrees, we use actual logarithms throughout,
not classes modulo the integral lattice. We can arrange the entire computation in the
single compact alcove below.

On each closed chamber the positive spectral test has a continuous extension to the
walls; at a wall point this uses the resonant matter subspace selected by
`Chamber.plus` and Borel condition selected by `upper`.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

/-- The alcove subset of `TorusAngles`. -/
def alcove : Set TorusAngles :=
  {t | (∀ i : Fin 3, t i.castSucc ∈ Set.Icc 0 (1/2)) ∧ t 3 ∈ Set.Icc (-1) 1}

/-- The strict alcove subset of `TorusAngles`. -/
def strictAlcove : Set TorusAngles :=
  {t | (∀ i : Fin 3, t i.castSucc ∈ Set.Ioo 0 (1/2)) ∧ t 3 ∈ Set.Ioo (-1) 1}

/-- Abbreviation for `Weight → ℤ`. -/
abbrev Floors := Weight → ℤ

/-- The open cell subset of `TorusAngles`. -/
def openCell (f : Floors) : Set TorusAngles :=
  {t | t ∈ strictAlcove ∧ ∀ w : Weight, w.eval t ∈ Set.Ioo (f w : ℝ) ((f w : ℝ) + 1)}

/-- Data for chamber consisting of `floor`, `inhabited_cell`. -/
structure Chamber where
  /-- Floor of `Chamber`, of type `Floors`. -/
  floor : Floors
  inhabited_cell : (openCell floor).Nonempty

/-- The cell subset of `TorusAngles`. -/
def Chamber.cell (c : Chamber) : Set TorusAngles :=
  {t | t ∈ alcove ∧ ∀ w : Weight, w.eval t ∈ Set.Icc (c.floor w : ℝ) ((c.floor w : ℝ) + 1)}

/-- The value of `Finset.univ.filter (fun w => w.eval t = (c.floor w : ℝ))`. -/
def Chamber.plus (c : Chamber) (t : TorusAngles) : Finset Weight :=
  Finset.univ.filter (fun w => w.eval t = (c.floor w : ℝ))

/-- Sign of the chosen resonant root direction, for axes with 2tᵢ integral.
True means raising (root +2); false means lowering. -/
def upper (t : TorusAngles) (i : Fin 3) : Bool := decide (t i.castSucc = 0)

/-- Finite set of distinguished references in the arithmetic protocol. Includes
both sets of filling labels and all wall comparisons. Transfer *within* each
closed chamber also uses references not in this grid. -/
def grid : Set TorusAngles :=
  {t | t ∈ alcove ∧ ∀ i, ∃ n : ℤ, 12 * t i = n}

end Yamabe.TorusCap.Chambers

end

end

end ExoticFourSphere
