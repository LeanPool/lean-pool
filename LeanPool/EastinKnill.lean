/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.Logical
public import LeanPool.EastinKnill.Blocks

-- Modified by Lean Pool contributors for this port.

/-!
# The Eastin–Knill theorem for transversal quantum gates

Source: arxiv:0811.4262, doi:10.1103/PhysRevLett.102.110502, url:https://github.com/zblore/eastin-knill-lean/tree/bbdd876e794a6137ae2fdcc35cf4d88a15dd346a
Authors: Zayn Blore
Status: verified
Main declarations: `EastinKnill.isLogical_iff`, `EastinKnill.finitely_many_logical_gates`,
  `EastinKnill.eastin_knill`, `EastinKnill.eastin_knill_transversal`
Tags: quantum-information, quantum-error-correction, unitary-groups
MSC: 81P73, 81P68
-/

@[expose] public section

open Matrix

namespace EastinKnill

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- A transversal gate commutes with the code projector exactly when it maps the code into
itself, `P U P = U P`, which is Eastin and Knill's definition of a logical gate. -/
theorem isLogical_iff {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (hP : IsCodeProjector P)
    (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    IsLogical P g ↔ P * transversal g * P = transversal g * P := by
  exact isLogical_iff_aux hP g

/-- **Finitely many logical transversal gates, up to phase.** For a code that detects every
error on a single site, there is a finite set `S` of logical transversal gates such that every
logical transversal gate acts on the code as some gate of `S` times a scalar. -/
theorem finitely_many_logical_gates (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ)
    (hP : IsCodeProjector P) (hdet : DetectsSingleSiteErrors P) :
    ∃ S : Set ((i : ι) → Matrix.unitaryGroup (X i) ℂ), S.Finite ∧ (∀ g ∈ S, IsLogical P g) ∧
      ∀ g, IsLogical P g → ∃ g' ∈ S, ∃ z : ℂ, transversal g * P = z • (transversal g' * P) := by
  exact finitely_many_logical_gates_aux P hP hdet

/-- **The Eastin–Knill theorem.** For a code of dimension at least two that detects every error
on a single site, the logical transversal gates are not universal: some logical unitary `V`
stays a positive distance `ε`, in some matrix entry, from every logical transversal gate times
every scalar, on the code. -/
theorem eastin_knill (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) (hP : IsCodeProjector P)
    (hdet : DetectsSingleSiteErrors P) (hdim : 2 ≤ P.rank) :
    ∃ V ∈ Matrix.unitaryGroup ((i : ι) → X i) ℂ, V * P = P * V ∧
      ∃ ε > 0, ∀ g, IsLogical P g → ∀ z : ℂ, ∃ x y,
        ε ≤ ‖(z • (transversal g * P) - V * P) x y‖ := by
  exact eastin_knill_aux P hP hdet hdim

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
  {Y : β → ι → Type*} [∀ b i, Fintype (Y b i)] [∀ b i, DecidableEq (Y b i)]

/-- **Several code blocks (Eastin and Knill's Corollary 1).** Code block `b` has the code `P b`
on its sites; part `i` holds site `i` of every block, and a transversal gate is one unitary per
part. If every block code detects every error on a single site then, for the whole code
`blockCode P`:
* up to a scalar on the code, there are finitely many logical transversal gates;
* if the whole code has dimension at least two, they are not universal. -/
theorem eastin_knill_transversal (P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ)
    (hP : ∀ b, IsCodeProjector (P b)) (hdet : ∀ b, DetectsSingleSiteErrors (P b)) :
    (∃ S : Set ((i : ι) → Matrix.unitaryGroup ((b : β) → Y b i) ℂ), S.Finite ∧
        (∀ g ∈ S, IsLogical (blockCode P) g) ∧
        ∀ g, IsLogical (blockCode P) g →
          ∃ g' ∈ S, ∃ z : ℂ, transversal g * blockCode P = z • (transversal g' * blockCode P)) ∧
      (2 ≤ (blockCode P).rank →
        ∃ V ∈ Matrix.unitaryGroup ((i : ι) → (b : β) → Y b i) ℂ,
          V * blockCode P = blockCode P * V ∧
            ∃ ε > 0, ∀ g, IsLogical (blockCode P) g → ∀ z : ℂ, ∃ x y,
              ε ≤ ‖(z • (transversal g * blockCode P) - V * blockCode P) x y‖) := by
  exact eastin_knill_transversal_aux P hP hdet

end

end EastinKnill
