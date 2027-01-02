/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Statement
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Arena
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Link

/-!
# Match trials

A draft arena, simultaneously providing

* an MR test display with external coefficient and chosen record,
* active indices for that record,
* an input flag on the external sectors (levels also external).

`Trial.Warm` packages hypotheses at any normalization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Choose
open Sheet MRP C10 OAI.NumberTheory.HeckeWeil.AR

variable {C N : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Complete]

/-- Active positions for a successful record. -/
structure Active {J Λ : Type} (π : Λ → Equiv.Perm J) (rec_ : Record J) (r : ℕ) where
  /-- The embedding of the left active positions into `J`. -/
  L : Fin r ↪ J
  /-- The embedding of the right active positions into `J`. -/
  R : Fin r ↪ J
  /-- The permutation of active positions matching left to right for each label. -/
  τ : Λ → Equiv.Perm (Fin r)
  active (l) (h : rec_.Fits (π l)) (i) : π l (L i) = R (τ l i)
  success (l) (h : rec_.Fits (π l)) (i) : rec_.l (L i) = 1

/-- A match trial: stacks, a link, a flag, permutations, a record with active indices and a test
display. -/
structure Trial (Φ : N.Map C) (B : Backdrop C) (J Λ : Type)
    [Fintype Λ] (r : ℕ) where
  /-- The stack over `Λ` in the source sheet `N` of the map `Φ`. -/
  E : N.Stack Λ
  /-- The stack over `Λ` in the target sheet `C`. -/
  X : C.Stack Λ
  /-- The link of the map `Φ` used by the trial. -/
  y : Φ.Link
  /-- The flag on the total object of `X`. -/
  F : X.total.Flag
  /-- The permutation of `J` attached to each label. -/
  π : Λ → Equiv.Perm J
  /-- The chosen record on `J`. -/
  R : Record J
  /-- The active positions for the record `R` under the permutations `π`. -/
  a : Active π R r
  /-- The test display of the backdrop on the stack `X` with permutations `π`. -/
  d : Display (B.test J) X π

variable {J Λ : Type} [Fintype Λ] {r : ℕ}
  {Φ : N.Map C} {B : Backdrop C}

namespace Trial
variable (T : Trial Φ B J Λ r)

/-- The arena assembled from the trial's record, active indices and display. -/
def arena : Arena Φ J (Fin r) Λ where
  π := T.π
  record := T.R
  L := T.a.L
  R' := T.a.R
  τ := T.a.τ
  E := T.E
  y := T.y
  s := T.d.slice T.R
  lane := T.d.Y T.R

variable [Fintype J]

/-- The graded flag of the trial's flag through the display. -/
abbrev G : (T.d.Y T.R).total.Flag := T.d.grade T.R T.F

/-- A warm trial: linked stacks, level cuts, valid record, capped flag, good width and closeness of
regradings. -/
structure Warm [Φ.PP] [LinearOrder Λ] (K γ η : ℝ) (n : ℕ) : Prop where
  link : ∃ p, Map.LinkedStack T.E T.X p T.y
  level (t) : ∃ U, U ≤ T.E.total.full ∧ T.F.atCut t = T.y.cut U
  record : T.d.Valid
  cap : InCap (-(K * Real.sqrt n)) (K * Real.sqrt n) T.F
  width : (T.d.result T.R T.a.τ T.F).GoodWidth K γ n
  close : dist ((T.d.Y T.R).gradedFlag T.G) (T.d.grade T.R (T.X.gradedFlag T.F)) ^ 2 ≤
    η ^ 2 * n * (T.d.Y T.R).total.rk

end Trial

/-- There is a match trial with the given backdrop that is warm with constants `K`, `γ`, `η` at size
`n`. -/
def Draft (Φ : N.Map C) [Φ.PP] (B : Backdrop C) (K γ η : ℝ) (n : ℕ) : Prop :=
  ∃ (J Λ : Type) (_ : Fintype J) (_ : Nonempty J)
    (_ : Fintype Λ) (_ : Nonempty Λ) (_ : LinearOrder Λ)
    (r : ℕ) (_ : Nonempty (Fin r)) (T : Trial Φ B J Λ r), T.Warm K γ η n

end OAI.NumberTheory.BSD.RADCOM.C11.Choose
