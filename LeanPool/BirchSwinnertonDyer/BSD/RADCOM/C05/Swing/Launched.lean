/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Orchard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Defs

/-! # Launched permutation objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open OAI.NumberTheory.HeckeWeil.AR Energy Filter MeasureTheory

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- Centered slab for the degree tested at identity. -/
def slabTrace (i : O.Stage) (f : ℝ → O.Term) (t : ℝ) : ℝ :=
  (1 : Form v).dot (O.d i (f t) - if t ≤ 0 then O.d i ⊤ else 0)

variable {C : Sheet} [C.Length] [C.Complete]

/-- A stage realization representing a stack flag and providing a lower bound on
trace degree. -/
structure Launch (X : C.Stack O.Lane) (F : X.total.Flag) (d₀ : ℝ) where
  /-- The orchard stage realizing the stack flag. -/
  stage : O.Stage
  /-- The positive factor relating stage rank to length of cuts. -/
  μ : ℝ
  pos : 0 < μ
  /-- The map sending orchard terms to cuts of the total object. -/
  ev : O.Term → C.Cut
  bot : ev ⊥ = ⊥
  top : ev ⊤ = X.total.full
  inf (U V) : ev (U ⊓ V) = ev U ⊓ ev V
  sup (U V) : ev (U ⊔ V) = ev U ⊔ ev V
  piece (a) : ev (O.piece {a}) = (X.inc a).im
  rank (U) : O.r stage U = μ * len (ev U)
  /-- The term representing each real level of the flag. -/
  lifts : ℝ → O.Term
  fresh (t) : O.Fresh stage (lifts t)
  finite : (Set.range lifts).Finite
  represents (t) : ev (lifts t) = F.atCut t
  integrable : Integrable (O.slabTrace stage lifts)
  lower : d₀ ≤ ∫ t, O.slabTrace stage lifts t

/-- Some permutation object with permutations `π` has good width and admits a launch with shift `-τ
sqrt n`. -/
def Launched (C : Sheet) [C.Length] [C.Complete]
    {I : Type} [Fintype I] [DecidableEq I] (π : O.Lane → Equiv.Perm I)
    (K γ : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ P : PermObj C O.Lane I, P.π = π ∧ P.GoodWidth K γ n ∧
    Nonempty (O.Launch P.X P.F (-τ * Real.sqrt n))

end OAI.NumberTheory.BSD.RADCOM.Orchard
