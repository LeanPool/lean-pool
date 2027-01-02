/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.BasisWitness
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Visible
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Eval
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Iteration.Flatten
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Visibility on the flattened stage. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

/-- The `k`-th row of a sequence indexed by pairs. -/
def row {ι κ : Type*} {G : QGroup} (k : κ) (z : ZSeq G (κ × ι)) : ZSeq G ι :=
  z.comp (Prod.mk k)

/-- Theorem interface for baking a calibration stage through a composite (Fubini) limit. -/
class BakeThm : Prop where
  bake {T : Tower}
    {ι κ : Type 1} {U : Ultrafilter ι} {H : Ultrafilter κ} [FreeUl U] [FreeUl H]
    {W V D₀ D : Coh} [W.Here] [V.Here] [D₀.Here] [D.Here] [D.C.Linear KB]
    {F : W.Strong V} {G : QGroup} {Φ : CoreAction W G}
    {L : Joint U V D₀} {R₀ : Rig F L Φ}
    {M : Joint H D₀ D}
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D}
    {a : ℕ} {I : Type} [Fintype I]
    {c : CalBase D₀ a I (ZSeq G ι)}
    {p : c.Germ κ} {e : I → κ → Stencil T c.X} :
    Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) M N →
    (∀ k, Visible R₀ (p.unary k)) →
    p.Usable row e H →
    (p.stage row e M).Good (fun z => (z.lim (fubiniOn H (fun _ => U) Prod.mk)).s) →
    ∃ R : Rig F N Φ, (p.stage row e M).Valid R

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
