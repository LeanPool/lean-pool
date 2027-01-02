/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Step
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Selector
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Coupled
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Selector.StackDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Grade label at C₀

The label couples both centerings. Also its events admit internal lifts by
grade-wise projectors, explicit on T events.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet MeasureTheory

section
variable {u : Ultrafilter ℕ}
variable {C D : Sheet}
  [C.Ab] [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength]
  [D.Ab] [D.Length] [D.Complete] [D.Tensor]
variable {F : (UP u (fun _ => C)).Map D} [F.Sym] {β : Beta}

/-- A grade step: coupled centerings with the label, together with the Euler moment identities. -/
structure GradeStep (S : Finset TBin) [Nonempty S] (s : ℕ → Sample C β)
    (w : Step F β)
    (L : Label w.l.tgt.End GVal) : Prop where
  coupled : CoupledPlane S w.cen w.unc L

  euler (I : Type) [Fintype I] :
    ∫ x, GVal.q β (∑ j, (x j).g) ∂(L.power I).law =
      Fintype.card I * w.e (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1))

  unary_euler (p q) :
    w.e (β.sq p) (β.sq q) = ∫ x, (quadM x.g p * quadM x.g q -
      (β : ℝ) * (p ⬝ᵥ x.g.mulVec q)^2) ∂L.law

  internal (E) : ∃ A : (n : ℕ) → Set (s n).chain.ι,
    w.l.Arr w.l (fun n => ((s n).fil.stack.selector (A n)).arr) (L.proj E)
  sel (E) : w.l.Arr w.l
    (fun n => ((s n).fil.stack.selector
      {a | ((s n).t a).clamp S ∈ E}).arr)
    (L.gradeSel S E).arr

  internal_word (I : Type) [Fintype I] (E) :
    ∃ A : (n : ℕ) → Set (I → (s n).chain.ι),
    (w.l.word I).Arr (w.l.word I) (fun n => (((s n).fil.power I).stack.selector (A n)).arr)
      ((L.power I).proj E)

end

/-- Task class asserting the existence of a grade label. -/
class GradeStepTheorem : Prop where
  exists_label {u : Ultrafilter ℕ}
      {C D : Sheet}
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.Complete] [D.ProductLength]
      [C.Linear KB] [D.Linear KB] [D.Linear ℂ]
      {F : (UP u (fun _ => C)).Map D} [F.Total] [F.PP] [F.Sym]
      [F.IsEquiv] [F.LengthPreserving]
      {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
      {w : Step F β} :
    (u : Filter ℕ) ≤ Filter.atTop → Sample.ValidSeq u S s → w.Valid s →
    ∃ L, GradeStep S s w L

end OAI.NumberTheory.BSD.RADCOM.C11
