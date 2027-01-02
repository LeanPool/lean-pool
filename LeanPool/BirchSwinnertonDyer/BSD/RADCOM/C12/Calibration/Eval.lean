/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Germ
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.BasisStage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.BLimit.Canonical
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Evaluation through stencils

A stencil represents widths and sections on ordinary lines;
evaluating gives raw pens. The task constructs stencils to
get a basis stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open Coh Filter
open scoped Quaternion

/-- A stencil: lines and sections indexed by Hermitian widths on a space. -/
structure Stencil (T : Tower) (X : AG.Space KB) where
  /-- The line on `X` for each Hermitian width. -/
  line : HMat ℕ → AG.Line X
  /-- The section attached to two widths and an element of `T.A`. -/
  sec : HMat ℕ → HMat ℕ → T.A → X.Fn

variable {T : Tower} {W D : Coh} {κ : Type*}

namespace Stencil

variable {X : AG.Space KB}

/-- The raw pen on the slots `S` obtained by evaluating the stencil through the line action `A`. -/
def eval (e : Stencil T X) (S : Finset ℕ) (A : W.LineAction X) : Pen T W.C where
  supp := S
  dom := Pen.all S
  obj u := A.obj (e.line u)
  map u v t := A.map (e.line u) (e.line v) (e.sec u v t)
  map_on _ _ _ := A.map_on ..

/-- Along `H`, the stencil's sections are eventually sections of the line differences for every
relevant element. -/
def Secure (e : κ → Stencil T X) (H : Ultrafilter κ) (S : Finset ℕ) : Prop :=
  ∀ ⦃u v t⦄, u ∈ Pen.all S → v ∈ Pen.all S → t ∈ T.H (v-u) →
    ∀ᶠ k in H, (e k).sec u v t ∈ ((e k).line v - (e k).line u).sects

end Stencil

namespace CalBase
namespace Germ

variable {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*}
  {c : CalBase W a I Z}
  (p : c.Germ κ) (r : κ → Z' → Z) (e : I → κ → Stencil T c.X)

/-- The pen for basis index `i` and setting `ρ` at row `k`, evaluated from its stencil. -/
def pen (i : I) (ρ : Setting Z') (k : κ) : Pen T W.C :=
  (e i k).eval {1} (p.unaryRow r ρ k)

/-- The stencils are secure and the resulting pens are admissible along `H`. -/
structure Usable (H : Ultrafilter κ) : Prop where
  secure (i) : Stencil.Secure (e i) H {1}
  adm (i ρ) : Pen.Admissible (W := fun _ => W) H (p.pen r e i ρ) (Pen.all {1})

variable [Small.{1} κ] {H : Ultrafilter κ} [W.Metric]

/-- The basis stage obtained as limits of the evaluated pens. -/
def stage (M : Limit H (fun _ => W) D) : BasisStage T D a I Z' where
  v := p.v
  F i ρ := Pen.blimit M.toUltra (p.pen r e i ρ) {1} (Pen.all {1})

end Germ

/-- Theorem interface producing usable stencils from a good germ. -/
class EvalThm : Prop where
  eval (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Core] [D.Core] [W.Linear KB] [D.Linear KB]
    {κ : Type 1} {H : Ultrafilter κ} [FreeUl H]
    (M : Limit H (fun _ => W) D) [M.Linear KB]
    {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type 1}
    {c : CalBase W a I Z} {p : c.Germ κ} {r : κ → Z' → Z} {s : Z' → ℍ} :
    p.Good r H s →
    ∃ e : I → κ → Stencil T c.X, p.Usable r e H ∧ (p.stage r e M).Good s

end CalBase
end OAI.NumberTheory.BSD.RADCOM.C12
