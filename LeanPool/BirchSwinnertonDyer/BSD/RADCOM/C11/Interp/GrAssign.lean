/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Matrix.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length

/-!
# The grading assignment for interpolation

Definitions also include site loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}

/-- An assignment on column cuts, e.g. by grading followed by ultralimit.
Values on cuts not in the specified columns are immaterial. -/
structure GrAssign (X : (ω : Ω) → (C ω).Ob) (W : D.Ob) where
  /-- The cut of the target assigned to a family of cuts, for each finite index type. -/
  cut (ι : Type) [Finite ι] (U : (ω : Ω) → (C ω).Cut) : D.Cut

namespace GrAssign

variable {X X₁ X₂ : (ω : Ω) → (C ω).Ob} {W W₁ W₂ : D.Ob}

/-- Validity of a grade assignment: compatible with columns, rank preserving, and satisfying the
inclusion conditions. -/
structure Valid (gr : GrAssign X W) (K : Type*) [Field K]
    [∀ ω, (C ω).Linear K] [D.Linear K]
    [∀ ω, (C ω).Length] [D.Length] : Prop where
  ok {ι : Type} [Finite ι] {U} (hu : ∀ ω, U ω ≤ ((X ω).cols ι).full) :
    gr.cut ι U ≤ (W.cols ι).full
  rank {ι : Type} [Finite ι] {U} (hu : ∀ ω, U ω ≤ ((X ω).cols ι).full)
    (r : ℝ) (hr : ∀ ω, len (U ω) = r * (X ω).rk) :
    len (gr.cut ι U) = r * W.rk
  incl {ι κ : Type} [Finite ι] [Finite κ] {U V}
    (hu : ∀ ω, U ω ≤ ((X ω).cols ι).full) (hv : ∀ ω, V ω ≤ ((X ω).cols κ).full)
    (M : Matrix κ ι K)
    (h : ∀ ω, ((X ω).mtrx M).map (U ω) ≤ V ω) :
    (W.mtrx M).map (gr.cut ι U) ≤ gr.cut κ V

/-- An endomorphism preserving every assigned cut, acting diagonally. -/
def Keeps (gr : GrAssign X W) (p : W.End) : Prop :=
  ∀ {ι : Type} [Finite ι] {U}, (∀ ω, U ω ≤ ((X ω).cols ι).full) →
    (p.cols ι).arr.map (gr.cut ι U) ≤ gr.cut ι U

/-- Compatibility with reindexing. Use with `f : X₁ → X`, `F : W₁ → W` isos. -/
def Reindex (gr₁ : GrAssign X₁ W₁) (gr : GrAssign X W)
    (f : (ω : Ω) → (C ω).Arr) (F : D.Arr) : Prop :=
  ∀ {ι : Type} [Finite ι] {U}, (∀ ω, U ω ≤ ((X₁ ω).cols ι).full) →
    (F.cols ι).map (gr₁.cut ι U) ≤ gr.cut ι (fun ω => ((f ω).cols ι).map (U ω))

/-- Compatibility with products. Use with `f : X₁ * X₂ → X`, `F : W₁ * W₂ → W` isos. -/
def Product [∀ ω, (C ω).Tensor] [D.Tensor] [∀ ω, (C ω).Rectangle] [D.Rectangle]
    (gr₁ : GrAssign X₁ W₁) (gr₂ : GrAssign X₂ W₂) (gr : GrAssign X W)
    (f : (ω : Ω) → (C ω).Arr) (F : D.Arr) : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ] {U V},
    (∀ ω, U ω ≤ ((X₁ ω).cols ι).full) → (∀ ω, V ω ≤ ((X₂ ω).cols κ).full) →
    (F.cols (ι × κ)).map (W₁.rowsTensor W₂ ι κ (gr₁.cut ι U) (gr₂.cut κ V))
    ≤ gr.cut (ι × κ) (fun ω =>
      ((f ω).cols (ι × κ)).map ((X₁ ω).rowsTensor (X₂ ω) ι κ (U ω) (V ω)))

end GrAssign

/-- Rank lost upon restricting to `R` the `[U,V]` grade of `A`.
Intended for `A` on `W.cols S`, `R ⊆ S`, `U ≤ V ≤ W.full`. -/
def siteLoss {α : Type*} [D.Length] (W : D.Ob) (S : Finset α) (A : D.Cut)
    (R : Finset α) (U V : D.Cut) : ℝ :=
  open scoped Classical in
  len (A ⊓ (W.colsStack S).box (fun i => if i.val ∈ R then U else V)) -
    len (A ⊓ (W.colsStack S).box (fun _ => U))

end OAI.NumberTheory.BSD.RADCOM.C11
