/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.LocLen.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Evaluation theory interface -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Coh.Place

/-- The two cross inequalities. -/
def Crosses {W : Coh} (v : W.Place) (L : W.C.Ob → ℝ) : Prop :=
  ∀ ⦃s X Y⦄, 0 < s → v.Killed s X → v.Local Y →
    let Y' := Y.sub (v.power s Y)
    s * L (X * Y') ≤ L X * L (v.red s Y) ∧
    L X * L (v.red s Y') ≤ s * L (X * Y)

/-- Package of evaluations for one place. -/
structure EvalPack {W : Coh} (v : W.Place) where
  /-- The type of evaluations at the place. -/
  Ω : Type 1
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [haus : T2Space Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  /-- The probability measure on the evaluations. -/
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  /-- The local length function attached to each evaluation. -/
  L : Ω → W.C.LocLen
  local_full (ω) (X : W.C.Ob) : (L ω).Local X.full ↔ v.Local X
  cont (U) : Continuous fun ω => L ω U
  sep {ω₁ ω₂} :
    (∀ X, v.Local X → (L ω₁).obj X = (L ω₂).obj X) → ω₁ = ω₂
  average {X : W.C.Ob} {U} :
    v.Local X → U ≤ X.full → (∫ ω, L ω U ∂law) = W.charge U / v.weight
  tape (ω) {h} : 0 ≤ h → (L ω).obj (v.tape h) = h
  bundle_mul (ω) {A X} :
    W.Bundle A → v.Local X → (L ω).obj (A * X) = W.r A * (L ω).obj X
  mul_pos (ω) {X Y} :
    v.Local X → v.Local Y →
    0 < (L ω).obj X → 0 < (L ω).obj Y → 0 < (L ω).obj (X * Y)
  crosses (ω) : v.Crosses (L ω).obj
  spec (ω) {h A X} :
    0 ≤ h → v.Dom A X → L ω (v.spec h A X) = h * len X
  spec_mul (ω) {h A X B U} :
    0 ≤ h → v.Dom A X → W.Bundle B → U ≤ (v.red h B).full →
    L ω (v.spec h A X * U) = len X * L ω U

namespace EvalPack
attribute [instance] top compact haus meas borel prob regular pos

/-- Compatibility along a place-preserving map. -/
def Match {W V : Coh} [W.Strict] [V.Strict] {v : W.Place} {w : V.Place}
    (p : EvalPack v) (q : EvalPack w) (F : W.Map V) : Prop :=
  ∃ f : q.Ω → p.Ω, Continuous f ∧ q.law.map f = p.law ∧ Function.Surjective f ∧
    ∀ (ω : q.Ω) ⦃X U⦄, v.Local X → U ≤ X.full → p.L (f ω) U = q.L ω (F.c.cut U)

end EvalPack
end Coh.Place

/-- Existence of evaluation packages at all places of strict cohomology theories, matching under
maps that relate places. -/
class EvalTheory : Prop where
  exists_pack : ∃ p : ∀ {W : Coh} [W.Strict] (v : W.Place), v.EvalPack,
    ∀ {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) (v : W.Place) (w : V.Place),
      F.Places v w → (p v).Match (p w) F

namespace Coh.Map.Places

variable {W V : Coh} [W.Strict] [V.Strict]
    {F : W.Map V} {v : W.Place} {w : V.Place} (h : F.Places v w)
include h

end Coh.Map.Places
end OAI.NumberTheory.BSD.RADCOM
