/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Cable.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Flat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Flat.Consequences

/-!
# The cable engine

Needed variation and Gram rules at an evaluation.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet RankVar

variable {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {v : W.Place}

/-- The variation and Gram rules needed of an evaluation `ω` with duration `d` for the tests `Y`. -/
structure Engine (d : ℝ) (ω : v.Ev) (Y : Tests T W.C) : Prop where
  pos : 0 < d
  variation : HasVariation.{0,0} ω.len Y
  closed : Pen.KClosed (fun A => ω.len.Local A.full)
  iso {F G : Pen T W.C} : F.Sound (v.Killed d) → G.Sound (v.Killed d) →
    F.supp = G.supp → (∃ f, F.Iso G f) →
    ∀ {A}, A ∈ F.dom → A ∈ G.dom →
      F.gram Y ω.len.obj A = G.gram Y ω.len.obj A
  slice {F : Pen T W.C} : F.Sound (v.Killed d) →
    ∀ {S}, S ⊆ F.supp → ∀ {B : HMat ℕ}, B.Width F.supp →
      ∀ {A}, A ∈ (F.slice S B).dom → ∀ {r : QRow ℕ}, r.Cols S →
        (F.gram Y ω.len.obj (A+B)).quad r.adj =
          ((F.slice S B).gram Y ω.len.obj A).quad r.adj
  tensR {F : Pen T W.C} : F.Sound (v.Killed d) →
    ∀ {X}, v.Flat d X → ∀ {A}, A ∈ F.dom → ∀ r : QRow ℕ,
      ((F.tensR X).gram Y ω.len.obj A).quad r.adj =
        (F.gram Y ω.len.obj A).quad r.adj * (ω.len.obj X / d)

end OAI.NumberTheory.BSD.RADCOM.Braid
