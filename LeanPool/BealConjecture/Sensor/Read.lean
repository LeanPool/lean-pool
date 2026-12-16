/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.TapRead
public import LeanPool.BealConjecture.WindowPrice.Read

/-! Protocol price. -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ : D → ℝ)

open scoped Classical in
/-- One requested window within the protocol. The shift `δ` is added to
the slope (determined by denominator, place and temperature). -/
def slot (i : D) (j : Fin N) : Read L.series (fun _ => A) :=
  (P.win i).read L (P.band i j) (P.top i j) (δ i + (P.win i).slope v κ)

variable [Fintype D]

open scoped Classical in
/-- What is read on one sheet. -/
def read (s : J) : Read L.series (fun _ => A) :=
  (P.tap s).read L.series A ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then P.slot L δ i j else ⊥))

open scoped Classical in
/-- Total price of the protocol. -/
def cost [Fintype J] : ℝ :=
  ∑ s, Asymptotic.st (P.read L δ s).cost

end OAI.NumberTheory.Beal.WindowPrice.Mux
