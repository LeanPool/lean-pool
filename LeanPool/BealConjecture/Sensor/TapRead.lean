/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.Multiplexing
public import LeanPool.BealConjecture.ProbeCalculus.Definitions

/-! Interpretation of bare taps. -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open ProbeCalculus Cone

variable {ι : Type} {u : Ultrafilter ι} (L : Series u) {X : Type} [Finite X] [Nonempty X]
  (A : Env X)

/-- Joint reading of all taps. -/
def read (t : TapList X) : Read L (fun _ => A) :=
  (t.map (fun b => Read.tap (up b.h) (fun _ => b.f))).sup

omit [Nonempty X] in
@[simp] theorem read_zero : (0 : TapList X).read L A = ⊥ := by simp [read]

omit [Nonempty X] in
@[simp] theorem read_ask {Y : Type} (f : X → Y) (h : ℝ) :
    (ask f h).read L A = Read.tap (up h) (fun _ => f) := by simp [read, ask]

omit [Nonempty X] in
@[simp] theorem read_add (s t : TapList X) :
    (s + t).read L A = s.read L A ⊔ t.read L A := by simp [read]

omit [Nonempty X] in
theorem read_sum {κ : Type*} (s : Finset κ) (f : κ → TapList X) :
    (∑ k ∈ s, f k).read L A = s.sup (fun k => (f k).read L A) := by
  classical
  induction s using Finset.induction_on <;> simp_all

end OAI.NumberTheory.Beal.WindowPrice.TapList
