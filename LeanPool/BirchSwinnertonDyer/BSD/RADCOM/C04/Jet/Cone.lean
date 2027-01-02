/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Page

/-!
# Single-axis cone cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma single_mem_rational {P : E.Point KB} {F : NF} (hP : P ∈ E.rational F) (i : ι) :
    ∀ j, (Pi.single i P : ι → E.Point KB) j ∈ E.rational F := by
  intro j
  rw [Pi.single_apply]
  split
  · exact hP
  · exact (E.rational _).zero_mem

lemma mem_levelTest_single {i : ι} {β t : ℝ} {x} :
    x ∈ levelTest (Pi.single i β) t ↔ x.1 + β * x.2 i < t := by
  simp [mem_levelTest, Pi.single_apply]

lemma mem_pureTest_single {i : ι} {β t : ℝ} {x} :
    x ∈ pureTest (Pi.single i β) t ↔ β * x.2 i < t := by
  simp [mem_pureTest, Pi.single_apply]

namespace Page

variable (p : Page T E ι)

/-- Horizontal single-column support. -/
def cone (w : ℝ) (i : ι) (C : Set T.Color) (P : E.Point KB) (β : ℝ) (B : Box) : p.L w :=
  p.level w B C (horiz T (Pi.single i P)) (Pi.single i β) B.h

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
