/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateGridValues
public import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateReplay
import LeanPool.MovingSofa.KernelCertificate -- shake: keep
import Lean.Elab.Tactic.Omega -- shake: keep
import Mathlib.Tactic.IntervalCases -- shake: keep

/-!
# Certified trigonometric values for the Gerver area grid

The cap fan samples each grid point at up to two contact kinds. The niche
rectangles also reuse point and span angles across rows. Checking a shared
table against the magnitude recurrence lets both sums reuse those values.
The generated lookup trees visit only one branch at each comparison.
-/

@[expose] public section

namespace MovingSofa.GerverAreaCert.AreaGrid

open AreaReplay

/-- The closed angle interval from this grid point to its successor. -/
def spanAngle (index : ℕ) : SI :=
  ⟨(ttZ index).lo, (ttZ (index + 1)).hi⟩

/-- Use the checked point value when the index is on the area grid. -/
def pointTrig (index : ℕ) : SI × SI :=
  if bound : index < 321 then pointValues ⟨index, bound⟩
  else trigMagnitudes (ttZ index)

/-- Use the checked span value when both endpoints are on the area grid. -/
def spanTrig (index : ℕ) : SI × SI :=
  if bound : index < 320 then spanValues ⟨index, bound⟩
  else trigMagnitudes (spanAngle index)

private abbrev SamplesChecked (index : ℕ) : Prop :=
  pointTrig index = trigMagnitudes (ttZ index) ∧
    spanTrig index = trigMagnitudes (spanAngle index)

private theorem samples0 : ∀ i : Fin 32, SamplesChecked (0 + i.val) := by
  gerver_kernel_decide

private theorem samples1 : ∀ i : Fin 32, SamplesChecked (32 + i.val) := by
  gerver_kernel_decide

private theorem samples2 : ∀ i : Fin 32, SamplesChecked (64 + i.val) := by
  gerver_kernel_decide

private theorem samples3 : ∀ i : Fin 32, SamplesChecked (96 + i.val) := by
  gerver_kernel_decide

private theorem samples4 : ∀ i : Fin 32, SamplesChecked (128 + i.val) := by
  gerver_kernel_decide

private theorem samples5 : ∀ i : Fin 32, SamplesChecked (160 + i.val) := by
  gerver_kernel_decide

private theorem samples6 : ∀ i : Fin 32, SamplesChecked (192 + i.val) := by
  gerver_kernel_decide

private theorem samples7 : ∀ i : Fin 32, SamplesChecked (224 + i.val) := by
  gerver_kernel_decide

private theorem samples8 : ∀ i : Fin 32, SamplesChecked (256 + i.val) := by
  gerver_kernel_decide

private theorem samples9 : ∀ i : Fin 32, SamplesChecked (288 + i.val) := by
  gerver_kernel_decide


private theorem lastPoint : pointTrig 320 = trigMagnitudes (ttZ 320) := by
  decide +kernel

private theorem samplesChecked (index : ℕ) (interior : index < 320) : SamplesChecked index := by
  let column : Fin 32 := ⟨index % 32, Nat.mod_lt _ (by decide)⟩
  have combined : index = (index / 32) * 32 + column.val := by
    dsimp only [column]
    omega
  have block_lt : index / 32 < 10 := by omega
  rw [combined]
  generalize hBlock : index / 32 = block at block_lt ⊢
  interval_cases block
  · exact samples0 column
  · exact samples1 column
  · exact samples2 column
  · exact samples3 column
  · exact samples4 column
  · exact samples5 column
  · exact samples6 column
  · exact samples7 column
  · exact samples8 column
  · exact samples9 column

private theorem pointTrig_eq (index : ℕ) : pointTrig index = trigMagnitudes (ttZ index) := by
  by_cases interior : index < 320
  · exact (samplesChecked index interior).1
  by_cases last : index = 320
  · simpa only [last] using lastPoint
  have beyond : ¬ index < 321 := by omega
  rw [pointTrig, dite_eq_right beyond]

private theorem spanTrig_eq (index : ℕ) : spanTrig index = trigMagnitudes (spanAngle index) := by
  by_cases interior : index < 320
  · exact (samplesChecked index interior).2
  rw [spanTrig, dite_eq_right interior]

/-- Evaluate a contact using the trigonometric values at its grid point. -/
def contact (index kind : ℕ) : SI × SI :=
  evalFromTrig (stageOf index) (ttZ index) kind (pointTrig index)

private theorem contact_eq (index kind : ℕ) :
    contact index kind = contactMagnitudes index kind := by
  rw [contact, pointTrig_eq]
  rfl

/-- Compute a rectangle area using supplied contacts and its cached angle span. -/
def rectangle (row index : ℕ) (left right : SI × SI) : ℤ :=
  let lo := if rowFwd row then left.1.lo else right.1.lo
  let hi := if rowFwd row then right.1.hi else left.1.hi
  let height := SI.imax (evalFromTrig (stageOf (index + 1)) (spanAngle index)
    (rowKind row)
    (spanTrig index)).2.hi left.2.hi
  SI.imax 0 (hi - lo) * SI.imax 0 height

private theorem rectangle_eq (row index : ℕ) (left right : SI × SI) :
    rectangle row index left right = rectangleMagnitudes row index left right := by
  rw [rectangle, spanTrig_eq]
  rfl

/-- The lower fan area on a block, using the shared grid samples. -/
def capBlock (start length : ℕ) : ℤ :=
  let sample := fun index => contact (fanIdx index) (fanKind index)
  withContact (contact (5 * NN) 3) fun center =>
  withContact (sample start) fun left =>
    sumAdjacent sample (fun _ left right => (crossFromContacts center left right).lo)
      start left length

/-- The cap block recovers the original magnitude-replay sum. -/
theorem capBlock_eq (start length : ℕ) :
    capBlock start length = capBlockMagnitudes start length := by
  simp only [capBlock, capBlockMagnitudes, contact_eq]

/-- The niche rectangle area on a block, using the shared grid samples. -/
def nicheBlock (row start length : ℕ) : ℤ :=
  let sample := fun column => contact (rowBase row column) (rowKind row)
  withContact (sample start) fun left =>
    sumAdjacent sample (fun column => rectangle row (rowBase row column)) start left length

/-- The niche block recovers the original magnitude-replay sum. -/
theorem nicheBlock_eq (row start length : ℕ) :
    nicheBlock row start length = nicheBlockMagnitudes row start length := by
  have rectangles :
      (fun column => rectangle row (rowBase row column)) =
        (fun column => rectangleMagnitudes row (rowBase row column)) := by
    funext column left right
    exact rectangle_eq row (rowBase row column) left right
  simp only [nicheBlock, nicheBlockMagnitudes, contact_eq, rectangles]

end MovingSofa.GerverAreaCert.AreaGrid
