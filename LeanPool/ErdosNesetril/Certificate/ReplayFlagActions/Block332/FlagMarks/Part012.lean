/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block332.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
332. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012


open EN.Certificate.ReplayGluingRows.Block332

/-- The checked distinguished edge placements for flag position 288. -/
def mark288 : CheckedGluingMark root block.flags[(blockIndex 288).val] where
  cachedShape := (1, 26991, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 289. -/
def mark289 : CheckedGluingMark root block.flags[(blockIndex 289).val] where
  cachedShape := (1, 26991, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 290. -/
def mark290 : CheckedGluingMark root block.flags[(blockIndex 290).val] where
  cachedShape := (1, 26991, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 291. -/
def mark291 : CheckedGluingMark root block.flags[(blockIndex 291).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 292. -/
def mark292 : CheckedGluingMark root block.flags[(blockIndex 292).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 293. -/
def mark293 : CheckedGluingMark root block.flags[(blockIndex 293).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 294. -/
def mark294 : CheckedGluingMark root block.flags[(blockIndex 294).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 295. -/
def mark295 : CheckedGluingMark root block.flags[(blockIndex 295).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 296. -/
def mark296 : CheckedGluingMark root block.flags[(blockIndex 296).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 297. -/
def mark297 : CheckedGluingMark root block.flags[(blockIndex 297).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 298. -/
def mark298 : CheckedGluingMark root block.flags[(blockIndex 298).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 299. -/
def mark299 : CheckedGluingMark root block.flags[(blockIndex 299).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 300. -/
def mark300 : CheckedGluingMark root block.flags[(blockIndex 300).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 301. -/
def mark301 : CheckedGluingMark root block.flags[(blockIndex 301).val] where
  cachedShape := (1, 27007, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012
