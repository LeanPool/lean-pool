/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval

/-! # Checked cache lookup for the spatial profile of region 4a -/

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert.Check2Eval YuHalf.Cert.KernelEval

/-- Midpoints of the exact endpoints of the two spatial intervals. -/
abbrev Region4aKey := Nat × Nat × Nat × Nat

/-- Evaluate a profile at the exact endpoints identified by a key. -/
def Region4aKey.replay (key : Region4aKey) : Reg4aProfile :=
  reg4aProfile ⟨key.1, 0, true⟩ ⟨key.2.1, 0, true⟩ ⟨key.2.2.1, 0, true⟩ ⟨key.2.2.2, 0, true⟩

/-- List of endpoints in the order used by lexicographic search. -/
def Region4aKey.endpoints (key : Region4aKey) : List Nat :=
  [key.1, key.2.1, key.2.2.1, key.2.2.2]

/-- A binary search tree of cached spatial profiles. -/
inductive Region4aTable where
  | empty
  | node (key : Region4aKey) (profile : Reg4aProfile) (left right : Region4aTable)

/-- Each cached profile is exactly the result of evaluating its key. -/
def Region4aTable.Checked : Region4aTable → Prop
  | .empty => True
  | .node key profile left right => key.replay = profile ∧ left.Checked ∧ right.Checked

/-- Look up a spatial profile by comparing the four encoded endpoints. -/
def Region4aTable.find (key : Region4aKey) : Region4aTable → Option Reg4aProfile
  | .empty => none
  | .node index profile left right =>
    if key = index then some profile
    else if compare key.endpoints index.endpoints = .lt then left.find key
    else right.find key

theorem Region4aTable.find_sound (table : Region4aTable) (checked : table.Checked)
    (key : Region4aKey) (profile : Reg4aProfile) (found : table.find key = some profile) :
    profile = key.replay := by
  induction table with
  | empty => cases found
  | node index value left right leftSound rightSound =>
    obtain ⟨valid, leftChecked, rightChecked⟩ := checked
    unfold find at found
    split at found
    · rename_i same
      subst index
      exact (Option.some.inj found).symm.trans valid.symm
    · split at found
      · exact leftSound leftChecked found
      · exact rightSound rightChecked found

/-- Only use a cached value when all four endpoints are exact. -/
def Region4aTable.read (table : Region4aTable) (ma mb za zb : B) : Reg4aProfile :=
  if ma.R = 0 ∧ ma.ok = true ∧ mb.R = 0 ∧ mb.ok = true ∧
      za.R = 0 ∧ za.ok = true ∧ zb.R = 0 ∧ zb.ok = true then
    (table.find (ma.M, mb.M, za.M, zb.M)).getD (reg4aProfile ma mb za zb)
  else reg4aProfile ma mb za zb

private theorem exactEndpoint (point : B) (radius : point.R = 0) (valid : point.ok = true) :
    (⟨point.M, 0, true⟩ : B) = point := by
  cases point
  subst_vars
  rfl

theorem Region4aTable.read_eq (table : Region4aTable) (checked : table.Checked)
    (ma mb za zb : B) : table.read ma mb za zb = reg4aProfile ma mb za zb := by
  unfold read
  split
  · rename_i exactBounds
    obtain ⟨rma, vma, rmb, vmb, rza, vza, rzb, vzb⟩ := exactBounds
    cases found : table.find (ma.M, mb.M, za.M, zb.M) with
    | none => rfl
    | some profile =>
      simp only [Option.getD_some]
      rw [table.find_sound checked _ _ found, Region4aKey.replay]
      change reg4aProfile ⟨ma.M, 0, true⟩ ⟨mb.M, 0, true⟩
        ⟨za.M, 0, true⟩ ⟨zb.M, 0, true⟩ = reg4aProfile ma mb za zb
      rw [exactEndpoint ma rma vma, exactEndpoint mb rmb vmb,
        exactEndpoint za rza vza, exactEndpoint zb rzb vzb]
  · rfl

theorem checkReg4aLeaf_eq_cached (table : Region4aTable) (checked : table.Checked)
    (al mu : B) :
    checkReg4aLeaf al mu = checkReg4aLeafWith table.read al mu := by
  have read_eq : table.read = reg4aProfile := by
    funext ma mb za zb
    exact table.read_eq checked ma mb za zb
  rw [read_eq]
  rfl

end YuHalf.Cert.Data
