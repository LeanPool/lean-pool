/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Prepared

/-! # Checked lookup of the static profiles used in Check 4 -/

@[expose] public section

namespace YuHalf.Cert.Check4Fast

open YuHalf.Cert.Check4Eval

/-- Encoded exact endpoints and the interpolation coordinate for one line. -/
structure LineKey where
  /-- Fixed-point encoding of the lower endpoint of the line's domain. -/
  low : Nat
  /-- Fixed-point encoding of the upper endpoint of the line's domain. -/
  high : Nat
  /-- Fixed-point encoding of the interpolation parameter selecting the line. -/
  theta : Nat
  deriving DecidableEq

/-- Evaluate the line with the selected strip's parameters. -/
def LineKey.replay (key : LineKey) (slope intercept xBot : B) : LineProfile :=
  let low : B := ⟨key.low, 0, true⟩
  let high : B := ⟨key.high, 0, true⟩
  prepareLine low high (midPtS low high) slope intercept xBot ⟨key.theta, 0, true⟩

/-- Arguments for lexicographic ordering of the keys. -/
def LineKey.coordinates (key : LineKey) : List Nat :=
  [key.low, key.high, key.theta]

/-- Cache of static line profiles for one strip. -/
inductive LineTable where
  | empty
  | node (key : LineKey) (profile : LineProfile) (left right : LineTable)

/-- Every stored value agrees with the exact evaluator. -/
def LineTable.Checked (slope intercept xBot : B) : LineTable → Prop
  | .empty => True
  | .node key profile left right =>
    key.replay slope intercept xBot = profile ∧
      left.Checked slope intercept xBot ∧ right.Checked slope intercept xBot

/-- Find a line profile by its three exact coordinates. -/
def LineTable.find (key : LineKey) : LineTable → Option LineProfile
  | .empty => none
  | .node index profile left right =>
    if key = index then some profile
    else if compare key.coordinates index.coordinates = .lt then left.find key
    else right.find key

theorem LineTable.find_sound (table : LineTable) {slope intercept xBot : B}
    (checked : table.Checked slope intercept xBot) (key : LineKey)
    (profile : LineProfile) (found : table.find key = some profile) :
    profile = key.replay slope intercept xBot := by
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

/-- Use a cached line only for an exact box and its actual midpoint. -/
def LineTable.read (table : LineTable) (slope intercept xBot low high center theta : B) :
    LineProfile :=
  if low.R = 0 ∧ low.ok = true ∧ high.R = 0 ∧ high.ok = true ∧
      theta.R = 0 ∧ theta.ok = true ∧ center = midPtS low high then
    (table.find ⟨low.M, high.M, theta.M⟩).getD
      (prepareLine low high center slope intercept xBot theta)
  else prepareLine low high center slope intercept xBot theta

private theorem lineExact (point : B) (radius : point.R = 0) (valid : point.ok = true) :
    (⟨point.M, 0, true⟩ : B) = point := by
  cases point
  subst_vars
  rfl

theorem LineTable.read_eq (table : LineTable) {slope intercept xBot : B}
    (checked : table.Checked slope intercept xBot) (low high center theta : B) :
    table.read slope intercept xBot low high center theta =
      prepareLine low high center slope intercept xBot theta := by
  unfold read
  split
  · rename_i exactBounds
    obtain ⟨rlo, vlo, rhi, vhi, rth, vth, eqCenter⟩ := exactBounds
    cases found : table.find ⟨low.M, high.M, theta.M⟩ with
    | none => rfl
    | some profile =>
      simp only [Option.getD_some]
      rw [table.find_sound checked _ _ found]
      unfold LineKey.replay
      rw [lineExact low rlo vlo, lineExact high rhi vhi, lineExact theta rth vth]
      subst center
      rfl
  · rfl

/-- Use the original band and strip parameter proof, and a checked line cache. -/
theorem evalC4Tree_of_line_cache
    {sLo sHi al mu lam atSlope btInt xBot : B} {p : Fn4Params}
    (hp : mkFn4Params sLo sHi al mu lam atSlope btInt xBot = p)
    (table : LineTable) (checked : table.Checked p.atSlope p.btInt p.xBot)
    (cA cB thA thB : B) (t : C4Tree) :
    evalC4Tree (checkC4Leaf sLo sHi al mu lam atSlope btInt xBot) cA cB thA thB t =
      evalC4TreeWithLookup p (table.read p.atSlope p.btInt p.xBot) cA cB thA thB t := by
  rw [evalC4Tree_of_params hp]
  symm
  apply evalC4TreeWithLookup_eq
  funext cA cB cM theta
  exact table.read_eq checked cA cB cM theta

end YuHalf.Cert.Check4Fast
