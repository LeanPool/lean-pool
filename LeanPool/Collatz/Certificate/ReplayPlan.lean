/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.BoundedSieve

/-!
# Partitioning the bounded descent replay

The planner counts symbolic and orbit steps to estimate kernel work. It splits heavy classes,
then coalesces adjacent siblings using the sum of their estimates plus one for the join.
The emitted Lean proofs independently check every selected class.
-/

public section

namespace Collatz.Certificate.Regenerate

/-- A residue class selected for checking together with its estimated replay cost. -/
structure Slice where
  /-- The class is modulo two to this power. -/
  level : Nat
  /-- The least representative of the class. -/
  residue : Nat
  /-- The estimated number of replay operations. -/
  weight : Nat

private structure Work where
  affine : Nat := 0
  orbit : Nat := 0

private def Work.cost (work : Work) : Nat := work.orbit + work.affine / 500

private inductive Partition where
  | leaf (weight : Nat)
  | split (weight : Nat) (even odd : Partition)

private def Partition.cost : Partition → Nat
  | .leaf weight | .split weight _ _ => weight

private def countAffine (modulus residue : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0, _, _ => (false, 0)
  | fuel + 1, a, b =>
    if a % 2 != 0 then (false, 1)
    else
      let (a', b') := Collatz.next a b
      if a' < modulus && b' ≤ residue then (true, 1)
      else
        let (success, steps) := countAffine modulus residue fuel a' b'
        (success, steps + 1)

private def countDescent (start : Nat) : Nat → Nat → Bool × Nat
  | 0, _ => (false, 0)
  | fuel + 1, current =>
    let next := Collatz.kstepT current
    if next < start then (true, 1)
    else
      let (success, steps) := countDescent start fuel next
      (success, steps + 1)

private def countPacked (starts : Nat) : Nat → Nat → Bool × Nat
  | 0, current => (Packed.safe current && Packed.allDescend starts current, 1)
  | fuel + 1, current =>
    if !Packed.safe current then (false, 1)
    else if Packed.allDescend starts current then (true, 1)
    else
      let (success, steps) := countPacked starts fuel (Packed.vectorStep current)
      (success, steps + 1)

private def countPrefix (level residue : Nat) : Bool × Nat :=
  if residue < 2 then (false, 0)
  else
    let (factor, offset) := Collatz.orbitPrefix level residue
    let starts := 2 ^ level * Packed.laneIndices + residue * Packed.laneRepunit
    let current := factor * Packed.laneIndices + offset * Packed.laneRepunit
    countPacked starts (1000 - level) current

private def checkClass (level modulus residue : Nat) (before : Work) : Work × Bool :=
  let (affine, steps) := countAffine modulus residue (2 * level + 1) modulus residue
  let (descent, orbit) :=
    if !affine then (false, 0)
    else if residue < 2 then (true, 0)
    else countDescent residue 1000 residue
  ({ affine := before.affine + steps, orbit := before.orbit + orbit }, descent)

private def plan (residue : Nat) (before : Work) :
    Nat → Except String (Work × Partition)
  | 0 => do
    let (after, descent) := checkClass 24 (2 ^ 24) residue before
    if descent then
      return (after, .leaf (after.cost - before.cost))
    let (success, steps) := countPrefix 24 residue
    unless success do
      throw s!"Packed descent failed at level 24, residue {residue}."
    let finish := { after with orbit := after.orbit + steps }
    return (finish, .leaf (finish.cost - before.cost))
  | depth + 1 => do
    let level := 24 - (depth + 1)
    let modulus := 2 ^ level
    let (after, descent) := checkClass level modulus residue before
    if descent then
      return (after, .leaf (after.cost - before.cost))
    let (middle, even) ← plan residue after depth
    let (finish, odd) ← plan (residue + modulus) middle depth
    let weight := finish.cost - before.cost
    return (finish, if level ≥ 21 then .leaf weight else .split weight even odd)

private def cut (budget : Nat) : Partition → Partition
  | .leaf weight => .leaf weight
  | .split weight even odd =>
    if weight ≤ budget then .leaf weight else .split weight (cut budget even) (cut budget odd)

private def coalesce : Partition → Partition
  | .leaf weight => .leaf weight
  | .split _ even odd =>
    let even := coalesce even
    let odd := coalesce odd
    let weight := even.cost + odd.cost + 1
    if weight ≤ 22000 then .leaf weight else .split weight even odd

private def collect : Partition → Nat → Nat → List Slice → List Slice
  | .leaf weight, level, residue, rest => { level, residue, weight } :: rest
  | .split _ even odd, level, residue, rest =>
    collect even (level + 1) residue (collect odd (level + 1) (residue + 2 ^ level) rest)

/-- Compute the reproducible partition of the full interval into checked residue classes. -/
def partition : Except String (Array Slice) := do
  let mut work : Work := {}
  let mut result := #[]
  for residue in [:1024] do
    let (finish, tree) ← plan residue work 14
    work := finish
    result := result ++ (collect (coalesce (cut 6000 tree)) 10 residue []).toArray
  return result

/-- A replay checked in one kernel computation or joined from two smaller replays. -/
inductive ReplayLayout where
  /-- Replay this subtree in one kernel check. -/
  | check
  /-- Join the two child replays at this subtree root. -/
  | join (even odd : ReplayLayout)

private def packedWork : Nat → Nat → Nat → Except String Partition
  | 0, level, residue => do
    if Replay.classCheck 1000 level residue then
      return .leaf 0
    let (success, steps) := countPrefix level residue
    unless success do
      throw s!"Packed descent failed at level {level}, residue {residue}."
    return .leaf steps
  | depth + 1, level, residue => do
    if Replay.classCheck 1000 level residue then
      return .leaf 0
    let even ← packedWork depth (level + 1) residue
    let odd ← packedWork depth (level + 1) (residue + 2 ^ level)
    return .split (even.cost + odd.cost) even odd

private def toReplayLayout (budget : Nat) : Partition → Except String ReplayLayout
  | .leaf weight =>
    if weight ≤ budget then .ok .check else
      .error s!"A single packed replay needs {weight} steps, exceeding the budget {budget}."
  | .split _ even odd => do
    return .join (← toReplayLayout budget even) (← toReplayLayout budget odd)

/-- Split a selected residue class into replays within the given packed-step budget. -/
def planReplay (budget : Nat) (slice : Slice) : Except String ReplayLayout := do
  let tree ← packedWork (24 - slice.level) slice.level slice.residue
  toReplayLayout budget (cut budget tree)

end Collatz.Certificate.Regenerate
