/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterBounds

/-!
# Five vertices distinguish the two readings of the potential

The paper's vertices 1, ..., 5 are numbered 0, ..., 4. The target
is the complement of the five-cycle. The switch removes the edges
01,23 and adds 02,13. A single alternating trail can revisit its
initial vertex internally.
-/

@[expose] public section
namespace TraceCounter.Five

/-- The initial five-cycle with cyclic order 0, 1, 2, 3, 4. -/
def G : Graph 5 := [(0,1),(1,2),(2,3),(3,4),(0,4)]
/-- The target graph consisting of the five edges complementary to the initial cycle. -/
def H : Graph 5 := [(0,2),(0,3),(1,3),(1,4),(2,4)]
/-- The five-cycle obtained by replacing edges 01 and 23 with edges 02 and 13. -/
def G' : Graph 5 := [(0,2),(1,3),(1,2),(3,4),(0,4)]

/-- The first four steps and the last six can be taken as separate
trails, or as a single ten-edge trail with an internal return to 0. -/
def first : Walk 5 := ⟨0,[1,3,2]⟩
/-- The six-edge alternating trail from 0 through 4, 1, 2, 4 and 3 back to 0. -/
def lastSix : Walk 5 := ⟨0,[4,1,2,4,3]⟩
/-- The ten-edge alternating trail joining the first four steps to the last six at vertex 0. -/
def joined : Walk 5 := ⟨0,[1,3,2,0,4,1,2,4,3]⟩

theorem splitWalk : joined.edges = first.edges ++ lastSix.edges := by decide +kernel

theorem legal : Instance G G' H 0 1 2 3 := by decide +kernel

theorem degrees : Checks G G' H := by decide +kernel

theorem complementary : ∀ a b : Fin 5, a ≠ b →
    (edge a b ∈ H ↔ edge a b ∉ G) := by decide +kernel

theorem oldSingle : Partition G H [joined] := by decide +kernel
theorem oldSplit : Partition G H [first,lastSix] := by decide +kernel
theorem newSingle : Partition G' H [lastSix] := by decide +kernel

theorem oldExtrema : Minimum G H 1 ∧ Maximum G H 2 :=
  extremes ⟨[joined],oldSingle,rfl⟩ ⟨[first,lastSix],oldSplit,rfl⟩
    (by decide +kernel) (by decide +kernel)

theorem newExtrema : Minimum G' H 1 ∧ Maximum G' H 1 :=
  extremes ⟨[lastSix],newSingle,rfl⟩ ⟨[lastSix],newSingle,rfl⟩
    (by decide +kernel) (by decide +kernel)

theorem values : half G H = 5 ∧ half G' H = 3 ∧
    potential G H 1 = 4 ∧ potential G H 2 = 3 ∧ potential G' H 1 = 2 :=
  by decide +kernel

theorem minimumDrop (p q : Nat) (hp : Minimum G H p) (hq : Minimum G' H q) :
    potential G H p - potential G' H q = 2 ∧ ¬ Step G G' H p q := by
  rw [minimum_unique hp oldExtrema.1, minimum_unique hq newExtrema.1]
  decide +kernel

theorem maximumDrop (p q : Nat) (hp : Maximum G H p) (hq : Maximum G' H q) :
    potential G H p - potential G' H q = 1 ∧ Step G G' H p q := by
  rw [maximum_unique hp oldExtrema.2, maximum_unique hq newExtrema.2]
  decide +kernel

theorem minimumFails : ¬ MinStep G G' H := by
  intro h
  exact (minimumDrop 1 1 oldExtrema.1 newExtrema.1).2
    (h 1 1 oldExtrema.1 newExtrema.1)

theorem refuteMinimum : ¬ MinimumClaim 5 := by
  intro claim
  exact minimumFails (claim G G' H 0 1 2 3 legal)

theorem maximumStep : MaxStep G G' H :=
  fun p q hp hq => (maximumDrop p q hp hq).2

end TraceCounter.Five
