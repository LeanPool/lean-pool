/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterBounds

/-!
# Four vertices disprove the extra gain in Case 1

Vertices a, b, c, d are numbered 0, 1, 2, 3. The old, new and
target graphs are the three perfect matchings. The strengthened
inequality fails for every choice of maximizing partition. Equation
(1) of Lemma 6 is satisfied.
-/

@[expose] public section
namespace TraceCounter.Four

/-- The initial perfect matching with edges 01 and 23. -/
def G : Graph 4 := [(0,1),(2,3)]
/-- The perfect matching with edges 02 and 13 after the switch. -/
def G' : Graph 4 := [(0,2),(1,3)]
/-- The target perfect matching with edges 03 and 12. -/
def H : Graph 4 := [(0,3),(1,2)]

/-- The closed trail 0, 1, 2, 3, 0 alternating between the initial and target matchings. -/
def oldWalk : Walk 4 := ⟨0,[1,2,3]⟩
/-- The closed trail 0, 2, 1, 3, 0 alternating between the switched and target matchings. -/
def newWalk : Walk 4 := ⟨0,[2,1,3]⟩

theorem legal : Instance G G' H 0 1 2 3 := by decide +kernel

theorem degrees : Checks G G' H := by decide +kernel

theorem colours : RedWhite G H 0 1 2 3 ∧
    edge (n := 4) 0 2 ∈ red G' H ∧ edge (n := 4) 1 3 ∈ red G' H := by
  unfold RedWhite
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> decide +kernel

theorem oldPartition : Partition G H [oldWalk] := by decide +kernel
theorem newPartition : Partition G' H [newWalk] := by decide +kernel

theorem oldExtrema : Minimum G H 1 ∧ Maximum G H 1 :=
  extremes ⟨[oldWalk],oldPartition,rfl⟩ ⟨[oldWalk],oldPartition,rfl⟩
    (by decide +kernel) (by decide +kernel)

theorem newExtrema : Minimum G' H 1 ∧ Maximum G' H 1 :=
  extremes ⟨[newWalk],newPartition,rfl⟩ ⟨[newWalk],newPartition,rfl⟩
    (by decide +kernel) (by decide +kernel)

/-- Even choosing another optimum cannot avoid the same-trail branch. -/
theorem sameTrail (P : List (Walk 4)) (h : Partition G' H P) :
    P.length = 1 ∧ Together P (edge 0 2) (edge 1 3) :=
  forcedTogether h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem gainFails (p q : Nat) (hp : Maximum G H p) (hq : Maximum G' H q) :
    p = q ∧ ¬ (q+1 ≤ p) := by
  rw [maximum_unique hp oldExtrema.2, maximum_unique hq newExtrema.2]
  decide

theorem refuteGain : ¬ GainClaim 4 := by
  intro claim
  have together := sameTrail [newWalk] newPartition
  have wrong := claim G G' H 0 1 2 3 1 1 legal colours.1
    oldExtrema.2 newExtrema.2 ⟨[newWalk],newPartition,together⟩
  exact (gainFails 1 1 oldExtrema.2 newExtrema.2).2 wrong

theorem values : half G H = 2 ∧ half G' H = 2 ∧
    potential G H 1 = 1 ∧ potential G' H 1 = 1 := by decide +kernel

theorem maximumStep : MaxStep G G' H :=
  maxStep_of oldExtrema.2 newExtrema.2 (by decide +kernel)

end TraceCounter.Four
