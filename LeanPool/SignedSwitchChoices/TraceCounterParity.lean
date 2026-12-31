/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterParityEven
public import LeanPool.SignedSwitchChoices.TraceCounterParityOdd

/-!
# Every switch path from the pentagon to its complement has odd length

The two tables are closed under all simple switches, with each step
changing colour. There is no bound on path length and no restriction
on edge-list order, intermediate overlap with the target, or revisits.
-/

@[expose] public section
namespace TraceCounter.Five

theorem cyclesDisjoint : ∀ Z ∈ evenCycles, ¬ Painted Z oddCycles := by decide +kernel

theorem distinctColours {X : Graph 5} (e : Painted X evenCycles)
    (o : Painted X oddCycles) : False := by
  obtain ⟨Z,hz,p⟩ := e
  obtain ⟨T,ht,q⟩ := o
  exact cyclesDisjoint Z hz ⟨T,ht,p.symm.trans q⟩

/-- Induct simultaneously on the two possible starting colours. -/
theorem endingOdd {X Y : Graph 5} {k : Nat} (r : SwitchPath X Y k)
    (h : Painted Y oddCycles) :
    (Painted X evenCycles → k % 2 = 1) ∧ (Painted X oddCycles → k % 2 = 0) := by
  induction r with
  | done =>
    exact ⟨fun e => (distinctColours e h).elim, fun _ => rfl⟩
  | step _ sw _ ih =>
    obtain ⟨ev,od⟩ := ih h
    constructor
    · intro e
      have := od (evenSwitch e sw)
      omega
    · intro o
      have := ev (oddSwitch o sw)
      omega

/-- Free permutation of the terminal edge list preserves its colour. -/
theorem pathOdd {k : Nat} (r : Reaches G H k) : k % 2 = 1 := by
  obtain ⟨T,path,q⟩ := r
  have ho : Painted T oddCycles := ⟨H,by simp [oddCycles],q⟩
  exact (endingOdd path ho).1 ⟨G,by simp [evenCycles],.refl _⟩

end TraceCounter.Five
