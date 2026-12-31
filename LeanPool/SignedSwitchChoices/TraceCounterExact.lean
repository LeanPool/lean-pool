/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterParity

/-!
# An exact-length obstruction to Lemma 8

Page 631 prescribes a length for a supplied partition that need not be
maximum. In the complementary five-cycle example an entire parity class
is impossible. The same numerical value remains an upper bound.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat}

/-- Existence part only, without any computational complexity claim. -/
def ExactLengthClaim (n : Nat) : Prop :=
  ∀ (G H : Graph n) (P : List (Walk n)),
    Simple G → Simple H → SameDegrees G H → Partition G H P →
    ∃ k, Reaches G H k ∧ k + P.length = half G H

theorem exactBelowFive (hn : n < 5) : ExactLengthClaim n := by
  intro G H P sg sh hd hp
  have m : Maximum G H P.length := by
    refine ⟨⟨P,hp,rfl⟩,?_⟩
    intro Q hq
    exact Nat.le_of_eq (smallUnique (by omega) sg sh hq hp)
  obtain ⟨k,d,e⟩ := exactDistance sg sh hd m
  exact ⟨k,d.1,e⟩

namespace Five

theorem exactFailure :
    Simple G ∧ Simple H ∧ SameDegrees G H ∧
    Partition G H [joined] ∧ half G H = 5 ∧
    Maximum G H 2 ∧ Distance G H 3 ∧ ¬ Reaches G H 4 := by
  have sg := legal.1
  have sh := legal.2.2.1
  have hd := legal.2.2.2.1
  refine ⟨sg,sh,hd,oldSingle,values.1,oldExtrema.2,?_,?_⟩
  · apply (distanceIff sg sh hd oldExtrema.2 _).mpr
    rw [values.1]
  · intro z
    have := pathOdd z
    omega

end Five

open Five in
theorem lemmaEightSharp : (¬ ExactLengthClaim 5) ∧ ∀ n, n < 5 → ExactLengthClaim n := by
  refine ⟨?_,fun _ h => exactBelowFive h⟩
  intro claim
  obtain ⟨sg,sh,hd,t,size,_,_,bad⟩ := exactFailure
  obtain ⟨k,r,e⟩ := claim G H [joined] sg sh hd t
  change k + 1 = _ at e
  have eq : k = 4 := by omega
  exact bad (eq ▸ r)

end TraceCounter
