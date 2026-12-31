/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterExact
public import LeanPool.SignedSwitchChoices.TraceCounterPadding
public import LeanPool.SignedSwitchChoices.TraceCounterTest

/-!
# Exact switch lengths and a one-step criterion

The comparison with Lemma 8 concerns existence at the literal length.
The running time of an algorithm is a separate question.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H : Graph n} {p q : Nat}

/-- The descent step of Lemma 7 requires distinct edge sets. -/
theorem descent (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (ne : ¬ G.Perm H) (m : Maximum G H p) :
    ∃ (X : Graph n) (a b c d : Fin n) (q : Nat),
      Instance G X H a b c d ∧ Maximum X H q ∧
      potential G H p = potential X H q + 1 := by
  obtain ⟨k,path,eq,_⟩ := shortestPath sg sh hd ne m
  cases path with
  | done => exact False.elim (ne (.refl _))
  | @step _ X _ a b c d j sx sw tail =>
    have h : Instance G X H a b c d := ⟨sg,sx,sh,hd,sw⟩
    obtain ⟨q,t⟩ := maximumExists sx sh (switchChecks h).2.1
    have lo := pathLower tail sx sh (switchChecks h).2.1 t
    have step := lemmaSix h _ _ m t
    refine ⟨X,a,b,c,d,q,h,t,?_⟩
    unfold Step at step
    unfold potential at step lo ⊢
    omega

/-- On five vertices the entire set of lengths for the two complementary
cycles has a closed form, even with unrestricted intermediate graphs. -/
theorem Five.lengths (k : Nat) : Reaches Five.G Five.H k ↔ 3 ≤ k ∧ k % 2 = 1 := by
  obtain ⟨sg,_,_,_,_,_,d,_⟩ := Five.exactFailure
  constructor
  · exact fun r => ⟨d.2 k r,Five.pathOdd r⟩
  · rintro ⟨lo,odd⟩
    have a := d.1.pad sg (by decide) ((k-3)/2)
    rwa [show 3 + 2*((k-3)/2) = k by omega] at a

end TraceCounter
