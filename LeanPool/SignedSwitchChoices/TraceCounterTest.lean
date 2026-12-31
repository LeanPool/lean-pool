/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCommon

/-!
# Detecting a shortest first switch by extremal trail membership

For a two-for-two discrepancy change, no numerical distance or
comparison between numbers of circuits occurs in the final test.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G X H : Graph n} {a b c d : Fin n}
  {p q r : Nat} {e f u v : Edge n}

/-- With a legal switch G to X understood, can that step start a
shortest path to H? The remainder is not assumed shortest. -/
def FirstStep (G X H : Graph n) : Prop :=
  ∃ k, Reaches X H k ∧ Distance G H (k + 1)

theorem firstStepIff (h : Instance G X H a b c d)
    (m : Maximum G H p) (t : Maximum X H q) :
    FirstStep G X H ↔ q + 1 = p + (red (diff X H) (diff G H)).length := by
  have g := h
  obtain ⟨sg,sx,sh,hd,_⟩ := h
  have hx := (switchChecks g).2.1
  have halfSize := switchHalfSize g
  constructor
  · rintro ⟨k,l,d⟩
    have eq := (distanceIff sg sh hd m _).mp d
    have low := l.lower sx sh hx t
    unfold potential at low
    have step := (switchStepIff g p q).mp (lemmaSix g _ _ m t)
    omega
  · intro eq
    obtain ⟨k,l,e⟩ := exactDistance sx sh hx t
    exact ⟨k,l.1,(distanceIff sg sh hd m _).mpr (by omega)⟩

theorem pairTest (h : Instance G X H a b c d)
    (lost : (red (diff G H) (diff X H)).Perm [e,f])
    (gain : (red (diff X H) (diff G H)).Perm [u,v]) :
    FirstStep G X H ↔ CanShare G H e f ∧ ¬ CanShare X H u v := by
  have hx := (switchChecks h).2.1
  obtain ⟨p,m⟩ := maximumExists h.1 h.2.2.1 h.2.2.2.1
  obtain ⟨q,t⟩ := maximumExists h.2.1 h.2.2.1 hx
  obtain ⟨j,c⟩ := commonExists G X H
  obtain ⟨s,s'⟩ := pairExcess h.1 h.2.2.1 h.2.2.2.1 m c lost
  obtain ⟨r,r'⟩ := pairExcess h.2.1 h.2.2.1 hx t c.swap gain
  have small : p = j+1 ∨ p = j+2 := Or.imp s.mp s'.mp (Classical.em _)
  have big : q = j+1 ∨ q = j+2 := Or.imp r.mp r'.mp (Classical.em _)
  have size : (red (diff X H) (diff G H)).length = 2 := gain.length_eq
  rw [firstStepIff h m t, s, r']
  omega

theorem redWhiteTest (h : Instance G X H a b c d) (w : RedWhite G H a b c d) :
    FirstStep G X H ↔ CanShare G H (edge a b) (edge c d) ∧
      ¬ CanShare X H (edge a c) (edge b d) :=
  pairTest h (redWhiteLostPerm h w) (redWhitePerm h w)

theorem sharedRange (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (c : CommonMaximum G X H r) :
    r ≤ p ∧ p ≤ r + (red (diff G H) (diff X H)).length := by
  obtain ⟨P,hp,rfl⟩ := m.1
  obtain ⟨Q,hq,rfl⟩ := c.1
  obtain ⟨R,u,t⟩ := commonTrim X hp
  have b := c.2 R u
  exact ⟨(compareFamily sg sh hd m hq.1).1,by omega⟩

theorem smallLoss (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (c : CommonMaximum G X H r)
    (l : (red (diff G H) (diff X H)).length ≤ 1) :
    p = r + (red (diff G H) (diff X H)).length := by
  obtain ⟨lo,hi⟩ := sharedRange sg sh hd m c
  by_cases z : red (diff G H) (diff X H) = []
  · rw [z] at hi ⊢
    simp only [List.length_nil] at hi ⊢
    omega
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ z
  have a := (commonBounds sg sh hd m c he).1
  omega

theorem fourChanges (h : Instance G X H a b c d) :
    (red (diff G H) (diff X H)).length +
    (red (diff X H) (diff G H)).length = 4 := by
  have a := switchDiffSize h
  have b := switchDiffSize (reverseInstance h)
  omega

/-- Correcting at least three of the four discrepancies. -/
theorem manyLostTest (h : Instance G X H a b c d)
    (w : (red (diff X H) (diff G H)).length ≤ 1) :
    FirstStep G X H ↔ OneBlock G X H := by
  have hx := (switchChecks h).2.1
  obtain ⟨p,m⟩ := maximumExists h.1 h.2.2.1 h.2.2.2.1
  obtain ⟨q,t⟩ := maximumExists h.2.1 h.2.2.1 hx
  obtain ⟨j,c⟩ := commonExists G X H
  have s := smallLoss h.2.1 h.2.2.1 hx t c.swap w
  have nz : red (diff G H) (diff X H) ≠ [] := by
    intro k
    have z := fourChanges h
    rw [k,List.length_nil] at z
    omega
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ nz
  rw [firstStepIff h m t, oneBlockIff h.1 h.2.2.1 h.2.2.2.1 m c he]
  omega

/-- Adding at least three new discrepancies requires an exact gain of
three over the best family in the common part. -/
theorem manyGainedTest (h : Instance G X H a b c d)
    (w : 3 ≤ (red (diff X H) (diff G H)).length)
    (c : CommonMaximum G X H r) (t : Maximum X H q) :
    FirstStep G X H ↔ q = r + 3 := by
  obtain ⟨p,m⟩ := maximumExists h.1 h.2.2.1 h.2.2.2.1
  have z := fourChanges h
  have u := smallLoss h.1 h.2.2.1 h.2.2.2.1 m c (by omega)
  rw [firstStepIff h m t]
  omega

end TraceCounter
