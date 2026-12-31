/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterFlipCore

/-!
# Switch paths up to enumeration of the last graph

The empty path literally ends at its source. Reaches allows the terminal
edge list to be permuted for free. On every nonempty path the final
switch itself can output the requested enumeration.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H H' T : Graph n} {a b c d : Fin n} {k l p : Nat}

/-- Exactly k switches take G to a graph whose edge list is a permutation of H. -/
def Reaches (G H : Graph n) (k : Nat) : Prop :=
  ∃ T, SwitchPath G T k ∧ T.Perm H

theorem switchPermLeft (s : Switch G H a b c d) (q : G.Perm G') :
    Switch G' H a b c d := by
  obtain ⟨hn,hab,hcd,nac,nbd,r⟩ := s
  have tail := (q.erase (edge a b)).erase (edge c d)
  exact ⟨hn, q.mem_iff.mp hab, q.mem_iff.mp hcd, fun h => nac (q.mem_iff.mpr h),
    fun h => nbd (q.mem_iff.mpr h), r.trans ((tail.cons _).cons _)⟩

theorem switchPermRight (s : Switch G H a b c d) (q : H.Perm H') :
    Switch G H' a b c d := by
  obtain ⟨hn,hab,hcd,nac,nbd,r⟩ := s
  exact ⟨hn,hab,hcd,nac,nbd,q.symm.trans r⟩

theorem SwitchPath.trans (r : SwitchPath G H k) (s : SwitchPath H T l) :
    SwitchPath G T (k+l) := by
  induction r with
  | done => simpa using s
  | step sg sw _ ih =>
    rw [Nat.succ_add]
    exact .step sg sw (ih s)

theorem SwitchPath.permLast (r : SwitchPath G H k) (q : H.Perm H') (pos : 0 < k) :
    SwitchPath G H' k := by
  induction r with
  | done => omega
  | @step G G' H a b c d k sg sw tail ih =>
    by_cases z : k = 0
    · subst k
      cases tail
      exact .step (simplePerm sg q) (switchPermRight sw q) (.done _)
    · exact .step sg sw (ih q (by omega))

theorem Reaches.ofPath (r : SwitchPath G H k) : Reaches G H k :=
  ⟨H,r,.refl _⟩

theorem Reaches.zero (q : G.Perm H) : Reaches G H 0 :=
  ⟨G,.done G,q⟩

theorem reachesZero : Reaches G H 0 ↔ G.Perm H := by
  refine ⟨?_, Reaches.zero⟩
  rintro ⟨T,r,q⟩
  cases r
  exact q

theorem Reaches.toPath (r : Reaches G H k) (pos : 0 < k) : SwitchPath G H k := by
  obtain ⟨T,t,q⟩ := r
  exact t.permLast q pos

theorem Reaches.permLeft (r : Reaches G H k) (q : G.Perm G') : Reaches G' H k := by
  obtain ⟨T,t,u⟩ := r
  cases t with
  | done => exact .zero (q.symm.trans u)
  | step sg sw tail => exact ⟨_,.step sg (switchPermLeft sw q) tail,u⟩

theorem Reaches.permRight (r : Reaches G H k) (q : H.Perm H') : Reaches G H' k := by
  obtain ⟨T,t,u⟩ := r
  exact ⟨T,t,u.trans q⟩

theorem Reaches.perm (r : Reaches G H k) (s : G.Perm G') (t : H.Perm H') :
    Reaches G' H' k :=
  (r.permLeft s).permRight t

theorem Reaches.trans (r : Reaches G H k) (s : Reaches H T l) : Reaches G T (k+l) := by
  obtain ⟨A,t,q⟩ := r
  obtain ⟨B,u,v⟩ := s.permLeft q.symm
  exact ⟨B,t.trans u,v⟩

private theorem orderedPair (ne : a ≠ b) : (edge a b).1.val < (edge a b).2.val := by
  unfold edge
  split
  · exact Nat.lt_of_le_of_ne ‹_› (fun h => ne (Fin.ext h))
  · exact Nat.lt_of_not_ge ‹_›

private theorem separated (ab : a ≠ b) (ad : a ≠ d) : edge a c ≠ edge b d := by
  intro eq
  have inc : (edge a c).1 = a ∨ (edge a c).2 = a := by
    unfold edge
    split <;> simp
  rw [eq] at inc
  unfold edge at inc
  split at inc
  · exact inc.elim (fun h => ab h.symm) (fun h => ad h.symm)
  · exact inc.elim (fun h => ad h.symm) (fun h => ab h.symm)

/-- A legal switch from a simple graph automatically has a simple result. -/
theorem simpleSwitched (sg : Simple G) (s : Switch G H a b c d) : Simple H := by
  obtain ⟨hn,_,_,nac,nbd,r⟩ := s
  obtain ⟨na,tail⟩ := List.nodup_cons.mp hn
  have nb := (List.nodup_cons.mp tail).1
  have ab : a ≠ b := fun h => na (by simp [h])
  have ac : a ≠ c := fun h => na (by simp [h])
  have ad : a ≠ d := fun h => na (by simp [h])
  have bd : b ≠ d := fun h => nb (by simp [h])
  let R := (G.erase (edge a b)).erase (edge c d)
  have sub : R ⊆ G := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have nd : R.Nodup := (sg.1.erase _).erase _
  have left : edge a c ∉ R := fun h => nac (sub h)
  have right : edge b d ∉ R := fun h => nbd (sub h)
  have neq : edge a c ≠ edge b d := separated ab ad
  refine simplePerm ?_ r.symm
  refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨right,nd⟩⟩, ?_⟩
  · exact fun h => (List.mem_cons.mp h).elim neq left
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact orderedPair ac
    rcases List.mem_cons.mp he with rfl | he
    · exact orderedPair bd
    · exact sg.2 e (sub he)

theorem Reaches.single (sg : Simple G) (sw : Switch G H a b c d) : Reaches G H 1 :=
  .ofPath (.step (simpleSwitched sg sw) sw (.done H))

/-- Enumeration-invariant form of the path lower bound. -/
theorem Reaches.lower (r : Reaches G H k) (sg : Simple G) (sh : Simple H)
    (hd : SameDegrees G H) (m : Maximum G H p) : potential G H p ≤ (k : Int) := by
  by_cases pos : 0 < k
  · exact pathLower (r.toPath pos) sg sh hd m
  have z : k = 0 := by omega
  subst k
  have q := reachesZero.mp r
  have empty : diff G H = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e
    simp [discrepancy,q.mem_iff]
  simp [potential,half,empty]

end TraceCounter
