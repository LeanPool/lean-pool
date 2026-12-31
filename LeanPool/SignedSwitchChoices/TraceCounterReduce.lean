/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterFlip

/-!
# Reducing an alternating three-edge segment with an unchanged chord

The chord is either absent in both graphs or present in both. In the
first case switch at the source. In the second case switch at the target
and undo that switch at the end of the lifted path.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H : Graph n} {a b c d : Fin n} {k : Nat}

private theorem reversePath (r : SwitchPath G H k) (sg : Simple G) :
    SwitchPath H G k := by
  induction r with
  | done => exact .done _
  | @step A B T u v w x j sb sw _ ih =>
    have last : SwitchPath B A 1 := .step sg (switchInverse sg sw) (.done A)
    exact (ih sb).trans last

/-- Reversal includes a zero-step change of the terminal enumeration. -/
theorem Reaches.symm (r : Reaches G H k) (sg : Simple G) : Reaches H G k := by
  obtain ⟨T,path,perm⟩ := r
  exact (Reaches.ofPath (reversePath path sg)).permLeft perm

private theorem swapDifference (A B : Graph n) : (diff A B).Perm (diff B A) :=
  List.perm_append_comm

/-- Among the toggled pairs, the ones outside the old difference are
exactly the new discrepancy edges. -/
private theorem gainsOnly {A B : Graph n} (ha : A.Nodup) (hb : B.Nodup) :
    (red (diff A B) B).Perm (red A B) := by
  have l : (red (diff A B) B).Nodup :=
    List.filter_sublist.nodup (diffNodup ha hb)
  have r : (red A B).Nodup := List.filter_sublist.nodup ha
  apply (List.perm_ext_iff_of_nodup l r).mpr
  intro e
  by_cases h : e ∈ B <;> simp [red, diff, blue, h]

private theorem switchShort (h : Instance G G' H a b c d)
    (one : (red [edge a b,edge c d,edge a c,edge b d] (diff G H)).length = 1) :
    (diff G' H).length + 2 = (diff G H).length := by
  have s := gainsOnly (diffNodup h.2.1.1 h.2.2.1.1) (diffNodup h.1.1 h.2.2.1.1)
  have t := redPerm (switchToggle h) (List.Perm.refl (diff G H))
  have gain : (red (diff G' H) (diff G H)).length = 1 :=
    (s.symm.trans t).length_eq.trans one
  have size := switchDiffSize h
  rw [gain] at size
  omega

/-- Replace a red-blue-red segment by its chord. The reduced pair
is simple and has equal degrees. A path between the reduced graphs
lifts at a cost of one switch, including for a path of length zero. -/
theorem reduceThree (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hn : [a,b,c,d].Nodup) (ab : edge a b ∈ red G H)
    (bc : edge b c ∈ blue G H) (cd : edge c d ∈ red G H)
    (ad : edge a d ∉ diff G H) :
    ∃ X Y : Graph n, Simple X ∧ Simple Y ∧ SameDegrees X Y ∧
      (diff X Y).length + 2 = (diff G H).length ∧
      ∀ k, Reaches X Y k → Reaches G H (k+1) := by
  have hab : edge a b ∈ G ∧ edge a b ∉ H := by simpa [red] using ab
  have hbc : edge b c ∈ H ∧ edge b c ∉ G := by simpa [blue, red] using bc
  have hdc : edge d c ∈ G ∧ edge d c ∉ H := by
    rw [edge_comm d c]
    simpa [red] using cd
  have dab : edge a b ∈ diff G H := (discrepancy _).mpr (Or.inl hab)
  have dbc : edge b c ∈ diff G H := (discrepancy _).mpr (Or.inr hbc)
  have ddc : edge d c ∈ diff G H := (discrepancy _).mpr (Or.inl hdc)
  have first : [a,b,d,c].Nodup :=
    (List.Perm.cons a (List.Perm.cons b (List.Perm.swap d c []))).nodup hn
  by_cases chord : edge a d ∈ G
  · have chordH : edge a d ∈ H := by
      apply Classical.byContradiction
      intro h
      exact ad ((discrepancy _).mpr (Or.inl ⟨chord,h⟩))
    have second : [a,d,b,c].Nodup :=
      (List.Perm.cons a (List.Perm.swap d b [c])).nodup first
    let Y := flip H [edge a d,edge b c,edge a b,edge d c]
    have sw : Switch H Y a d b c :=
      switchFlip sh (.refl _) chordH hbc.1 hab.2 hdc.2 second
    have sy := simpleSwitched sh sw
    have h : Instance H Y G a d b c := ⟨sh,sy,sg,fun v => (hd v).symm,sw⟩
    have dy := (switchChecks h).2.1
    refine ⟨G,Y,sg,sy,fun v => (dy v).symm,?_,?_⟩
    · rw [(swapDifference G Y).length_eq, (swapDifference G H).length_eq]
      apply switchShort h
      have perm := swapDifference G H
      have u := perm.mem_iff.mp dab
      have v := perm.mem_iff.mp dbc
      have w := perm.mem_iff.mp ddc
      have z : edge a d ∉ diff H G := fun m => ad (perm.mem_iff.mpr m)
      simp [red, u, v, w, z]
    · intro j path
      exact path.trans (Reaches.single sy (switchInverse sh sw))
  · let X := flip G [edge a b,edge d c,edge a d,edge b c]
    have sw : Switch G X a b d c :=
      switchFlip sg (.refl _) hab.1 hdc.1 chord hbc.2 first
    have sx := simpleSwitched sg sw
    have h : Instance G X H a b d c := ⟨sg,sx,sh,hd,sw⟩
    refine ⟨X,H,sx,sh,(switchChecks h).2.1,?_,?_⟩
    · exact switchShort h (by simp [red, dab, dbc, ddc, ad])
    · intro j path
      rw [Nat.add_comm j 1]
      exact (Reaches.single sg sw).trans path

end TraceCounter
