/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterSwitch

/-!
# The reversible red-to-white case of a two-edge switch

All four switched pairs are absent from the target. Reversing the
switch interchanges the middle two vertex names. The gains and losses
of the discrepancy sets are two-element lists up to permutation.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H : Graph n} {a b c d : Fin n}

private theorem eraseFront {R : Graph n} {x y : Edge n}
    (p : G.Perm (x :: y :: R)) : ((G.erase x).erase y).Perm R := by
  have hx : x ∈ G := p.mem_iff.mpr (List.mem_cons_self ..)
  have tail : (G.erase x).Perm (y :: R) :=
    ((List.perm_cons_erase hx).symm.trans p).cons_inv
  have hy : y ∈ G.erase x := tail.mem_iff.mpr (List.mem_cons_self ..)
  exact ((List.perm_cons_erase hy).symm.trans tail).cons_inv

/-- Reverse the actual list switch, including the order of the two erasures. -/
theorem switchInverse (hg : Simple G) (s : Switch G G' a b c d) :
    Switch G' G a c b d := by
  obtain ⟨R,p,q⟩ := switchSplit s
  obtain ⟨hn,hab,hcd,nac,nbd,_⟩ := s
  have reorder : [a,b,c,d].Perm [a,c,b,d] :=
    List.Perm.cons a (List.Perm.swap c b [d])
  obtain ⟨first,tail⟩ := List.nodup_cons.mp (p.nodup hg.1)
  have removed (e : Edge n) (old : e ∈ G) (away : e ∉ R) : e ∉ G' := by
    intro he
    rcases List.mem_cons.mp (q.mem_iff.mp he) with h | h
    · exact nac (h ▸ old)
    rcases List.mem_cons.mp h with k | k
    · exact nbd (k ▸ old)
    · exact away k
  refine ⟨reorder.nodup hn, q.mem_iff.mpr (List.mem_cons_self ..),
    q.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    removed _ hab (fun h => first (List.mem_cons_of_mem _ h)),
    removed _ hcd (List.nodup_cons.mp tail).1, ?_⟩
  exact p.trans (List.Perm.cons _ (List.Perm.cons _ (eraseFront q).symm))

theorem reverseInstance (h : Instance G G' H a b c d) :
    Instance G' G H a c b d :=
  ⟨h.2.1,h.1,h.2.2.1,(switchChecks h).2.1,switchInverse h.1 h.2.2.2.2⟩

theorem reverseRedWhite (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) : RedWhite G' H a c b d := by
  obtain ⟨_,ac,bd,nab,ncd,_⟩ := (reverseInstance h).2.2.2.2
  obtain ⟨ab,cd,_,acH,_,bdH⟩ := col
  exact ⟨List.mem_filter.mpr ⟨ac,decide_eq_true acH⟩,
    List.mem_filter.mpr ⟨bd,decide_eq_true bdH⟩,
    nab,of_decide_eq_true (List.mem_filter.mp ab).2,
    ncd,of_decide_eq_true (List.mem_filter.mp cd).2⟩

theorem redWhiteOld (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) :
    edge a b ∈ diff G H ∧ edge c d ∈ diff G H ∧ edge a b ≠ edge c d := by
  obtain ⟨_,p,_⟩ := switchSplit h.2.2.2.2
  have first := (List.nodup_cons.mp (p.nodup h.1.1)).1
  exact ⟨List.mem_append_left _ col.1, List.mem_append_left _ col.2.1,
    fun eq => first (by simp [eq])⟩

private theorem entersDiff {e : Edge n} (fresh : e ∈ diff G' H)
    (g : e ∉ G) (t : e ∉ H) : e ∈ red (diff G' H) (diff G H) := by
  have away : e ∉ diff G H := by simp [diff, red, blue, g, t]
  exact List.mem_filter.mpr ⟨fresh,decide_eq_true away⟩

private theorem addedBoth (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) :
    edge a c ∈ red (diff G' H) (diff G H) ∧
    edge b d ∈ red (diff G' H) (diff G H) ∧ edge a c ≠ edge b d := by
  obtain ⟨ac,bd,ne⟩ := redWhiteOld (reverseInstance h) (reverseRedWhite h col)
  obtain ⟨_,_,acG,acH,bdG,bdH⟩ := col
  exact ⟨entersDiff ac acG acH,entersDiff bd bdG bdH,ne⟩

/-- The gain set W contains exactly the two inserted edges, each once. -/
theorem redWhitePerm (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) :
    (red (diff G' H) (diff G H)).Perm [edge a c,edge b d] := by
  obtain ⟨ac,bd,ne⟩ := addedBoth h col
  obtain ⟨ab,cd,_⟩ := redWhiteOld h col
  have distinct : [edge a c,edge b d].Nodup := by simp [ne]
  have nd : (red (diff G' H) (diff G H)).Nodup :=
    List.filter_sublist.nodup (diffNodup h.2.1.1 h.2.2.1.1)
  apply (List.perm_ext_iff_of_nodup nd distinct).mpr
  intro e
  constructor
  · intro he
    have away : e ∉ diff G H := of_decide_eq_true (List.mem_filter.mp he).2
    have changed := (switchToggle h).mem_iff.mp (List.mem_append_left _ he)
    rcases List.mem_cons.mp changed with rfl | rest
    · exact False.elim (away ab)
    rcases List.mem_cons.mp rest with rfl | rest
    · exact False.elim (away cd)
    · exact rest
  · intro he
    rcases List.mem_cons.mp he with rfl | rest
    · exact ac
    · have eq := List.mem_singleton.mp rest
      subst e
      exact bd

theorem redWhiteNew (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) :
    edge a c ∈ red (diff G' H) (diff G H) ∧
    edge b d ∈ red (diff G' H) (diff G H) ∧
    edge a c ≠ edge b d ∧ (red (diff G' H) (diff G H)).length = 2 := by
  obtain ⟨ac,bd,ne⟩ := addedBoth h col
  exact ⟨ac,bd,ne,(redWhitePerm h col).length_eq⟩

theorem redWhiteLostPerm (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) :
    (red (diff G H) (diff G' H)).Perm [edge a b,edge c d] :=
  redWhitePerm (reverseInstance h) (reverseRedWhite h col)

theorem redWhiteLost (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) :
    edge a b ∈ red (diff G H) (diff G' H) ∧
    edge c d ∈ red (diff G H) (diff G' H) ∧
    edge a b ≠ edge c d ∧ (red (diff G H) (diff G' H)).length = 2 :=
  redWhiteNew (reverseInstance h) (reverseRedWhite h col)

theorem redWhiteHalf (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) : half G' H = half G H := by
  have size := switchHalfSize h
  rw [(redWhiteNew h col).2.2.2] at size
  omega

theorem redWhiteStepIff (h : Instance G G' H a b c d)
    (col : RedWhite G H a b c d) (p q : Nat) :
    Step G G' H p q ↔ q ≤ p + 1 := by
  rw [switchStepIff h, (redWhiteNew h col).2.2.2]
  omega

end TraceCounter
