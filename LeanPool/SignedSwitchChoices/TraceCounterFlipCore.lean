/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCorrection

/-!
# Flipping an edge set

Lists enumerate unordered edges in arbitrary order. We compare graph
enumerations by permutation, never by the order in which a filtration
happens to produce the surviving edges.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H H' U V : Graph n} {a b c d : Fin n}

/-- The symmetric difference of the edge lists G and U. -/
def flip (G U : Graph n) : Graph n := diff G U

theorem flipMem (e : Edge n) :
    e ∈ flip G U ↔ (e ∈ G ∧ e ∉ U) ∨ (e ∈ U ∧ e ∉ G) :=
  discrepancy e

theorem simplePerm (sg : Simple G) (p : G.Perm H) : Simple H :=
  ⟨p.nodup sg.1, fun e he => sg.2 e (p.mem_iff.mpr he)⟩

theorem simpleFlip (sg : Simple G) (su : Simple U) : Simple (flip G U) :=
  simpleDiff sg su

theorem redPerm (p : G.Perm G') (q : H.Perm H') : (red G H).Perm (red G' H') := by
  have eq : (fun e : Edge n => decide (e ∉ H)) = (fun e : Edge n => decide (e ∉ H')) := by
    funext e
    simp only [q.mem_iff]
  unfold red
  rw [eq]
  exact p.filter _

theorem flipPerm (p : G.Perm G') (q : U.Perm V) :
    (flip G U).Perm (flip G' V) :=
  (redPerm p q).append (redPerm q p)

theorem flipNil (G : Graph n) : flip G [] = G := by
  simp [flip, diff, red, blue]

theorem flipDiff (hg : G.Nodup) (hh : H.Nodup) : (flip G (diff G H)).Perm H := by
  unfold flip
  apply (List.perm_ext_iff_of_nodup (diffNodup hg (diffNodup hg hh)) hh).mpr
  intro e
  by_cases g : e ∈ G <;> by_cases h : e ∈ H <;> simp [discrepancy, g, h]

/-- Consecutive flips cancel their common edges, irrespective of order. -/
theorem flipFlip (hg : G.Nodup) (hu : U.Nodup) (hv : V.Nodup) :
    (flip (flip G U) V).Perm (flip G (diff U V)) := by
  unfold flip
  apply (List.perm_ext_iff_of_nodup (diffNodup (diffNodup hg hu) hv)
    (diffNodup hg (diffNodup hu hv))).mpr
  intro e
  by_cases g : e ∈ G <;> by_cases u : e ∈ U <;> by_cases v : e ∈ V <;>
    simp [discrepancy, g, u, v]

/-- The four toggled pairs can be supplied in any order. The absence
of duplicates in G matters because a switch erases each old pair once. -/
theorem switchFlipNodup (hg : G.Nodup)
    (p : U.Perm [edge a b, edge c d, edge a c, edge b d])
    (hab : edge a b ∈ G) (hcd : edge c d ∈ G)
    (nac : edge a c ∉ G) (nbd : edge b d ∉ G) (hn : [a,b,c,d].Nodup) :
    Switch G (flip G U) a b c d := by
  have added : (blue G U).Perm [edge a c, edge b d] := by
    have m := p.filter (fun e : Edge n => decide (e ∉ G))
    simpa [blue, red, hab, hcd, nac, nbd] using m
  have kept : (red G U).Perm ((G.erase (edge a b)).erase (edge c d)) := by
    unfold red
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hg)
      ((hg.erase (edge a b)).erase (edge c d))).mpr
    intro e
    rw [(hg.erase (edge a b)).mem_erase_iff, hg.mem_erase_iff]
    by_cases mem : e ∈ G
    · have ac : e ≠ edge a c := fun eq => nac (eq ▸ mem)
      have bd : e ≠ edge b d := fun eq => nbd (eq ▸ mem)
      simp [p.mem_iff, mem, ac, bd, and_comm]
    · simp [mem]
  exact ⟨hn,hab,hcd,nac,nbd,List.perm_append_comm.trans (added.append kept)⟩

theorem switchFlip (sg : Simple G)
    (p : U.Perm [edge a b, edge c d, edge a c, edge b d])
    (hab : edge a b ∈ G) (hcd : edge c d ∈ G)
    (nac : edge a c ∉ G) (nbd : edge b d ∉ G) (hn : [a,b,c,d].Nodup) :
    Switch G (flip G U) a b c d :=
  switchFlipNodup sg.1 p hab hcd nac nbd hn

end TraceCounter
