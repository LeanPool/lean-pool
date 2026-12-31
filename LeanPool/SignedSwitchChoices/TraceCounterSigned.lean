/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterLift

/-!
# Signed switch decompositions

An instruction carries four distinct labels but no state precondition.
A list represents the net difference if the two sides of the formal
edge equation agree as multisets. This ignores the order of application,
all intermediate graphs and whether a move is currently legal.
-/

@[expose] public section
namespace TraceCounter

/-- A formal switch on four distinct vertices with legality checked separately. -/
structure Move (n : Nat) where
  /-- The endpoint a shared by the removal pair ab and the insertion pair ac. -/
  a : Fin n
  /-- The endpoint b shared by the removal pair ab and the insertion pair bd. -/
  b : Fin n
  /-- The endpoint c shared by the removal pair cd and the insertion pair ac. -/
  c : Fin n
  /-- The endpoint d shared by the removal pair cd and the insertion pair bd. -/
  d : Fin n
  /-- The four vertex labels of the switch are pairwise distinct. -/
  distinct : [a,b,c,d].Nodup

variable {n : Nat} {G X H : Graph n} {m : Move n} {L K : List (Move n)}

/-- The two edges ab and cd specified for removal by the switch. -/
def Move.remove (m : Move n) : Graph n := [edge m.a m.b, edge m.c m.d]
/-- The two edges ac and bd specified for insertion by the switch. -/
def Move.add (m : Move n) : Graph n := [edge m.a m.c, edge m.b m.d]

/-- The sum of the signed matchings is 1_H minus 1_G, with multiplicities. -/
def Represents (G H : Graph n) (L : List (Move n)) : Prop :=
  (L.flatMap Move.add ++ G).Perm (L.flatMap Move.remove ++ H)

/-- Enabled exactly when both deletions are present and insertions absent. -/
def Move.ok (G : Graph n) (m : Move n) : Bool :=
  G.contains (edge m.a m.b) && G.contains (edge m.c m.d) &&
    !G.contains (edge m.a m.c) && !G.contains (edge m.b m.d)

theorem Move.ok_iff : Move.ok G m = true ↔
    edge m.a m.b ∈ G ∧ edge m.c m.d ∈ G ∧ edge m.a m.c ∉ G ∧ edge m.b m.d ∉ G := by
  simp [Move.ok, and_assoc]

/-- The output formula is used only with a proof of legality. -/
def Move.fire (m : Move n) (G : Graph n) : Graph n :=
  m.add ++ (G.erase (edge m.a m.b)).erase (edge m.c m.d)

theorem Move.toSwitch (h : Move.ok G m = true) :
    Switch G (m.fire G) m.a m.b m.c m.d := by
  obtain ⟨u,v,w,x⟩ := Move.ok_iff.mp h
  exact ⟨m.distinct,u,v,w,x,List.Perm.refl _⟩

theorem Move.balance (h : Switch G X m.a m.b m.c m.d) :
    (m.add ++ G).Perm (m.remove ++ X) := by
  obtain ⟨U,u,v⟩ := switchSplit h
  change G.Perm (m.remove ++ U) at u
  change X.Perm (m.add ++ U) at v
  apply (List.Perm.append_left m.add u).trans
  apply List.Perm.trans _ (List.Perm.append_left m.remove v.symm)
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right U

private theorem permuteFront (A B C : Graph n) :
    (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right C

theorem representsStep (s : Switch G X m.a m.b m.c m.d) :
    Represents G H (m :: L) ↔ Represents X H L := by
  have p : (m.remove ++ (L.flatMap Move.add ++ X)).Perm
      (m.add ++ (L.flatMap Move.add ++ G)) :=
    (permuteFront _ _ _).trans
      ((List.Perm.append_left _ (Move.balance (m := m) s).symm).trans
        (permuteFront _ _ _))
  unfold Represents
  rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
      ← List.perm_append_left_iff m.remove (l₁ := L.flatMap Move.add ++ X)]
  exact ⟨fun h => p.trans h,fun h => p.symm.trans h⟩

theorem representsPerm (e : L.Perm K) (h : Represents G H L) : Represents G H K :=
  ((List.Perm.flatMap_right Move.add e).symm.append_right G).trans
    (h.trans ((List.Perm.flatMap_right Move.remove e).append_right H))

/-- Any legal path yields an algebraic expression of the same size. -/
theorem representsOfPath {k : Nat} (r : SwitchPath G X k) (e : X.Perm H) :
    ∃ L, Represents G H L ∧ L.length = k := by
  induction r with
  | done G => exact ⟨[],e,rfl⟩
  | @step G Y Z a b c d l _ s _ ih =>
    obtain ⟨K,u,lk⟩ := ih e
    let m : Move n := ⟨a,b,c,d,s.1⟩
    exact ⟨m::K,(representsStep (m := m) s).mpr u,by simp [lk]⟩

theorem representsOfReach {k : Nat} (r : Reaches G H k) :
    ∃ L, Represents G H L ∧ L.length = k := by
  obtain ⟨X,t,e⟩ := r
  exact representsOfPath t e

theorem signedSize (L : List (Move n)) :
    (L.flatMap Move.add).length = 2 * L.length ∧
    (L.flatMap Move.remove).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have add : a.add.length = 2 := rfl
    have sub : a.remove.length = 2 := rfl
    omega

theorem Represents.size (s : Represents G H L) : G.length = H.length := by
  have h := s.length_eq
  rw [List.length_append,List.length_append] at h
  have := signedSize L
  omega

end TraceCounter
