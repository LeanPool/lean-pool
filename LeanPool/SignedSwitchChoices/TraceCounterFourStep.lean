/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterPeel

/-!
# The zero-edge and four-edge bases for switch distance

In a nonempty balanced discrepancy, extract a trail starting in red.
If there are only four edges, this trail exhausts the discrepancy.
Its cyclic order a,b,d,c gives exactly the switch ab,cd to ac,bd.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G H : Graph n} {a b c d : Fin n}

theorem emptyStep (sg : Simple G) (sh : Simple H) (size : (diff G H).length = 0) :
    Reaches G H 0 := by
  have p := flipDiff sg.1 sh.1
  rw [List.length_eq_zero_iff.mp size, flipNil] at p
  exact Reaches.zero p

private theorem endsDiffer (sg : Simple G) (mem : edge a b ∈ G) : a ≠ b := by
  intro eq
  have h := sg.2 _ mem
  rw [eq] at h
  simp [edge] at h

private theorem switchPattern (sg : Simple G) (sh : Simple H)
    (perm : (diff G H).Perm [edge a b,edge b d,edge d c,edge c a])
    (alt : pairs (red G H) (blue G H) [edge a b,edge b d,edge d c,edge c a] = true) :
    Switch G H a b c d := by
  rw [edge_comm d c, edge_comm c a] at perm alt
  have colours :
      (edge a b ∈ red G H ∧ edge b d ∈ blue G H) ∧
      (edge c d ∈ red G H ∧ edge a c ∈ blue G H) := by
    simpa [pairs] using alt
  have hab := (List.mem_filter.mp colours.1.1).1
  have hbd := (List.mem_filter.mp colours.1.2).1
  have hcd := (List.mem_filter.mp colours.2.1).1
  have hac := (List.mem_filter.mp colours.2.2).1
  have nac : edge a c ∉ G := of_decide_eq_true (List.mem_filter.mp colours.2.2).2
  have nbd : edge b d ∉ G := of_decide_eq_true (List.mem_filter.mp colours.1.2).2
  have ab := endsDiffer sg hab
  have cd := endsDiffer sg hcd
  have ac := endsDiffer sh hac
  have bd := endsDiffer sh hbd
  have ad : a ≠ d := by
    intro eq
    subst d
    rw [edge_comm b a] at nbd
    exact nbd hab
  have bc : b ≠ c := by
    intro eq
    subst c
    exact nac hab
  have hn : [a,b,c,d].Nodup := by simp [ab,ac,ad,bc,bd,cd]
  have order : (diff G H).Perm [edge a b,edge c d,edge a c,edge b d] :=
    perm.trans (List.Perm.cons (edge a b)
      (List.perm_append_comm (l₁ := [edge b d]) (l₂ := [edge c d,edge a c])))
  exact switchPermRight (switchFlip sg order hab hcd nac nbd hn) (flipDiff sg.1 sh.1)

/-- A discrepancy of size four determines an actual legal switch,
with the specified enumeration of H as its result. -/
theorem fourSwitch (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (size : (diff G H).length = 4) : ∃ a b c d, Switch G H a b c d := by
  obtain ⟨W,nd,alt⟩ := extractTrail (red G H) (blue G H)
    (simpleRed sg H) (simpleRed sh G) (diffNodup sg.1 sh.1)
    (balancedOfDegrees sg sh hd) (show 0 < (diff G H).length by omega)
  have tr : Trail G H W := ⟨nd,Or.inl alt⟩
  have sub := trailSubset tr
  have four := four_le tr
  have cover : (diff G H).Perm W.edges := by
    apply (List.perm_ext_iff_of_nodup (diffNodup sg.1 sh.1) nd).mpr
    intro e
    refine ⟨fun he => ?_, fun he => sub he⟩
    by_cases mem : e ∈ W.edges
    · exact mem
    have fresh := List.nodup_cons.mpr ⟨mem,nd⟩
    have ext : e :: W.edges ⊆ diff G H := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact sub hf
    have long := fresh.length_le_of_subset ext
    rw [List.length_cons] at long
    omega
  have len := cover.length_eq.symm.trans size
  rcases W with ⟨a,L⟩
  change (chain a a L).length = 4 at len
  rw [chain_length] at len
  have triple : ∃ b d c, L = [b,d,c] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three L (by omega)⟩
  obtain ⟨b,d,c,rfl⟩ := triple
  exact ⟨a,b,c,d,switchPattern (a := a) (b := b) (c := c) (d := d) sg sh cover alt⟩

theorem fourStep (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (size : (diff G H).length = 4) : Reaches G H 1 := by
  obtain ⟨a,b,c,d,sw⟩ := fourSwitch sg sh hd size
  exact Reaches.single sg sw

end TraceCounter
