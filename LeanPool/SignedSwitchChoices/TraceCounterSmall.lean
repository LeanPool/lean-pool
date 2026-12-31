/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterBounds

/-! The orders of the two counterexamples are sharp. -/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H : Graph n} {a b c d : Fin n}
  {P Q : List (Walk n)} {p q : Nat}

theorem switchSize (h : Switch G G' a b c d) : 4 ≤ n := by
  have sub : [a,b,c,d] ⊆ List.finRange n := by
    intro i _
    exact List.mem_finRange i
  have k := h.1.length_le_of_subset sub
  rw [List.length_finRange] at k
  exact k

theorem gainBelowFour (hn : n < 4) : GainClaim n := by
  intro G G' H a b c d p q h
  exact False.elim (Nat.not_le_of_lt hn (switchSize h.2.2.2.2))

theorem discrepancy (e : Edge n) :
    e ∈ diff G H ↔ (e ∈ G ∧ e ∉ H) ∨ (e ∈ H ∧ e ∉ G) := by
  simp [diff, blue, red]

private theorem pairCover (n : Nat) (hn : n ≤ 4) :
    ∃ K : Graph n, K.length ≤ 6 ∧ ∀ a b : Fin n, a.val < b.val → (a,b) ∈ K := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], by decide +kernel⟩
  · exact ⟨[], by decide +kernel⟩
  · exact ⟨[(0,1)], by decide +kernel⟩
  · exact ⟨[(0,1),(0,2),(1,2)], by decide +kernel⟩
  · exact ⟨[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], by decide +kernel⟩

theorem shortDiff (hn : n ≤ 4) (simple : Simple G) (target : Simple H)
    (part : Partition G H P) : (diff G H).length ≤ 6 := by
  obtain ⟨K,bound,full⟩ := pairCover n hn
  have sub : diff G H ⊆ K := by
    rintro ⟨i,j⟩ mem
    apply full
    rcases (discrepancy _).mp mem with e | e
    · exact simple.2 (i,j) e.1
    · exact target.2 (i,j) e.1
  exact Nat.le_trans ((part.2.2.nodup part.2.1).length_le_of_subset sub) bound

/-- On at most four vertices any two partitions of the same difference
have equal cardinalities, including the empty difference. -/
theorem smallUnique (hn : n ≤ 4) (simple : Simple G) (target : Simple H)
    (firstPart : Partition G H P) (secondPart : Partition G H Q) :
    P.length = Q.length := by
  have small := shortDiff hn simple target firstPart
  have one := countBound firstPart
  have two := countBound secondPart
  by_cases h : 0 < (diff G H).length
  · have u := nonemptyCount firstPart h
    have v := nonemptyCount secondPart h
    omega
  · omega

theorem smallExtrema (hn : n ≤ 4) (simple : Simple G) (target : Simple H)
    (lo : Minimum G H p) (hi : Maximum G H q) : p = q := by
  obtain ⟨P,hP,rfl⟩ := lo.1
  obtain ⟨Q,hQ,rfl⟩ := hi.1
  exact smallUnique hn simple target hP hQ

/-- A single switch changes membership only on its four named pairs. -/
theorem unchanged (sw : Switch G G' a b c d) (e : Edge n)
    (away : e ∉ [edge a b,edge c d,edge a c,edge b d]) :
    e ∈ G' ↔ e ∈ G := by
  have noAB : e ≠ edge a b := by intro he; apply away; simp [he]
  have noCD : e ≠ edge c d := by intro he; apply away; simp [he]
  have noAC : e ≠ edge a c := by intro he; apply away; simp [he]
  have noBD : e ≠ edge b d := by intro he; apply away; simp [he]
  rw [sw.2.2.2.2.2.mem_iff]
  simp only [List.mem_cons, noAC, noBD, false_or,
    List.mem_erase_of_ne noCD, List.mem_erase_of_ne noAB]

private theorem vanished (sw : Switch G G' a b c d) (hp : Partition G H P)
    (empty : (diff G' H).length = 0) : (diff G H).length ≤ 4 := by
  have sub : diff G H ⊆ [edge a b,edge c d,edge a c,edge b d] := by
    intro e he
    apply Classical.byContradiction
    intro away
    have eq := unchanged sw e away
    have kept : e ∈ diff G' H := by
      rw [discrepancy, eq]
      exact (discrepancy e).mp he
    rw [List.length_eq_zero_iff.mp empty] at kept
    exact List.not_mem_nil kept
  exact (hp.2.2.nodup hp.2.1).length_le_of_subset sub

/-- For at most four vertices even a pair of arbitrary partitions
satisfies the one-step inequality. If the new difference is empty,
the old one has at most four edges. Otherwise the new potential is
at least one and the old potential at most two. -/
theorem smallStep (hn : n ≤ 4) (h : Instance G G' H a b c d)
    (hp : Partition G H P) (hq : Partition G' H Q) :
    Step G G' H P.length Q.length := by
  have big := shortDiff hn h.1 h.2.2.1 hp
  have small := shortDiff hn h.2.1 h.2.2.1 hq
  have prev := countBound hp
  have later := countBound hq
  unfold Step potential half
  by_cases zero : (diff G H).length = 0
  · omega
  have pp := nonemptyCount hp (by omega)
  by_cases empty : (diff G' H).length = 0
  · have few := vanished h.2.2.2.2 hp empty
    omega
  · have qq := nonemptyCount hq (by omega)
    omega

theorem minimumBelowFive (hn : n < 5) : MinimumClaim n := by
  intro G G' H a b c d h i k lo lo'
  obtain ⟨P,hP,rfl⟩ := lo.1
  obtain ⟨Q,hQ,rfl⟩ := lo'.1
  exact smallStep (by omega) h hP hQ

end TraceCounter
