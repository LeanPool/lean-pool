/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxHoleCross

/-!
# A first switch would require a four-cycle in the displayed walk

The saturated shore excludes either new edge lying inside it. Each
removed edge meets that shore. Thus all four pairs must cross.
-/

@[expose] public section
namespace DegreeBox.HoleProof

variable {n : Nat} {S T : List (Fin n)} {U R W X Y : Graph n}
  {c : Caps n} {a b d e : Fin n}

private theorem old_pair (full : Full c S U) (cross : Crossing S T W) (sub : R ⊆ W)
    (he : edge a b ∈ U ++ R) :
    (a ∈ S ∧ b ∈ S) ∨ (Opp S T a b ∧ edge a b ∈ W) := by
  rcases List.mem_append.mp he with hu | hr
  · exact Or.inl (edge_both.mp (full.inside hu).2)
  · exact Or.inr ⟨edge_opp.mp (cross _ (sub hr)), sub hr⟩

private theorem alternating_four
    (ab : (a ∈ S ∧ b ∈ S) ∨ (Opp S T a b ∧ edge a b ∈ W))
    (de : (d ∈ S ∧ e ∈ S) ∨ (Opp S T d e ∧ edge d e ∈ W))
    (bd : ¬ (b ∈ S ∧ d ∈ S)) (ea : ¬ (e ∈ S ∧ a ∈ S)) :
    edge a b ∈ W ∧ edge d e ∈ W ∧ Opp S T b d ∧ Opp S T e a := by
  unfold Opp at ab de ⊢
  grind

private theorem distinct_pairs (nd : [a,b,d,e].Nodup) :
    b ≠ d ∧ e ≠ a ∧
    edge b d ≠ edge a b ∧ edge b d ≠ edge d e ∧
    edge e a ≠ edge a b ∧ edge e a ≠ edge d e := by
  simp at nd
  simp only [ne_eq, edge_eq_iff]
  grind

theorem square_of_switch (full : Full c S U) (cross : Crossing S T W) (sub : R ⊆ W)
    (support : ∀ s ∈ S, ∀ t ∈ T, 0 < c (edge s t) → edge s t ∈ W)
    (start : (U ++ R).Perm X) (fits : Fits c Y) (sw : Switch X Y) :
    ∃ a b d e, [a,b,d,e].Nodup ∧ edge a b ∈ W ∧ edge b d ∈ W ∧
      edge d e ∈ W ∧ edge e a ∈ W := by
  obtain ⟨a,b,d,e,V,nd,hx,hy⟩ := sw
  obtain ⟨bd,ea,left₁,left₂,right₁,right₂⟩ := distinct_pairs nd
  have old := start.trans hx
  have first := room old hy fits left₁ left₂
  have second := room old (hy.trans (List.Perm.swap _ _ _)) fits right₁ right₂
  have ab : edge a b ∈ U ++ R := old.mem_iff.mpr (List.mem_cons_self ..)
  have de : edge d e ∈ U ++ R := old.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨ha,hd,hb,he⟩ := alternating_four (old_pair full cross sub ab)
    (old_pair full cross sub de) (full.denied bd first) (full.denied ea second)
  exact ⟨a,b,d,e,nd,ha,closes support hb (Nat.zero_lt_of_lt first),hd,
    closes support he (Nat.zero_lt_of_lt second)⟩

end DegreeBox.HoleProof
end
