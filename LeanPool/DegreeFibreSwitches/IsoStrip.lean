/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoAssembleLift

/-!
# Removing the lower multiset and finding the first switch

At a join both subpaths use the same residual representative. A sequence of
initial permutations can be absorbed into the witness of its first switch.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {L X Y R B : Graph n} {c : Caps n} {P : Graph n → Prop} {m : Nat}

-- The translation below adapts BoxLift.lean in the finite-box proof
-- to counted paths, using Upper.expose to extract the common lower copies.
private theorem strip_fits (hx : InBox L c X) (p : X.Perm (L ++ R)) : Fits c R := by
  refine ⟨(clean_append.mp ((clean_perm p).mp hx.1)).2, ?_⟩
  intro e
  have upper := (hx.2 e).2
  rw [p.count_eq, List.count_append] at upper
  exact Nat.le_of_add_le_add_left upper

private theorem strip_perm (h : (L ++ R).Perm (L ++ B)) : R.Perm B := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih h.cons_inv

private theorem strip_switch (hx : InBox L c X) (hy : InBox L c Y) (sw : Switch X Y)
    (px : X.Perm (L ++ R)) (py : Y.Perm (L ++ B)) : Switch R B := by
  obtain ⟨a,b,d,e,U,nd,left,right⟩ := sw
  have apart : Apart [edge a b, edge d e] [edge b d, edge e a] := by
    simp at nd
    intro f hf hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hg
    rcases hf with rfl | rfl <;> rcases hg with eq | eq <;> rw [edge_eq_iff] at eq <;> grind
  change X.Perm ([edge a b, edge d e] ++ U) at left
  change Y.Perm ([edge b d, edge e a] ++ U) at right
  have x := left.trans List.perm_append_comm
  have y := right.trans List.perm_append_comm
  obtain ⟨V, lower, _⟩ := Upper.expose hx hy x y apart
  have red := strip_perm (px.symm.trans (Upper.expose_perm x lower))
  have blue := strip_perm (py.symm.trans (Upper.expose_perm y lower))
  exact ⟨a,b,d,e,V,nd,red.trans List.perm_append_comm,blue.trans List.perm_append_comm⟩

private theorem start_valid (h : Path P X Y m) : P X := by
  induction h with
  | perm hx _ _ | step hx _ _ => exact hx
  | trans _ _ left _ => exact left

-- This is the counted version of BoxLift.reachDown, including all intermediate states.
private theorem strip_path (h : Path (InBox L c) X Y m)
    (px : X.Perm (L ++ R)) (py : Y.Perm (L ++ B)) : Path (Fits c) R B m := by
  induction h generalizing R B with
  | perm hx hy p =>
    exact .perm (strip_fits hx px) (strip_fits hy py) (strip_perm (px.symm.trans (p.trans py)))
  | step hx hy sw =>
    exact .step (strip_fits hx px) (strip_fits hy py) (strip_switch hx hy sw px py)
  | @trans _ Z _ _ _ _ tail left right =>
    have middle := start_valid tail
    have self : Z.Perm (Z ++ []) := by rw [List.append_nil]
    obtain ⟨V, pv, _⟩ := Upper.expose middle middle self self (by simp [Apart])
    exact .trans (left px pv) (right pv py)

/-- Subtract the same lower bounds throughout a path, preserving the exact step count. -/
theorem Path.down (h : Path (InBox L c) (L ++ X) (L ++ Y) m) :
    Path (Fits c) X Y m :=
  strip_path h (List.Perm.refl _) (List.Perm.refl _)

-- Equal endpoint multisets alone do not certify a zero-length prefix.
private theorem zero_or_first (h : Path P X Y m) :
    (m = 0 ∧ X.Perm Y) ∨ ∃ Z k, P Z ∧ Switch X Z ∧ Path P Z Y k ∧ m = k + 1 := by
  induction h with
  | perm _ _ p => exact .inl ⟨rfl,p⟩
  | step _ hy sw => exact .inr ⟨_,0,hy,sw,.perm hy hy (List.Perm.refl _),rfl⟩
  | trans _ tail left right =>
    rcases left with ⟨zero,p⟩ | ⟨Z,k,hz,sw,rest,cost⟩
    · rcases right with ⟨empty,q⟩ | ⟨Z,k,hz,sw,rest,cost⟩
      · exact .inl ⟨by omega,p.trans q⟩
      · obtain ⟨a,b,d,e,U,nd,x,y⟩ := sw
        exact .inr ⟨Z,k,hz,⟨a,b,d,e,U,nd,p.trans x,y⟩,rest,by omega⟩
    · exact .inr ⟨Z,_,hz,sw,rest.trans tail,by omega⟩

/-- Skip initial permutations to expose a switch and its exact remaining path length. -/
theorem Path.first (h : Path P X Y m) :
    X.Perm Y ∨ ∃ Z k, P Z ∧ Switch X Z ∧ Path P Z Y k ∧ m = k + 1 :=
  (zero_or_first h).imp_left And.right

end DegreeBox
end
