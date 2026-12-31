/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoLowerDef

/-!
# Recording the signed squares of a path

A permutation has no cost. Each switch gives two red and two blue copies.
Concatenation preserves the net change even when one step undoes another.
-/

@[expose] public section
namespace DegreeBox.Lower

variable {n : Nat}

/-- Read the removed and inserted pairs from one switch in the order of
    the Switch relation in BoxCore.lean, retaining its common background. -/
private theorem square_part {X Y : Graph n} (s : Switch X Y) :
    ∃ d : Part n, Net X Y d.red d.blue ∧ d.red.length = 2 := by
  obtain ⟨a, b, d, e, U, nd, x, y⟩ := s
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
  have ab : a ≠ b := by grind
  have de : d ≠ e := by grind
  have bd : b ≠ d := by grind
  have ea : e ≠ a := by grind
  have red : Clean [edge a b, edge d e] := by simp [Clean, edge_lt_iff, ab, de]
  have blue : Clean [edge b d, edge e a] := by simp [Clean, edge_lt_iff, bd, ea]
  have same : Same [edge a b, edge d e] [edge b d, edge e a] := by
    intro v
    rw [deg_cons_edge _ _ _ _ ab, deg_cons_edge _ _ _ _ de,
        deg_cons_edge _ _ _ _ bd, deg_cons_edge _ _ _ _ ea]
    omega
  refine ⟨⟨_, _, red, blue, same, rfl, by simp⟩, ?_, rfl⟩
  change X.Perm ([edge a b, edge d e] ++ U) at x
  change Y.Perm ([edge b d, edge e a] ++ U) at y
  change ([edge b d, edge e a] ++ X).Perm ([edge a b, edge d e] ++ Y)
  refine ((x.append_left _).trans ?_).trans (y.append_left _).symm
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- The two copies of each intermediate multiplicity cancel coordinatewise. -/
private theorem net_comp {X Y Z R B S T : Graph n} (u : Net X Y R B)
    (v : Net Y Z S T) : Net X Z (R ++ S) (B ++ T) := by
  unfold Net at *
  apply List.perm_iff_count.mpr
  intro e
  have a := u.count_eq e
  have b := v.count_eq e
  simp only [List.count_append] at a b ⊢
  omega

/-- Record one balanced group per switch, without restricting the states
    of the input path beyond its own predicate. -/
theorem seq_parts {P : Graph n → Prop} {X Y : Graph n} {m : Nat}
    (h : Path P X Y m) :
    ∃ D : List (Part n), Net X Y (rs D) (bs D) ∧
      D.length = m ∧ (rs D).length = 2 * m := by
  induction h with
  | perm _ _ p => exact ⟨[], p, rfl, rfl⟩
  | step _ _ s =>
    obtain ⟨d, net, len⟩ := square_part s
    refine ⟨[d], ?_, rfl, ?_⟩
    · simpa [rs, bs] using net
    · simpa [rs] using len
  | trans _ _ left right =>
    obtain ⟨D, netD, d, r⟩ := left
    obtain ⟨E, netE, e, s⟩ := right
    have red : rs (D ++ E) = rs D ++ rs E := by simp only [rs, List.flatMap_append]
    have blue : bs (D ++ E) = bs D ++ bs E := by simp only [bs, List.flatMap_append]
    refine ⟨D ++ E, ?_, ?_, ?_⟩
    · rw [red, blue]
      exact net_comp netD netE
    · rw [List.length_append, d, e]
    · rw [red, List.length_append, r, s, Nat.mul_add]

end DegreeBox.Lower
