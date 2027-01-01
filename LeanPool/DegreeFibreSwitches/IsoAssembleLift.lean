/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCore
public import LeanPool.DegreeFibreSwitches.BoxFacts

/-! # Removing the common lower bounds and restoring them along a counted path -/

@[expose] public section
namespace DegreeBox.Upper

variable {n : Nat} {c : Caps n}
variable {L X Y U V R B : Graph n} {i : Nat}

-- Adapt the background translation in BoxLift.exposeLower and removeLower.
/-- Put the required lower copies before the residual common background. -/
theorem expose_perm (p : X.Perm (U ++ R)) (q : U.Perm (L ++ V)) :
    X.Perm (L ++ (V ++ R)) := by
  rw [← List.append_assoc]
  exact p.trans (q.append_right R)

private theorem residual_fits (hx : InBox L c X) (p : X.Perm (L ++ R)) : Fits c R := by
  refine ⟨(clean_append.mp ((clean_perm p).mp hx.1)).2, ?_⟩
  intro e
  have upper := (hx.2 e).2
  rw [p.count_eq, List.count_append] at upper
  exact Nat.le_of_add_le_add_left upper

-- The coordinate argument is that of BoxLift.commonLower. Here we use
-- BoxFacts.within_append to subtract the whole lower list at once.
/-- Every lower copy lies in the common part once the residual colours are disjoint. -/
theorem expose (hx : InBox L c X) (hy : InBox L c Y)
    (px : X.Perm (U ++ R)) (py : Y.Perm (U ++ B)) (d : Apart R B) :
    ∃ V : Graph n, U.Perm (L ++ V) ∧ Fits c (V ++ R) ∧ Fits c (V ++ B) := by
  have le (e : Edge n) : L.count e ≤ U.count e := by
    by_cases hr : e ∈ R
    · have h := (hy.2 e).1
      rw [py.count_eq, List.count_append, List.count_eq_zero.mpr (d e hr)] at h
      exact h
    · have h := (hx.2 e).1
      rw [px.count_eq, List.count_append, List.count_eq_zero.mpr hr] at h
      exact h
  obtain ⟨W, V, T, u, l, apart, _⟩ := within_append [] U L
  change U.Perm (W ++ V) at u
  change L.Perm (W ++ T) at l
  have empty : T = [] := by
    cases T with
    | nil => rfl
    | cons e T =>
      have zero := List.count_eq_zero.mpr (apart_symm apart e (by simp))
      have h := le e
      rw [l.count_eq, u.count_eq, List.count_append, List.count_append,
          List.count_cons_self, zero] at h
      omega
  rw [empty, List.append_nil] at l
  have q := u.trans (l.symm.append_right V)
  exact ⟨V, q, residual_fits hx (expose_perm px q), residual_fits hy (expose_perm py q)⟩

-- Adapt BoxLift.addLower and stepUp, to keep the step count in Path.
private theorem restored (hL : Clean L) (hx : Fits c X) : InBox L c (L ++ X) := by
  refine ⟨clean_append.mpr ⟨hL, hx.1⟩, ?_⟩
  intro e
  rw [List.count_append]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (hx.2 e) _⟩

private theorem carry_two {x y : Edge n} (L : Graph n) (p : X.Perm (x :: y :: U)) :
    (L ++ X).Perm (x :: y :: (L ++ U)) := by
  apply (p.append_left L).trans
  exact List.perm_middle.trans (List.Perm.cons x List.perm_middle)

/-- Restore the same lower multiset at every state without changing the path length. -/
theorem lift (hL : Clean L) (h : Path (Fits c) X Y i) :
    Path (InBox L c) (L ++ X) (L ++ Y) i := by
  induction h with
  | perm hx hy p =>
    exact .perm (restored hL hx) (restored hL hy) (p.append_left L)
  | step hx hy s =>
    obtain ⟨a, b, d, e, W, nd, p, q⟩ := s
    exact .step (restored hL hx) (restored hL hy)
      ⟨a, b, d, e, L ++ W, nd, carry_two L p, carry_two L q⟩
  | trans _ _ first second => exact .trans first second

end DegreeBox.Upper
