/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoSingleBase
public import LeanPool.DegreeFibreSwitches.IsoTurnArcs
public import LeanPool.DegreeFibreSwitches.BoxClassify

/-!
# The upper bound for one alternating trail

A shortest failure gives either a simple even cycle or a pair of separated
odd trails. The induction ranges over all common backgrounds at each length.
-/

@[expose] public section
namespace DegreeBox.Upper

variable {n : Nat} {c : Caps n} {a : Fin n} {u v w : List (Fin n)}
  {U R B : Graph n}

-- The two cases adapt BoxClassify.lean in the finite-box proof.
private theorem simple (h : Hard c a w) (nd : (a :: w).Nodup) : Hole c a w := by
  have r := h.regular
  have cap := h.cap r
  have fit : Fits c (walk a w a) :=
    ⟨cap.1, fun e => Nat.le_trans (cap.2 e) (Nat.min_le_left _ _)⟩
  refine ⟨nd, h.long, h.1, fit, ?_⟩
  intro s hs t ht room
  have split := (alt_perm (a :: w)).nodup_iff.mpr nd
  exact r.uses s hs t ht ((List.pairwise_append.mp split).2.2 s hs t ht) room

private theorem repeated (h : Hard c a (u ++ a :: v)) : Separated c a u v := by
  have odd := h.1
  rw [List.length_append, List.length_cons] at odd
  have hu : u.length % 2 = 0 := by
    have : u.length % 2 ≠ 1 := fun eq => h.at_pair.1 eq rfl
    omega
  have hv : v.length % 2 = 0 := by omega
  have r := h.regular
  have cap := h.cap r
  rw [walk_split] at cap
  exact separated_cut hu hv cap r (h.reflect hu).regular

/-- A minimum failure of the switch budget yields an obstruction of the same length. -/
theorem Hard.obstruction (h : Hard c a w) : Obstruction c (w.length + 1) := by
  by_cases nd : (a :: w).Nodup
  · exact Or.inl ⟨a, w, simple h nd, Nat.le_refl _⟩
  obtain ⟨pre,x,s,t,eq⟩ := repeat_split _ nd
  have rot := (h.restart eq).1
  rw [List.append_assoc, List.cons_append] at rot
  refine Or.inr ⟨x, s, t ++ pre, repeated rot, ?_⟩
  have size := congrArg List.length eq
  simp only [List.length_cons, List.length_append] at size ⊢
  omega

private theorem all_shorter (free : ¬ ∃ k, Obstruction c k) (m : Nat) : Below c m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V S T left right apart one shorter
    apply Classical.byContradiction
    intro bad
    have gap : Gap c V S T := ⟨left, right, apart, bad, ih _ shorter⟩
    obtain ⟨x, t, odd, red, blue⟩ := one
    have hard : Hard c x t := ⟨odd, V, gap.reorder red blue⟩
    exact free ⟨_, hard.obstruction⟩

/-- A single alternating trail of length twice s can be switched in at most s minus one
steps on any common background for which both endpoints fit. -/
theorem one_path (free : ¬ ∃ k, Obstruction c k)
    (left : Fits c (U ++ R)) (right : Fits c (U ++ B))
    (apart : Apart R B) (one : One R B) :
    Fast c (U ++ R) (U ++ B) (R.length + B.length) :=
  all_shorter free (R.length + B.length + 1) U R B left right apart one (Nat.lt_succ_self _)

end DegreeBox.Upper
end
