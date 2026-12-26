/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.MaskGraph

/-!
# The graph criterion under a promise of at least two hits

Combining the boundary test and finite graph obstructions for two hits.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u} {X Y : Int → α} {n D f : Nat} {S : Int → Prop}

theorem two_suffices (ok : f ≤ D) (rule : pairRule n D f S) :
    reliableAt α n D 2 f S := by
  intro X Y enough seen
  by_cases short : n ≤ D - 1
  · exact fun i l u => seen i l u (rule.1 i l u (.inl short))
  obtain ⟨r⟩ := pick_run (k := 1) (by omega) enough
  let d := r.a 0
  let e := r.a 1
  have first : copyAt X Y n d := r.hit 0 (by omega)
  have last : copyAt X Y n e := r.hit 1 (by omega)
  have lt : d < e := r.inc 0 (by omega)
  have up : e ≤ D := r.pos 1 (by omega)
  by_cases a : f = d
  · exact a.symm ▸ first
  by_cases b : f = e
  · exact b.symm ▸ last
  have long : D ≤ n := by omega
  let p : Int := (e : Int) - d
  let h : Int := (f : Int) - d
  have pos : 0 < p := by unfold p; omega
  obtain ⟨W, per, agree⟩ := bridge first last (by omega) (by omega)
  let g := fun t : Int => W ((d : Int) + t)
  have gp : repeats g p := by
    intro j
    unfold g p
    rw [← Int.add_assoc, per]
  have gx (t : Int) (l : 0 ≤ t) (u : t < n) : g t = X t :=
    (agree _ (by omega) (by omega)).trans (first _ l u).symm
  have gy (t : Int) (l : (d : Int) ≤ f + t) (u : (f : Int) + t < e + (n : Int)) :
      g (t + h) = Y ((f : Int) + t) := by
    unfold g h
    rw [show (d : Int) + (t + ((f : Int) - d)) = (f : Int) + t by omega, agree _ l u]
  have eq (j : Int) (l : 0 ≤ j) (u : j < n) (v : (d : Int) ≤ f + j)
      (w : (f : Int) + j < e + (n : Int)) (s : S j) : g j = g (j + h) := by
    rw [gx j l u, gy j v w, seen j l u s]
  have same : ∀ t : Int, g t = g (t + h) := by
    by_cases before : f < d
    · apply one_missing pos gp ((d : Int) - f)
      intro j l u
      unfold p at u
      exact eq j (by omega) (by omega) (by omega) (by omega)
        (rule.1 j (by omega) (by omega) (.inr (.inl (by omega))))
    by_cases afterE : e < f
    · apply one_missing pos gp ((d : Int) + n - f + 1)
      intro j l u
      unfold p at u
      exact eq j (by omega) (by omega) (by omega) (by omega)
        (rule.1 j (by omega) (by omega) (.inr (.inr (by omega))))
    exact graph_agreement pos (rule.2 long d e (by omega) (by omega) up)
       gp (fun i l u m => eq i l u (by omega) (by omega) m)
  intro t tl tu
  by_cases edge : mustRead n D 1 f t
  · exact seen t tl tu (rule.1 t tl tu edge)
  unfold mustRead at edge
  rw [← gx t tl tu, same, gy _ (by omega) (by omega)]

/-- For two promised occurrences, the mandatory positions and residue tests are exact. -/
theorem optimal_two (α : Type u) (diff : ∃ x y : α, x ≠ y) (n D f : Nat)
    (space : 1 ≤ D) (ok : f ≤ D) (S : Int → Prop) :
    reliableAt α n D 2 f S ↔ pairRule n D f S := by
  obtain ⟨x, y, ne⟩ := diff
  exact ⟨fun c => ⟨local_mandatory x y ne space c, force_graph x y ne c⟩,
    two_suffices ok⟩

end DiscreteTheory.Rows
