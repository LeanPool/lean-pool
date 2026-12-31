/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore
public import LeanPool.DegreeFibreSwitches.BoxBasics
public import LeanPool.DegreeFibreSwitches.BoxNoSquare
public import LeanPool.DegreeFibreSwitches.BoxDegrees

/-!
# Width changes and the budget of an obstruction

The width hypotheses apply only to increasing pairs. The two types of
witness use different information: positive support for a simple cycle,
and the available multiplicities up to two for the two odd trails.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c d : Caps n} {k : Nat}

private theorem single_copy {α : Type} [DecidableEq α] {l : List α}
    (nd : l.Nodup) (v : α) : l.count v ≤ 1 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases h : a = v
    · subst v
      simp [List.count_eq_zero_of_not_mem fresh]
    · simpa [List.count_cons, h] using ih tail

private theorem fits_on_used {G : Graph n} (cl : Clean G)
    (test : ∀ e ∈ G, G.count e ≤ d e) : Fits d G := by
  refine ⟨cl, fun e => ?_⟩
  by_cases mem : e ∈ G
  · exact test e mem
  · rw [List.count_eq_zero_of_not_mem mem]
    exact Nat.zero_le _

-- In particular, testing a possible chord never queries a diagonal width.
private theorem shores_distinct {w : List (Fin n)} (nd : w.Nodup)
    {s t : Fin n} (hs : s ∈ evens w) (ht : t ∈ odds w) : s ≠ t := by
  intro eq
  subst t
  have bound := single_copy nd s
  rw [← (alt_perm w).count_eq s, List.count_append] at bound
  have left := List.count_pos_iff.mpr hs
  have right := List.count_pos_iff.mpr ht
  omega

/-- With fixed support, increasing the widths truncated at two preserves
    every obstruction budget, including at zero-width coordinates. -/
theorem obstruction_mono
    (hs : ∀ e : Edge n, e.1.val < e.2.val → (0 < c e ↔ 0 < d e))
    (hm : ∀ e : Edge n, e.1.val < e.2.val → min (c e) 2 ≤ min (d e) 2)
    (h : Obstruction c k) : Obstruction d k := by
  rcases h with ⟨a, w, hole, le⟩ | ⟨a, u, v, pair, le⟩
  · obtain ⟨nd, long, odd, fits, chords⟩ := hole
    refine .inl ⟨a, w, ⟨nd, long, odd, ?_, ?_⟩, le⟩
    · apply fits_on_used fits.1
      intro e he
      have pos : 0 < c e := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr he) (fits.2 e)
      exact Nat.le_trans (single_copy (walk_cycle_nodup nd long) e)
        ((hs e (fits.1 e he)).mp pos)
    · intro s he t ho pos
      have lt := edge_lt_iff.mpr (shores_distinct nd he ho)
      exact chords s he t ho ((hs (edge s t) lt).mpr pos)
  · obtain ⟨hu, hv, fits, sep⟩ := pair
    refine .inr ⟨a, u, v, ⟨hu, hv, ?_, ?_⟩, le⟩
    · apply fits_on_used fits.1
      intro e he
      exact Nat.le_trans (fits.2 e) (hm e (fits.1 e he))
    · intro s su sa t tv ta
      obtain ⟨ne, zero⟩ := sep s su sa t tv ta
      refine ⟨ne, ?_⟩
      have support := hs (edge s t) (edge_lt_iff.mpr ne)
      omega

-- A nonempty odd closed trail cannot have length one in a loopless graph.
private theorem odd_interior {a : Fin n} {u : List (Fin n)}
    (parity : u.length % 2 = 0) (cl : Clean (walk a u a)) : 2 ≤ u.length := by
  cases u with
  | nil =>
    have bad := cl (edge a a) (by simp [walk])
    exact False.elim ((edge_lt_iff.mp bad) rfl)
  | cons x xs =>
    rw [List.length_cons] at parity ⊢
    omega

/-- Any finite obstruction budget admits an actual even witness length
    at least six, with the very same witness valid at that length. -/
theorem obstruction_spec (h : Obstruction c k) :
    ∃ m, 6 ≤ m ∧ m % 2 = 0 ∧ m ≤ k ∧ Obstruction c m := by
  rcases h with ⟨a, w, hole, le⟩ | ⟨a, u, v, pair, le⟩
  · have parity := hole.2.2.1
    exact ⟨w.length + 1, hole.2.1, by omega, le,
      .inl ⟨a, w, hole, Nat.le_refl _⟩⟩
  · have hu := pair.1
    have hv := pair.2.1
    have cl := pair.2.2.1.1
    have lu := odd_interior (a := a) hu
      (fun e he => cl e (List.mem_append.mpr (.inl he)))
    have lv := odd_interior (a := a) hv
      (fun e he => cl e (List.mem_append.mpr (.inr he)))
    exact ⟨u.length + v.length + 2, by omega, by omega, le,
      .inr ⟨a, u, v, pair, Nat.le_refl _⟩⟩

end DegreeBox
