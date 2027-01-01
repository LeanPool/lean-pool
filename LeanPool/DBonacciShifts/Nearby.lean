/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Ruler

/-!
# Collisions near a cut

The last two rows collide at every small positive offset except the dyadic one.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

variable {r k t a : ℕ}

theorem row_has (d r a : ℕ) : revBlock d r a <+: row d r a := by
  simp [row, revMap, pair]

theorem top (t r : ℕ) : revBlock (t + 2) (r + 1) (t + 1) = revBlock (t + 2) r 0 := by
  rw [revBlock, ite_eq_right (by omega), List.nil_append]

theorem top_full (t : ℕ) :
    revBlock (t + 2) (t + 2) (t + 1) = tile (t + 1) (t + 1) := by
  rw [top, uncut (by omega), Nat.zero_add]

theorem penult (t : ℕ) :
    revBlock (t + 2) (t + 2) t = tile t t ++ tile (t + 1) (t + 1) := by
  rw [revBlock, ite_eq_left (by omega), top, uncut (by omega), uncut (by omega),
    Nat.zero_add, Nat.zero_add]

theorem top_two (t : ℕ) :
    tile (t + 1) (t + 1) <+: row (t + 2) (t + 2) (t + 1) ∧
    tile t t ++ tile t (t + 1) <+: row (t + 2) (t + 2) t := by
  constructor
  · rw [← top_full]
    exact row_has _ _ _
  · apply List.IsPrefix.trans _ (row_has _ _ _)
    rw [penult, tile_split]
    exact put _ ⟨_, rfl⟩

theorem Test.on_prefix (h : Test d r k) {b : ℕ} {u v : List ℕ}
    (ha : a < d) (hb : b < d) (p : u <+: row d r a) (q : v <+: row d r b)
    (hp : k < u.length) (hq : k < v.length) (eq : u[k]? = v[k]?) : a = b :=
  h ha hb (Nat.lt_of_lt_of_le hp p.length_le) (Nat.lt_of_lt_of_le hq q.length_le)
    (by rw [prefix_get p hp, prefix_get q hq, eq])

theorem tile_agree (t a b : ℕ) (h : k ≠ 0) : (tile t a)[k]? = (tile t b)[k]? := by
  cases k with
  | zero => contradiction
  | succ k => rfl

theorem nearby (h : Test (t + 2) (t + 2) k) (l : k < 2 ^ (t + 1)) : k = 0 ∨ k = 2 ^ t := by
  obtain ⟨p, q⟩ := top_two t
  by_contra! neq
  rw [Nat.pow_succ] at l
  rw [tile_split] at p
  have absurd : t + 1 = t := by
    refine h.on_prefix (by omega) (by omega) p q ?_ ?_ ?_
    · rw [List.length_append, tile_size, tile_size]; omega
    · rw [List.length_append, tile_size, tile_size]; omega
    by_cases f : k < 2 ^ t
    · rw [List.getElem?_append_left (by rwa [tile_size]),
        List.getElem?_append_left (by rwa [tile_size])]
      exact tile_agree _ _ _ neq.1
    · rw [List.getElem?_append_right (by rw [tile_size]; omega),
        List.getElem?_append_right (by rw [tile_size]; omega), tile_size, tile_size]
      exact tile_agree _ _ _ (by omega)
  omega

theorem late (hd : 2 ≤ t + 2) (h : Separates (t + 2) r (cut (t + 2) r + 2 ^ t)) :
    t + 1 ≤ r := by
  by_contra! e
  have sep : Separates (t + 2) t (cut (t + 2) t + 2 ^ t) := h.higher hd (by omega)
  obtain ⟨z, p⟩ := occurs_zero hd
  obtain ⟨w, q⟩ := occurs_pair hd (show 1 < t + 2 by omega)
  change Occ (t + 2) w [1, 0] at q
  have get {v : List ℕ} {x : ℕ} (a : Occ (t + 2) v [x, 0]) (b : x ≤ 1) :
      sample (t + 2) t (cut (t + 2) t + 2 ^ t) v = some t := by
    have eq : revMap (t + 2) t [x, 0] = tile t (x + t) ++ tile t t := by
      simp [revMap, uncut (show x + t < t + 2 by omega), uncut (show 0 + t < t + 2 by omega)]
    rw [beyond hd a t _ (by rw [eq, List.length_append, tile_size, tile_size]
                            have := Nat.two_pow_pos t
                            omega), eq, List.getElem?_append_right (by rw [tile_size]),
        tile_size, Nat.sub_self]
    rfl
  exact Nat.zero_ne_one (sep (single p) (single q) ((get p (by decide)).trans (get q le_rfl).symm))

end Multinacci.Probes
