/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.ProbeWidth

/-!
# Counting suffixes and bounding their length

The exact threshold for a second test. Its length saves at most one position.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

variable {s : ℕ} {w : List Bool} {pos : Bool}

theorem primary_is_probe (hd : 2 ≤ d) (h : Primary d s w) : Probe d s pos w :=
  (one_probe d s hd pos w).mpr ⟨h.1, Or.inl h.2⟩

theorem threshold (hd : 2 ≤ d) : 2 ^ (d - 1) = 2 ^ (d - 2) + 2 ^ (d - 2) := by
  rw [show d - 1 = d - 2 + 1 by omega, Nat.pow_succ, Nat.mul_two]

theorem split_probe (hd : 2 ≤ d) : Probe d s pos w ↔
    Primary d s w ∨ (2 ^ (d - 1) ≤ s ∧ Primary d (s - 2 ^ (d - 2)) w) := by
  rw [one_probe d s hd, threshold hd]
  constructor
  · rintro ⟨sw, e | ⟨n, e⟩⟩
    · exact Or.inl ⟨sw, e⟩
    · have small : value d w ≤ cut d w.length := by
        have a : w.length ≠ 0 := by omega
        cases w with
        | nil => contradiction
        | cons b w =>
          cases b with
          | true =>
            have f := sw d
            rw [legal, ite_eq_right (by omega)] at f
            contradiction
          | false =>
            have t : value d w < weight d w.length := in_block w 0 (sw 0)
            simp [cut, value]
            omega
      have q : Primary d (s - 2 ^ (d - 2)) w := ⟨sw, by omega⟩
      have := (longer hd q).mp n
      exact Or.inr ⟨by omega, q⟩
  · rintro (⟨f, g⟩ | ⟨l, p⟩)
    · exact ⟨f, Or.inl g⟩
    · have e := p.2
      exact ⟨p.1, Or.inr ⟨(longer hd p).mpr (by omega), by omega⟩⟩

theorem unique_small (d s : ℕ) (hd : 2 ≤ d) (hs : s < 2 ^ (d - 1)) (pos : Bool) :
    ∃! w, Probe d s pos w := by
  obtain ⟨u, h⟩ := probe_exists d s
  refine ⟨u, primary_is_probe hd h, ?_⟩
  intro v e
  rcases (split_probe hd).mp e with f | g
  · exact f.only h
  · exact False.elim (Nat.not_le.mpr hs g.1)

theorem exactly_two (d s : ℕ) (hd : 2 ≤ d) (hs : 2 ^ (d - 1) ≤ s) (pos : Bool) :
    ∃ u v : List Bool, u ≠ v ∧
      value d u + s = cut d u.length ∧
      value d v + s = cut d v.length + 2 ^ (d - 2) ∧
      v.length ≤ u.length ∧ u.length ≤ v.length + 1 ∧
      (u.length = v.length + 1 ↔ cut d v.length < s) ∧
      ∀ w, Probe d s pos w ↔ w = u ∨ w = v := by
  obtain ⟨u, f⟩ : ∃ w, Primary d s w := probe_exists d s
  obtain ⟨v, g⟩ : ∃ w, Primary d (s - 2 ^ (d - 2)) w := probe_exists d _
  have h := hs
  rw [threshold hd] at h
  have hv := g.2
  have hu := f.2
  have q := Nat.two_pow_pos (d - 2)
  have ne : u ≠ v := by rintro rfl; omega
  have le := g.before.mpr (Nat.le_trans (Nat.sub_le _ _) f.upper)
  have ub : u.length ≤ v.length + 1 := by
    rw [f.before, cut]
    have := large_weight hd ((longer hd g).mpr (by omega))
    omega
  refine ⟨u, v, ne, hu, by omega, le, ub, ?_, ?_⟩
  · have := f.before (l := v.length)
    omega
  intro w
  rw [split_probe hd]
  constructor
  · rintro (p | ⟨_, p⟩)
    · exact Or.inl (p.only f)
    · exact Or.inr (p.only g)
  · rintro (rfl | rfl)
    · exact Or.inl f
    · exact Or.inr ⟨hs, g⟩

theorem width (d s l : ℕ) (hd : 2 ≤ d) (pos : Bool) :
    (∃ w : List Bool, Probe d s pos w ∧ w.length ≤ l) ↔
      (if s < 2 ^ (d - 1) then s else s - 2 ^ (d - 2)) ≤ cut d l := by
  constructor
  · rintro ⟨w, e, f⟩
    rcases (split_probe hd).mp e with p | ⟨h, p⟩
    · have := p.before.mp f
      split
      · assumption
      · exact Nat.le_trans (Nat.sub_le _ _) this
    · rw [ite_eq_right (by omega)]
      exact p.before.mp f
  · intro e
    split at e
    · obtain ⟨w, p⟩ : ∃ w, Primary d s w := probe_exists d s
      exact ⟨_, primary_is_probe hd p, p.before.mpr e⟩
    · obtain ⟨w, p⟩ : ∃ w, Primary d (s - 2 ^ (d - 2)) w := probe_exists d _
      exact ⟨w, (split_probe hd).mpr (Or.inr ⟨by omega, p⟩), p.before.mpr e⟩

end Multinacci.Probes
