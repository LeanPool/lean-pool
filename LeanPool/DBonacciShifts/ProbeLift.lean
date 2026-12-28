/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Placement

/-!
# Necessary conditions for a single suffix

A necessary family of finite two-letter tests, simultaneously at all heights.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

variable {r k a : ℕ}

/-- Expand the chosen pair starting in phase a by the reversed substitution. -/
def row (d r a : ℕ) := revMap d r (pair a)

theorem row_step (hd : 2 ≤ d) (r a : ℕ) :
    row d r (rotate d a) <+: row d (r + 1) a := by
  have h : pair (rotate d a) <+: revMap d 1 (pair a) := by
    by_cases f : a + 1 < d
    · simp [revMap, revBlock, pair, rotate, f]
    · have g : a ≠ 0 := by omega
      simp [revMap, revBlock, pair, rotate, f, g, show 1 < d by omega]
  have c := rev_prefix (d := d) r h
  have m (x : ℕ) : (revBlock d 1 x).flatMap (revBlock d r) = revBlock d (r + 1) x :=
    rev_depth _ _ _
  simpa only [row, revMap, List.flatMap_assoc, m] using c

/-- At column k, equal entries in rows containing the column force equal row indices. -/
def Test (d r k : ℕ) : Prop := ∀ {x y}, x < d → y < d →
    k < (row d r x).length → k < (row d r y).length →
    (row d r x)[k]? = (row d r y)[k]? → x = y

theorem prefix_get {v w : List ℕ} (e : v <+: w) (h : k < v.length) : w[k]? = v[k]? := by
  obtain ⟨_, rfl⟩ := e
  exact List.getElem?_append_left h

theorem Test.down (hd : 2 ≤ d) (t : Test d (r + 1) k) : Test d r k := by
  intro x y hx hy lx ly eq
  obtain ⟨a, ha, rfl⟩ := predecessor hd hx
  obtain ⟨b, hb, rfl⟩ := predecessor hd hy
  have p := row_step hd r a
  have q := row_step hd r b
  exact congrArg (rotate d) (t ha hb (Nat.lt_of_lt_of_le lx p.length_le)
    (Nat.lt_of_lt_of_le ly q.length_le) (by rwa [prefix_get p lx, prefix_get q ly]))

theorem pair_head (a : ℕ) : [a] <+: pair a := ⟨[if a = 0 then 1 else 0], rfl⟩

theorem Separates.test (hd : 2 ≤ d) (f : Separates d r (cut d r + k)) : Test d r k := by
  intro x y hx hy lx ly eq
  obtain ⟨z, p⟩ := occurs_pair hd hx
  obtain ⟨w, q⟩ := occurs_pair hd hy
  exact f (p.weaken (pair_head x)) (q.weaken (pair_head y))
    (by rwa [beyond hd p r k lx, beyond hd q r k ly])

theorem Separates.minimum (hd : 2 ≤ d) (f : Separates d r k) : cut d r ≤ k := by
  by_contra! h
  obtain ⟨z, p⟩ := occurs_pair hd (show 0 < d by omega)
  obtain ⟨w, q⟩ := occurs_pair hd (show 1 < d by omega)
  have m : k < (stem d r).length := by rwa [stem_length]
  apply Nat.zero_ne_one
  apply f (p.weaken (pair_head 0)) (q.weaken (pair_head 1))
  rw [read hd p r k (by rw [List.length_append]; omega),
    read hd q r k (by rw [List.length_append]; omega),
    List.getElem?_append_left m, List.getElem?_append_left m]

theorem Separates.higher (hd : 2 ≤ d) (f : Separates d r (cut d r + k))
    {u : ℕ} (h : r ≤ u) : Separates d u (cut d u + k) := by
  induction h with
  | refl => exact f
  | @step u _ ih =>
    rw [cut, Nat.add_comm (cut d u), Nat.add_assoc]
    exact ih.raise hd

theorem Separates.all_tests (hd : 2 ≤ d) (f : Separates d r (cut d r + k))
    (u : ℕ) : Test d u k := by
  have low (m : ℕ) (t : Test d (u + m) k) : Test d u k := by
    induction m with
    | zero => exact t
    | succ m ih => exact ih (t.down hd)
  exact @low r (Separates.test hd (f.higher hd (show r ≤ u + r by omega)))

end Multinacci.Probes
