/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Opposite

/-!
# Translating prefix tests into letter comparisons

Two-way passage between the word and the space of legal digit prefixes.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

open Multinacci.Dyadic

variable {z u : List ℕ} {a b : ℕ}

theorem place (hd : 2 ≤ d) (p : List Bool) (hp : legal d 0 p = true) :
    ∃ v, Shows d p v := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨_, root hd⟩
  | append_singleton p bit ih =>
    rw [legal_append, Bool.and_eq_true] at hp
    obtain ⟨v, h⟩ := ih hp.1
    cases bit with
    | false => exact ⟨_, advanceL hd h⟩
    | true =>
      have ok : v.a + 1 < d := by
        by_contra no
        simpa [legal, h.1, no] using hp.2
      exact ⟨_, advanceR hd h ok⟩

theorem initial (hd : 2 ≤ d) (p : List Bool) (hp : legal d 0 p = true) :
    ∃ z b, Occ d z [lastOnes 0 p, b] ∧ (lastOnes 0 p = 0 ∨ b = 0) ∧
    ∀ w, value d (p ++ w) = base d w.length z + value d w := by
  obtain ⟨v, h, ⟨n, z, e, f⟩⟩ := place hd p hp
  rw [h]
  exact ⟨z, v.b, ⟨n, (put z (show [v.a, v.b] <+: [v.a, v.b, v.c] from ⟨[v.c], rfl⟩)).trans e⟩,
    v.adjacent, fun w => (f w).symm⟩

theorem single (p : Occ d z [a, b]) : Occ d z [a] := p.weaken ⟨[b], rfl⟩

theorem same (hd : 2 ≤ d) (p : Occ d z [a]) (q : Occ d u [b])
    (n : z.length = u.length) : z = u ∧ a = b := by
  obtain ⟨i, hi⟩ := p
  obtain ⟨j, hj⟩ := q
  have h := List.prefix_iff_eq_take.mp (hi.trans
    (prefix_depth hd (show i ≤ i + j by omega)))
  have k := List.prefix_iff_eq_take.mp (hj.trans
    (prefix_depth hd (show j ≤ i + j by omega)))
  simp only [List.length_append, List.length_cons, List.length_nil, n] at h k
  have eq := h.trans k.symm
  have e := congrArg (List.take u.length) eq
  have s : z = u := by
    rw [show (z ++ [a]).take u.length = z by rw [← n, List.take_left], List.take_left] at e
    exact e
  subst z
  exact ⟨rfl, by simpa using eq⟩

theorem realizable (hd : 2 ≤ d) (h : Occ d z [a]) :
    ∃ p b, legal d 0 p = true ∧ lastOnes 0 p = a ∧ Occ d z [a, b] ∧ (a = 0 ∨ b = 0) ∧
    ∀ w, value d (p ++ w) = base d w.length z + value d w := by
  obtain ⟨i, e⟩ := h
  obtain ⟨p, _, hp, addr⟩ := spell (d := d) i z.length (by
    have f := e.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at f
    unfold weight
    omega)
  obtain ⟨v, b, f, adj, eq⟩ := initial hd p hp
  have len : z.length = v.length := by
    simpa [value, base, block, addr] using eq []
  obtain ⟨rfl, rfl⟩ := same hd ⟨i, e⟩ (single f) len
  exact ⟨p, b, hp, rfl, f, adj, eq⟩

/-- At offset j, equal sampled letters force equal source letters. -/
def Separates (d r j : ℕ) : Prop := ∀ {z u a b}, Occ d z [a] → Occ d u [b] →
    sample d r j z = sample d r j u → a = b

theorem lift_point (hd : 2 ≤ d) (h : Occ d z [a]) :
    Occ d (z.flatMap (subst d) ++ [0]) [rotate d a] ∧ a < d := by
  obtain ⟨p, b, hp, e, ⟨n, q⟩, adj, _⟩ := realizable hd h
  have grow := expand_prefix d 1 q
  rw [expand_depth, List.flatMap_append, ← lifted, ← lifted] at grow
  refine ⟨⟨1 + n, ?_⟩, e ▸ last_lt (by omega) p hp⟩
  rw [List.append_assoc]
  exact (put _ ((show [0, rotate d a] <+: 0 :: pair (rotate d a)
    from ⟨[if rotate d a = 0 then 1 else 0], rfl⟩).trans (adjacent hd a b adj))).trans grow

theorem moved (d r j : ℕ) (z : List ℕ) :
    sample d r j (z.flatMap (subst d) ++ [0]) =
    sample d (r + 1) (weight d r + j) z := by
  have e (a : ℕ) : (block d 1 a).flatMap (block d r) = block d (r + 1) a :=
    expand_depth _ _ _
  simp [sample, base, lifted, List.flatMap_assoc, e, weight, Nat.add_assoc]

theorem Separates.raise {r j : ℕ} (s : Separates d r j) (hd : 2 ≤ d) :
    Separates d (r + 1) (weight d r + j) := by
  intro z u a b ha hb eq
  obtain ⟨f, hx⟩ := lift_point hd ha
  obtain ⟨g, hy⟩ := lift_point hd hb
  exact turn_inj 1 a b hx hy (s f g (by rwa [moved, moved]))

theorem predecessor (hd : 2 ≤ d) (ha : a < d) : ∃ i, i < d ∧ rotate d i = a := by
  cases a with
  | zero => exact ⟨d - 1, by omega, by unfold rotate; split <;> omega⟩
  | succ a => exact ⟨a, by omega, by simp [rotate, ha]⟩

theorem occurs_pair (hd : 2 ≤ d) (ha : a < d) : ∃ z, Occ d z (pair a) := by
  obtain ⟨i, hi, rfl⟩ := predecessor hd ha
  exact ⟨before d i ++ [0], 2 + i, by rw [List.append_assoc]; exact access_prefix hd i hi⟩

theorem occurs_zero (hd : 2 ≤ d) : ∃ z, Occ d z [0, 0] := by
  obtain ⟨i, hi, h⟩ := predecessor hd (show 0 < d by omega)
  have e := access_prefix hd i hi
  rw [h] at e
  exact ⟨before d i, 2 + i, (put _ (show [0, 0] <+: 0 :: pair 0 from ⟨[1], rfl⟩)).trans e⟩

end Multinacci.Probes
