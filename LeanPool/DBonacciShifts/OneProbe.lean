/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Reply

/-!
# Classifying individual suffixes

A single suffix common to all prefixes. Positive inputs and arbitrary zero padding give the
same tests.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

variable {s : ℕ} {p w : List Bool}

/-- Legal prefixes, optionally restricted to those starting with one. -/
def Domain (d : ℕ) (positive : Bool) (p : List Bool) : Prop :=
  legal d 0 p = true ∧ (positive = true → ∃ v, p = true :: v)

/-- One common legal suffix whose shifted output determines the prefix phase. -/
def Probe (d s : ℕ) (positive : Bool) (w : List Bool) : Prop :=
  (∀ p, Domain d positive p → legal d 0 (p ++ w) = true) ∧
  ∀ p q, Domain d positive p → Domain d positive q →
    shiftedBy d s (p ++ w) = shiftedBy d s (q ++ w) → lastOnes 0 p = lastOnes 0 q

theorem zero_access (hd : 2 ≤ d) (s : ℕ) :
    ∃ v, Domain d true v ∧ lastOnes 0 v = 0 ∧
      ∀ p, legal d 0 p = true → shiftedBy d s (v ++ p) = shiftedBy d s p := by
  obtain ⟨r, H⟩ := positive_access hd s
  let v := true :: r
  have hv : legal d 0 v = true := by simpa [v] using (H [] rfl).1
  refine ⟨v, ⟨hv, fun _ => ⟨r, rfl⟩⟩, ?_, fun p hp => (H p hp).2⟩
  let z := List.replicate (d - 1) true ++ [false]
  have hz : legal d 0 z = true := by
    rw [legal_prefix (d - 1) 0 (by omega) [], ite_eq_left (by omega)]
    rfl
  have a : legal d 0 (v ++ z) = true := (H z hz).1
  rw [legal_append, hv, Bool.true_and, legal_prefix _ _ (last_lt (by omega) _ hv) []] at a
  split at a
  · omega
  · contradiction

theorem normalize (hd : 2 ≤ d) (s : ℕ) (pos : Bool) (hp : legal d 0 p = true) :
    ∃ q, Domain d pos q ∧ lastOnes 0 q = lastOnes 0 p ∧
      ∀ u, legal d 0 (p ++ u) = true →
      shiftedBy d s (q ++ u) = shiftedBy d s (p ++ u) := by
  obtain ⟨v, ⟨hv, f⟩, a, b⟩ := zero_access hd s
  refine ⟨v ++ p, ⟨by rw [legal_append, hv, a, hp]; rfl, ?_⟩,
    by rw [last_append, a], fun u h => by rw [List.append_assoc, b _ h]⟩
  obtain ⟨z, rfl⟩ := f rfl
  exact fun _ => ⟨z ++ p, rfl⟩

theorem safe (hd : 2 ≤ d) {pos : Bool}
    (e : ∀ p, Domain d pos p → legal d 0 (p ++ w) = true) : safeProbe d w := by
  intro a
  by_cases h : a < d
  · obtain ⟨z, f⟩ := occurs_pair hd h
    obtain ⟨p, _, hp, eq, _⟩ := realizable hd (f.weaken (pair_head a))
    obtain ⟨q, H, E, _⟩ := normalize hd 0 pos hp
    have v := e q H
    rwa [legal_append, H.1, Bool.true_and, E, eq] at v
  · cases w with
    | nil => rfl
    | cons bit w =>
      obtain ⟨z, f⟩ := occurs_pair hd (show d - 1 < d by omega)
      obtain ⟨p, _, hp, eq, _⟩ := realizable hd (f.weaken (pair_head _))
      obtain ⟨q, H, E, _⟩ := normalize hd 0 pos hp
      have v := e q H
      rw [legal_append, H.1, Bool.true_and, E, eq] at v
      cases bit with
      | false => exact v
      | true =>
        rw [legal, ite_eq_right (by omega)] at v
        contradiction

theorem common (e : safeProbe d w) (hp : legal d 0 p = true) :
    legal d 0 (p ++ w) = true := by rw [legal_append, hp, e]; rfl

theorem from_test (hd : 2 ≤ d) {pos : Bool} (h : Probe d s pos w) :
    Separates d w.length (value d w + s) := by
  intro z u a b hz hu eq
  obtain ⟨p, _, hp, rfl, _, _, x⟩ := realizable hd hz
  obtain ⟨q, _, hq, rfl, _, _, y⟩ := realizable hd hu
  obtain ⟨v, f, ev, F⟩ := normalize hd s pos hp
  obtain ⟨t, g, et, G⟩ := normalize hd s pos hq
  have sw := safe hd h.1
  have i := common sw hp
  have j := common sw hq
  rw [← ev, ← et]
  apply h.2 v t f g
  rw [F _ i, G _ j, shiftedBy, shiftedBy, i, j, ite_eq_left rfl, ite_eq_left rfl, x, y,
    Nat.add_assoc, Nat.add_assoc]
  exact eq

/-- This formula classifies the individual words, not only their lengths. -/
theorem one_probe (d s : ℕ) (hd : 2 ≤ d) (pos : Bool) (w : List Bool) :
    Probe d s pos w ↔ safeProbe d w ∧
      (value d w + s = cut d w.length ∨
        (d - 1 ≤ w.length ∧ value d w + s = cut d w.length + 2 ^ (d - 2))) := by
  constructor
  · intro h
    exact ⟨safe hd h.1, necessity hd (from_test hd h)⟩
  rintro ⟨sw, hit⟩
  refine ⟨fun _ h => common sw h.1, ?_⟩
  intro p q hp hq eq
  obtain ⟨_, _, x, _, f⟩ := initial hd p hp.1
  obtain ⟨_, _, y, _, g⟩ := initial hd q hq.1
  rw [shiftedBy, shiftedBy, ite_eq_left (common sw hp.1), ite_eq_left (common sw hq.1),
      f, g, Nat.add_assoc, Nat.add_assoc] at eq
  exact (criterion hd _ _).mpr hit (single x) (single y) eq

end Multinacci.Probes
