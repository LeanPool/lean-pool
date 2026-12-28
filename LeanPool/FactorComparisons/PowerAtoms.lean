/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Std

/-!
# Reducing table widths to four

The six predicates used by marker tables have the same realizable truth patterns at every width
parameter at least four.
-/

@[expose] public section

namespace MarkerExact

/-- Realize all six tests at once in any target range of size at least four.
The source range can be smaller. -/
theorem atoms_transfer {Q R x y z : Nat} (hR : 4 ≤ R)
    (hx : x < Q) (hy : y < Q) (hz : z < Q) :
    ∃ u v w : Nat, u < R ∧ v < R ∧ w < R ∧
      (x = y ↔ u = v) ∧ (x = 0 ↔ u = 0) ∧ (y = 0 ↔ v = 0) ∧
      (z = 0 ↔ w = 0) ∧ (x + z ≤ Q ↔ u + w ≤ R) ∧ (y + z ≤ Q ↔ v + w ≤ R) := by
  by_cases a : x + z ≤ Q
  · by_cases b : y + z ≤ Q
    · -- Both fit. The first three digits suffice to distinguish two positive
      -- values from each other and from zero.
      let w := if z = 0 then 0 else 1
      have hw : w ≤ 1 ∧ (z = 0 ↔ w = 0) := by
        unfold w
        split <;> omega
      by_cases x0 : x = 0
      · by_cases y0 : y = 0
        · exact ⟨0, 0, w, by omega⟩
        · exact ⟨0, 1, w, by omega⟩
      · by_cases y0 : y = 0
        · exact ⟨1, 0, w, by omega⟩
        · by_cases eq : x = y
          · exact ⟨1, 1, w, by omega⟩
          · exact ⟨1, 2, w, by omega⟩
    · -- Only x fits. Its representative can be zero or one.
      by_cases x0 : x = 0
      · exact ⟨0, R-1, 2, by omega⟩
      · exact ⟨1, R-1, 2, by omega⟩
  · by_cases b : y + z ≤ Q
    · by_cases y0 : y = 0
      · exact ⟨R-1, 0, 2, by omega⟩
      · exact ⟨R-1, 1, 2, by omega⟩
    · -- Neither fits. Both final digits exceed the threshold R-3.
      by_cases eq : x = y
      · exact ⟨R-1, R-1, 3, by omega⟩
      · exact ⟨R-1, R-2, 3, by omega⟩

private theorem atoms_pullback {Q R : Nat} (hR : 4 ≤ R)
    (P : Prop → Prop → Prop → Prop → Prop → Prop → Prop)
    (h : ∀ u < R, ∀ v < R, ∀ w < R,
      P (u = v) (u = 0) (v = 0) (w = 0) (u + w ≤ R) (v + w ≤ R)) :
    ∀ x < Q, ∀ y < Q, ∀ z < Q,
      P (x = y) (x = 0) (y = 0) (z = 0) (x + z ≤ Q) (y + z ≤ Q) := by
  intro x hx y hy z hz
  obtain ⟨u, v, w, hu, hv, hw, e, a, b, c, d, f⟩ := atoms_transfer hR hx hy hz
  rw [e, a, b, c, d, f]
  exact h u hu v hv w hw

/-- A property of the six tests holds on one table if and only if it holds
on every entry of the other. In particular the property can be agreement
of the answers for two different graph states. -/
theorem atoms_forall_iff {Q R : Nat} (hQ : 4 ≤ Q) (hR : 4 ≤ R)
    (P : Prop → Prop → Prop → Prop → Prop → Prop → Prop) :
    (∀ x < Q, ∀ y < Q, ∀ z < Q,
      P (x = y) (x = 0) (y = 0) (z = 0) (x + z ≤ Q) (y + z ≤ Q)) ↔
    (∀ u < R, ∀ v < R, ∀ w < R,
      P (u = v) (u = 0) (v = 0) (w = 0) (u + w ≤ R) (v + w ≤ R)) :=
  ⟨atoms_pullback hQ P, atoms_pullback hR P⟩

end MarkerExact
