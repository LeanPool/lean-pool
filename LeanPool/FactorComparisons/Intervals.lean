/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Layers

/-!
# Visibility intervals and compressed residues

Arithmetic bridge between visibility intervals and compressed coordinates.
-/

@[expose] public section

namespace MarkerWindows

variable {p Q b v h U C : ℕ}

/-- An interval beginning at zero or one. The shift C is in original units. -/
structure Frame (p Q b v h U C : ℕ) : Prop where
  /-- The lower endpoint is zero or one. -/
  lo : h ≤ 1
  /-- The initial shift in original units. -/
  shift : g p Q * (b+h) = C
  /-- The reduced interval has exactly v visible positions. -/
  width : ∀ i, i < v ↔ g p Q * (i+h) < U

/-- A test residue in the original interval, before compression. -/
def sees (p Q h U C a t : ℕ) := h ≤ t ∧ t < U ∧ t ≡ Q*a + C [MOD p]

theorem Frame.indexed (f : Frame p Q b v h U C) (hp : 0 < p) (i a : ℕ) :
    sees p Q h U C a (g p Q * (i + h)) ↔ i < v ∧ i % modn p Q = coord p Q b a := by
  have ge : h ≤ g p Q * (i+h) := Nat.le_trans (by omega : h ≤ i+h)
    (Nat.le_mul_of_pos_left _ (gp hp Q))
  rw [sees, and_iff_right ge, ← f.width, ← signal hp, ← f.shift,
    Nat.mul_add, Nat.mul_add, ← Nat.add_assoc]
  exact and_congr_right fun _ =>
    ⟨fun e => Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e, fun e => e.add_right _⟩

theorem Frame.cover (f : Frame p Q b v h U C) {a t : ℕ} (w : sees p Q h U C a t) :
    ∃ i, t = g p Q * (i + h) := by
  obtain ⟨lt, _, e⟩ := w
  have dv : g p Q ∣ t := (e.dvd_iff (Nat.gcd_dvd_left _ _)).mpr
    (dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) ⟨_, f.shift.symm⟩)
  obtain ⟨j, rfl⟩ := dv
  have ge : h ≤ j := by
    have low := f.lo
    by_cases z : j = 0
    · simpa [z] using lt
    omega
  exact ⟨j-h, by rw [Nat.sub_add_cancel ge]⟩

theorem Frame.visible (f : Frame p Q b v h U C) (hp : 0 < p) (a : ℕ) :
    coord p Q b a < v ↔ ∃ t, sees p Q h U C a t := by
  constructor
  · intro w
    exact ⟨_, (f.indexed hp _ a).mpr ⟨w, Nat.mod_eq_of_lt (below hp Q b a)⟩⟩
  · rintro ⟨t, w⟩
    obtain ⟨i, rfl⟩ := f.cover w
    obtain ⟨ll, e⟩ := (f.indexed hp _ _).mp w
    exact e ▸ Nat.lt_of_le_of_lt (Nat.mod_le i (modn p Q)) ll

theorem Frame.kernel (f : Frame p Q b v h U C) (hp : 0 < p) (x y : ℕ) :
    hit v (coord p Q b x) (coord p Q b y) ↔
    ∀ t, sees p Q h U C x t ↔ sees p Q h U C y t := by
  rw [← same_hits]
  constructor
  · intro e t
    by_cases d : ∃ i, t = g p Q * (i+h)
    · obtain ⟨i, rfl⟩ := d
      rw [f.indexed hp, f.indexed hp]
      exact and_congr_right fun z => e _ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) z)
    exact iff_of_false (fun z => d (f.cover z)) (fun z => d (f.cover z))
  · intro e i lt
    by_cases d : i < modn p Q
    · have z := e (g p Q * (i+h))
      simpa [f.indexed hp, lt, Nat.mod_eq_of_lt d] using z
    have xh := below hp Q b x
    have yh := below hp Q b y
    omega

end MarkerWindows
