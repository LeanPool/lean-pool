/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Extremes

/-!
# Reading an isolated shift from a longest overlap

Each realization of an isolated offset uses a nonempty string of rows. The strings and their
lengths may depend on the offset.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u v

variable {α : Type u} {M : Type v}

/-- Each of the first N rows agrees with some entry of the table. -/
def usesRows (W : M → Int → α) (Q : Int) (N : Nat) (X : Int → α) : Prop :=
  ∀ i : Nat, i < N → ∃ a : M, ∀ j : Int, 0 ≤ j → j < Q → row X Q i j = W a j

/-- The N rows agree at the interior start Q + d. -/
def aligned (Q : Int) (N : Nat) (X Y : Int → α) (d : Int) : Prop :=
  -Q < d ∧ d < Q ∧ ∀ j, 0 ≤ j → j < start Q N → X j = Y (Q + d + j)

/-- Some positive number of rows gives exactly one successful interior start. -/
def isolated (W : M → Int → α) (Q d : Int) : Prop :=
  ∃ (N : Nat) (X Y : Int → α), 0 < N ∧ usesRows W Q N X ∧ usesRows W Q (N + 2) Y ∧
    ∀ r, aligned Q N X Y r ↔ r = d

theorem move_max {Q s : Int} {U V X Y : Int → α}
    (h : longest Q X Y s) (l : ∀ j, 0 ≤ j → j < Q → X j = U j)
    (r : ∀ j, 0 ≤ j → j < Q → Y j = V j) : longest Q U V s := by
  obtain ⟨⟨sl, su, e⟩, mx⟩ := h
  refine ⟨⟨sl, su, ?_⟩, ?_⟩
  · intro j jl ju
    rw [← l _ (by omega) (by omega), ← r _ jl (by omega), e j jl ju]
  · rintro k ⟨kl, ku, v⟩
    refine mx k ⟨kl, ku, ?_⟩
    intro j jl ju
    rw [l _ (by omega) (by omega), r _ jl (by omega), v j jl ju]

theorem from_word {Q t : Int} {W : M → Int → α} {N : Nat} {X Y : Int → α}
    (x : usesRows W Q N X) (y : usesRows W Q (N + 1) Y)
    (w : witness Q N X Y t) :
    ∃ a b : M, longest Q (W a) (W b) t ∨ longest Q (W a) (W b) (Q - t) := by
  obtain ⟨i, hi, left | right⟩ := w
  · obtain ⟨a, ha⟩ := y i (by omega)
    obtain ⟨b, hb⟩ := x i hi
    exact ⟨a, b, Or.inr (move_max left ha hb)⟩
  · obtain ⟨a, ha⟩ := x i hi
    obtain ⟨b, hb⟩ := y (i + 1) (by omega)
    exact ⟨a, b, Or.inl (move_max right ha hb)⟩

theorem dictionary {Q d : Int} {W : M → Int → α} (h : isolated W Q d) :
    ∃ a b : M, ∃ s, longest Q (W a) (W b) s ∧
      (d = s ∨ d = Q - s ∨ d = s - Q ∨ d= -s) := by
  obtain ⟨N, X, Y, many, hx, hy, unique⟩ := h
  obtain ⟨lower, upper, e⟩ := (unique d).mpr rfl
  have pos : 0 < Q := by omega
  by_cases nonneg : 0 ≤ d
  · let Z := fun j => Y (Q + j)
    have hz : usesRows W Q (N + 1) Z := by
      intro i hi
      obtain ⟨a, ha⟩ := hy (i + 1) (by omega)
      refine ⟨a, fun j l r => ?_⟩
      specialize ha j l r
      unfold row at *
      unfold Z
      rw [next_start] at ha
      rw [← ha]
      congr 1
      omega
    have o : occurs Q N X Z d := by
      refine ⟨nonneg, by omega, ?_⟩
      intro j l r
      unfold Z
      rw [← Int.add_assoc, e j l r]
    have first (v : Int) (hv : occurs Q N X Z v) : d ≤ v := by
      obtain ⟨vl, vu, w⟩ := hv
      by_cases z : v = Q
      · omega
      have eq : v = d := (unique v).mp ⟨by omega, by omega, fun j l r => by
        rw [Int.add_assoc]; exact w j l r⟩
      omega
    obtain ⟨a, b, h | h⟩ := from_word hx hz (extremal_overlap Q N X Z d pos many o (.inl first))
    · exact ⟨a, b, d, h, Or.inl rfl⟩
    · exact ⟨a, b, Q - d, h, Or.inr (Or.inl (by omega))⟩
  · have o : occurs Q N X Y (Q + d) := ⟨by omega, by omega, e⟩
    have last (v : Int) (hv : occurs Q N X Y v) : v ≤ Q + d := by
      obtain ⟨vl, vu, w⟩ := hv
      by_cases z : v = 0
      · omega
      have eq : v - Q = d := (unique (v - Q)).mp ⟨by omega, by omega, fun j l r => by
        rw [show Q + (v - Q) = v by omega]; exact w j l r⟩
      omega
    obtain ⟨a, b, h | h⟩ := from_word hx (fun i hi => hy i (by omega) : usesRows W Q (N + 1) Y)
      (extremal_overlap Q N X Y (Q + d) pos many o (.inr last))
    · exact ⟨a, b, Q + d, h, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨a, b, Q - (Q + d), h, Or.inr (Or.inr (Or.inr (by omega)))⟩

end DiscreteTheory.Rows
