/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerBlocks

/-!
# Repetition and the size of the orbit

Equal layer relations have equal successors. A positive period from a given level bounds the
number of distinct relations.
-/

@[expose] public section

namespace LayerCount
variable {Q C : Type} {k : ℕ}

/-- The shift may be zero. The orbit count uses the least positive period. -/
def From (φ : Q → Fin k → Q) (h : Q → C) (s d : ℕ) : Prop :=
  ∀ r, s ≤ r → Layer φ h r = Layer φ h (r + d)

/-- One common period, independent of the output map or substitution. -/
theorem uniform_period [Fintype Q] (φ : Q → Fin k → Q) (h : Q → C) :
    From φ h (threshold Q) (slots Q).factorial := by
  intro r hr
  funext x y
  apply propext
  rw [exact_words, exact_words]
  exact common_shift φ h (fun _ p le => Nat.dvd_factorial p le) hr x y

/-- No edge, recurrence, or reachability hypotheses. -/
theorem shift_bound [Fintype Q] (φ : Q → Fin k → Q) (h : Q → C)
    (s d : ℕ) (per : From φ h s d) :
    From φ h (threshold Q) d := by
  have a : ∀ j, s ≤ j → ∀ x y, Rel φ h j x y ↔ Rel φ h (j + d) x y := by
    intro j hj x y
    rw [← exact_words, ← exact_words, per j hj]
  intro r hr
  funext x y
  apply propext
  rw [exact_words, exact_words]
  exact any_shift φ h s d a hr x y

theorem once {φ : Q → Fin k → Q} {h : Q → C} {i d : ℕ}
    (eq : Layer φ h i = Layer φ h (i + d)) : From φ h i d := by
  intro r hr
  induction hr with
  | refl => exact eq
  | @step j _ ih =>
    rw [Nat.succ_add]
    funext x y
    apply propext
    rw [layer_step, layer_step]
    simp only [ih]

theorem cover {φ : Q → Fin k → Q} {h : Q → C} {s d : ℕ}
    (pos : 0 < d) (per : From φ h s d) (r : ℕ) :
    ∃ j, j < s + d ∧ Layer φ h j = Layer φ h r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases small : r < s + d
    · exact ⟨r, small, rfl⟩
    obtain ⟨j, lt, eq⟩ := ih (r - d) (by omega)
    have endeq := per (r - d) (by omega)
    rw [Nat.sub_add_cancel (by omega : d ≤ r)] at endeq
    exact ⟨j, lt, eq.trans endeq⟩

/-- All distinct layers can be listed within the polynomial prefix plus
    one positive eventual period. -/
theorem orbit_bound [Fintype Q] (φ : Q → Fin k → Q) (h : Q → C)
    (s d : ℕ) (pos : 0 < d) (per : From φ h s d) :
    ∃ T : Finset (Q → Q → Prop), T.card ≤ threshold Q + d ∧
      ∀ u, u ∈ T ↔ ∃ j, Layer φ h j = u := by
  classical
  refine ⟨(Finset.range (threshold Q + d)).image (Layer φ h),
    Finset.card_image_le.trans (by rw [Finset.card_range]), ?_⟩
  intro u
  rw [Finset.mem_image]
  constructor
  · exact fun ⟨i, _, hi⟩ => ⟨i, hi⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, lt, hi⟩ := cover pos (shift_bound φ h s d per) j
    exact ⟨i, Finset.mem_range.mpr lt, hi⟩

/-- At the least onset and the least positive period, enumeration has
    exactly the claimed size. -/
theorem orbit_exact (φ : Q → Fin k → Q) (h : Q → C) (s d : ℕ)
    (pos : 0 < d) (per : From φ h s d)
    (least : ∀ i e, 0 < e → From φ h i e → s ≤ i ∧ d ≤ e) :
    ∃ T : Finset (Q → Q → Prop), T.card = s + d ∧
      ∀ u, u ∈ T ↔ ∃ j, Layer φ h j = u := by
  classical
  have no (i j : ℕ) (lt : i < j) (eq : Layer φ h i = Layer φ h j) : s + d ≤ j := by
    have e : Layer φ h i = Layer φ h (i + (j - i)) := by rwa [show i + (j - i) = j by omega]
    have := least i (j - i) (by omega) (once e)
    omega
  refine ⟨(Finset.range (s + d)).image (Layer φ h), ?_, ?_⟩
  · refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range _)
    intro i hi j hj eq
    have a : i < s + d := Finset.mem_range.mp hi
    have b : j < s + d := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with u | u | u
    · exact False.elim (Nat.not_le_of_lt b (no i j u eq))
    · exact u
    · exact False.elim (Nat.not_le_of_lt a (no j i u eq.symm))
  · intro u
    rw [Finset.mem_image]
    constructor
    · exact fun ⟨i, _, hi⟩ => ⟨i, hi⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, lt, hi⟩ := cover pos per j
      exact ⟨i, Finset.mem_range.mpr lt, hi⟩

end LayerCount
