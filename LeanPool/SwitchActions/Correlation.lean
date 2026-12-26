/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.CosetMotion

/-!
# Overlaps and autocorrelation colors

A change in autocorrelation forces the support of a difference to meet a translate of itself.
This puts the color discrepancies in a subgroup.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G] [Fintype G]

/-- Integer autocorrelation at a displacement. -/
def corr (g : G → ℤ) (v : G) : ℤ := ∑ x, g x * g (x + v)

variable (two : ∀ x : G, x + x = 0)

lemma twice (f : G → ℤ) (u : G) :
    (∑ x, (f x + f (x + u))) = (∑ x, f x) + ∑ x, f x := by
  rw [Finset.sum_add_distrib]
  exact congrArg ((∑ x, f x) + ·) (Equiv.sum_comp (Equiv.addRight u) f)

include two in
/-- If a displacement changes the value of the correlation at v, the
support of the corresponding difference meets its translate by v. -/
theorem overlap (g : G → ℤ) (u v : G) (change : corr g (v + u) ≠ corr g v) :
    ∃ x, g (x + u) ≠ g x ∧ g (x + v + u) ≠ g (x + v) := by
  by_contra h
  have eq (x : G) :
      g x * g (x + (v + u)) + g (x + u) * g (x + u + (v + u)) =
      g x * g (x + v) + g (x + u) * g (x + u + v) := by
    rw [add_add_add_comm x u v u, two, add_zero, ← add_assoc, add_right_comm x u v]
    by_cases e : g (x + u) = g x
    · rw [e, add_comm]
    · have e' : g (x + v + u) = g (x + v) := by
        by_contra ne
        exact h ⟨x, e, ne⟩
      rw [e']
  have sum : corr g (v + u) + corr g (v + u) = corr g v + corr g v := by
    unfold corr
    rw [← twice (fun x => g x * g (x + (v + u))) u, ← twice (fun x => g x * g (x + v)) u]
    exact Finset.sum_congr rfl (fun x _ => eq x)
  exact change (by omega)

include two in
theorem overlap_span (g : G → ℤ) (color : ℤ → C) (u : G) (H : AddSubgroup G)
    (mem : u ∈ H) (closed : ∀ x y, g (x + u) ≠ g x → g (y + u) ≠ g y → x + y ∈ H) :
    spanAt (color ∘ corr g) u ≤ H := by
  apply (AddSubgroup.closure_le _).mpr
  intro v hv
  rcases hv with e | h
  · exact e.symm ▸ mem
  · obtain ⟨x, hx, hy⟩ := overlap two g u v (fun e => h (congrArg color e))
    have ok := closed x (x + v) hx hy
    rwa [← add_assoc, two, zero_add] at ok

include two in
theorem local_translation (g : G → ℤ) (color : ℤ → C) (u : G) (H : AddSubgroup G)
    (mem : u ∈ H) (closed : ∀ x y, g (x + u) ≠ g x → g (y + u) ≠ g y → x + y ∈ H)
    (a : G) : Preserves (color ∘ corr g) (flip u (onBlock H a)) := by
  rw [criterion two]
  intro v hv x
  have mv := overlap_span two g color u H mem closed hv
  have eq : x + a + v ∈ H ↔ x + a ∈ H :=
    ⟨fun h => by simpa only [shift_twice two] using H.add_mem h mv,
      fun h => H.add_mem h mv⟩
  have he : x + v + a ∈ H ↔ x + a ∈ H := by
    rw [add_right_comm x v a]
    exact eq
  unfold onBlock
  exact decide_eq_decide.mpr he

end
end DiscreteTheory.Motion
