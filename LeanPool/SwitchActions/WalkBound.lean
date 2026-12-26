/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.SwitchBound

/-!
# Motion from differences in walk counts

A symmetry of the ordered-pair coloring preserves every convolution power. Disagreements after a
displacement force other points to move.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped Classical in
/-- Convolution powers of the integer coloring, starting with the delta function at zero. -/
def walk (A : G → ℤ) : ℕ → G → ℤ
  | 0 => fun v => if v = 0 then 1 else 0
  | r + 1 => fun v => ∑ w, A w * walk A r (w + v)

/-- Points distinguishing two translates of the walk coloring. -/
def disc (A : G → ℤ) (r : ℕ) (u : G) : Finset G :=
  Finset.univ.filter fun v => walk A r (v + u) ≠ walk A r v

variable (two : ∀ x : G, x + x = 0)
include two

lemma extend_walk (A B : G → ℤ) (x y : G) :
    (∑ w, A w * B (w + (x + y))) = ∑ z, A (x + z) * B (z + y) := by
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun w => A w * B (w + (x + y)))]
  apply Finset.sum_congr rfl
  intro z _
  change A (x + z) * B (x + z + (x + y)) = _
  rw [add_add_add_comm x z x y, two, zero_add]

theorem walk_invariant (A : G → ℤ) (π : G → G) (good : Preserves A π)
    (r : ℕ) (x y : G) : walk A r (π x + π y) = walk A r (x + y) := by
  induction r generalizing x y with
  | zero =>
    have eq : π x + π y = 0 ↔ x + y = 0 :=
      (cancel_two two _ _).trans (good.1.1.eq_iff.trans (cancel_two two x y).symm)
    classical
    rw [walk]
    exact ite_cond_congr (propext eq)
  | succ r ih =>
    change (∑ w, A w * walk A r (w + (π x + π y))) = ∑ w, A w * walk A r (w + (x + y))
    rw [extend_walk two A (walk A r) (π x) (π y), extend_walk two A (walk A r) x y]
    symm
    apply Fintype.sum_equiv (Equiv.ofBijective π good.1)
    intro z
    change _ = A (π x + π z) * walk A r (π z + π y)
    rw [good.2, ih]

open scoped Classical in
theorem forced (A : G → ℤ) {π : G → G} (good : Preserves A π)
    (r : ℕ) (x : G) :
    (disc A r (π x + x)).map (Equiv.addLeft x).toEmbedding ⊆ moved π := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change π (x + v) ≠ x + v
  intro fix
  have same := walk_invariant two A π good r x (x + v)
  rw [fix, ← add_assoc, ← add_assoc, two, zero_add, add_comm (π x + x)] at same
  exact (Finset.mem_filter.mp hv).2 same

/-- A uniform discrepancy bound gives a motion bound for any nonidentity symmetry. -/
theorem lower (A : G → ℤ) (r t : ℕ) (sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card)
    (π : G → G) (good : Preserves A π) (live : ∃ x, π x ≠ x) :
    t ≤ (moved π).card := by
  obtain ⟨x, hx⟩ := live
  have le := Finset.card_le_card (forced two A good r x)
  rw [Finset.card_map] at le
  exact (sep _ (mt (cancel_two two _ _).mp hx)).trans le

end
end DiscreteTheory.Motion
