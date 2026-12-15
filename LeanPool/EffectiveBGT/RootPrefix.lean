/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootRows

/-! Prefix collapse. Inverting a prefix puts the new letter on the
left, preserving the radius of agreement at every induction step. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem overlap {v : ι → ℝ} (unit : len v = 1) {p : Perm ι} (near : len (jump v p) ≤ 1 / 3) :
    ∃ z, v z ≠ 0 ∧ v (p z) ≠ 0 := by
  by_contra! h
  have d : shift p *ᵥ v ⬝ᵥ v = 0 := by
    apply sum_eq_zero
    intro z _
    rw [Paths.shift_apply]
    by_cases b : v (p.symm z) = 0
    · rw [b, zero_mul]
    have a := h _ b
    rw [Equiv.apply_symm_apply] at a
    rw [a, mul_zero]
  have e := pow_le_pow_left₀ (len_nn _) near 2
  rw [jump, len_sub_sq, moved_len, unit, d] at e
  norm_num at e

variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
  {h : L.Covered K A} {p : Perm (Window L A)} {v : Window L A → ℝ}
  {x y z : G} {i j r : ℕ}

theorem divide_right (h : L.Covered K A) (hx : x ∈ L.power A i)
    (hy : y ∈ L.power A j) (hi : i ≤ 100) (room : j + i ≤ 200)
    (m : L.mul z x y) : L.mul y (L.inv x) z := by
  obtain ⟨a, _, q⟩ := join h hy (inverse_power h hx hi) room
  rwa [← L.assoc m (L.rightInv x) q (L.right z)]

/-- The support and product-location properties used to turn permutation statements into local
words. -/
structure Located (h : L.Covered K A) (v : Window L A → ℝ) : Prop where
  loc : ∀ z, v z ≠ 0 → z.val ∈ L.power A 4
  diff : ∀ x y, v x ≠ 0 → v y ≠ 0 → ∃ z ∈ L.power A 4, L.mul z x.val y.val

variable [Fintype (Window L A)] [DecidableEq G] {H T : Finset (Perm (Window L A))}

theorem Located.collapse (V : Located h v) (unit : len v = 1) (near : len (jump v p) ≤ 1 / 3)
    (act : Acts h p i j) (lo : 4 ≤ j) (hi : j ≤ 200) : Acts h p 4 j := by
  obtain ⟨z, hz, hp⟩ := overlap unit near
  obtain ⟨y, hy, m⟩ := V.diff _ _ hz hp
  have b {t : G} := divide_right (z := t) h (V.loc _ hz) (V.loc _ hp) (by decide) (by decide)
  have e := L.unique (b (act.on lo hi (V.loc _ hz))) (b m)
  exact ⟨e.symm ▸ hy, act.app⟩

/-- Only prefix bounds are needed. The inverse word has a prescribed
action on four extra layers, which are used once to recover the
original word. -/
theorem Reach.genuine (V : Located h v) (unit : len v = 1) (ha : Alphabet H) (ta : Alphabet T)
    (steps : ∀ s, s ∈ H ∨ s ∈ T → Acts h s 12 (r + 8))
    (cap : r ≤ 46) (path : Reach v H T p) : Acts h p 4 r := by
  have back : Acts h p⁻¹ 4 (r + 4) := by
    induction path with
    | start => rw [inv_one]; exact Acts.one h (by decide) _
    | @next g s _ hs near ih =>
      rw [← jump_inv] at near
      refine V.collapse (i := 16) unit near ?_ (by omega) (by omega)
      rw [_root_.mul_inv_rev]
      have a := steps s⁻¹ (hs.imp (ha.inv s) (ta.inv s))
      exact a.mul ih (by omega) le_rfl (by omega) (by omega) (by omega)
  simpa only [inv_inv] using back.inv (by decide) (r := r) (by omega) (by omega)

open Classical in
/-- The permutations acting as local multiplication on the sixteenth power and moving the identity
into the fourth. -/
def region (h : L.Covered K A) : Finset (Perm (Window L A)) :=
  univ.filter fun p => Acts h p 4 16

theorem mem_region : p ∈ region h ↔ Acts h p 4 16 := by simp [region]

theorem localized (V : Located h v) (unit : len v = 1) (ha : Alphabet H) (ta : Alphabet T)
    (steps : ∀ s, s ∈ H ∨ s ∈ T → Acts h s 12 (r + 8))
    (lo : 16 ≤ r) (cap : r ≤ 46) (p) (path : Reach v H T p) : p ∈ region h :=
  mem_region.mpr ((path.genuine V unit ha ta steps cap).weaken le_rfl (by decide) lo (by omega))

end BGT.Root
