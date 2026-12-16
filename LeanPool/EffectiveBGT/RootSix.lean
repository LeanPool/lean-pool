/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootPrefix

/-! A short preparatory root. The uncut average equals one on A and
is supported in A cubed. A six-step exceptional-set estimate therefore
puts every endpoint in A to the fourth power. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise

variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A X : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {σ : G → Perm (Window L A)}
  {p : Perm (Window L A)} {k u : ℕ}

theorem Lift.six_steps (l : Lift h σ) (sub : X ⊆ A)
    (hp : p ∈ (ratios σ X) ^ k) (le : k ≤ 6) : Acts h p (2 * k) 46 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, mem_one] at hp
    rw [hp]
    exact .one h (by decide) _
  | succ k ih =>
    rw [pow_succ'] at hp
    obtain ⟨s, hs, q, hq, rfl⟩ := mem_mul.mp hp
    rw [show 2 * (k + 1) = 2 + 2 * k by omega]
    exact (l.ratio sub hs).mul (ih hq (by omega)) (by omega) le_rfl (by decide)
      (by decide) (by omega)

theorem Lift.initial_support [Nonempty ↥A] (l : Lift h σ) {z : Window L A}
    (nz : 0 < (uniform ↥A).meanVec (rows (origin h) (fun x : ↥A => σ x.val)) z) :
    z.val ∈ L.power A 3 := by
  obtain ⟨x, y, w, rfl⟩ := rows_support _ _ nz
  have a := l.ratio (X := A) Subset.rfl (mem_ratios.mpr ⟨_, y.property, _, w.property, rfl⟩)
  exact ((l.act _ x.property).mul a (r := 16) (by decide) (by decide)
    (by decide) (by decide) (by decide)).loc

theorem Lift.initial [Nonempty ↥A] (l : Lift h σ) (s : Size u)
    (size : Fintype.card (Window L A) ≤ 2 ^ (u ^ 2) * A.card) :
    ∃ X ⊆ A, A.card ≤ 2 ^ (u ^ 7) * X.card ∧
      ∀ p ∈ (ratios σ X) ^ 6, Acts h p 4 46 := by
  let P := fun x : ↥A => σ x.val
  have ap : A.Nonempty := ⟨_, h.1.1⟩
  have tab : Table (rows (origin h) P) (label (origin h) P) (u ^ 2) :=
    ⟨rows_bd _ _, l.inj Subset.rfl, s.two_pow _ (by decide), by rwa [Fintype.card_coe]⟩
  have r (x) (hx : x ∈ A) := (l.act x hx).weaken (by decide : 1 ≤ 4) (by decide)
    (by decide : 16 ≤ 60) (by decide)
  have b : 100 ≤ 2 ^ (u ^ 2) := (show 100 ≤ u ^ 1 by
    rw [pow_one]; exact (by decide : 100 ≤ 10000).trans s.lower).trans
    (s.poly_le_exp (by decide) le_rfl)
  obtain ⟨X, sub, sz, jumps⟩ := tab.fine (by decide : 0 < 100) b ap
    (σ := σ) (fun x hx y hy => rows_aligned (fun j => r _ j.property) (r _ hx) (r _ hy))
  refine ⟨X, sub, sz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      s.first_cost)),?_⟩
  intro p hp
  have act := l.six_steps sub hp le_rfl
  let D := univ.image (label (origin h) P)
  have large : (6 : ℝ) * (2 * ((Fintype.card ↥A : ℝ) * ρ 100 ^ 2)) < D.card := by
    have d : D.card = Fintype.card ↥A := by
      unfold D
      rw [card_image_of_injective _ tab.inj, card_univ]
    rw [d]
    have q := (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card ↥A : ℝ))
    rw [Fintype.card_coe] at q
    norm_num [ρ]
    linarith
  have w := Almost.power jumps hp
  rw [Nat.cast_ofNat] at w
  obtain ⟨z, hz, nz⟩ := w.overlap (by norm_num [ρ]) large (by
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact rows_core _ _ _)
  have za : z.val ∈ L.power A 1 := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact (l.act _ j.property).loc
  have y := l.initial_support nz
  have m := divide_right h za y (by decide) (by decide) (act.on (by decide) (by decide) za)
  exact ⟨joined h y (inverse_power h za (by decide)) (by decide) m, act.app⟩

end BGT.Root
