/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapScale
public import LeanPool.EffectiveBGT.GapBrackets

/-! Quadratic contraction through a finite tower of derived subgroups. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {u L : ℕ}

/-- The error tolerance in the contraction estimate at level `i`. -/
def angle (L i : ℕ) := ((2 : ℝ) ^ (2 ^ i))⁻¹ / 8 + ((L : ℝ) ^ 140)⁻¹

theorem angle_start (L : ℕ) : 1 / 100 ≤ angle L 0 := by
  unfold angle
  have t : 0 ≤ ((L : ℝ) ^ 140)⁻¹ := by positivity
  norm_num
  linarith

theorem angle_nonneg (L i : ℕ) : 0 ≤ angle L i := by unfold angle; positivity

theorem angle_step (lo : 16 ≤ (L : ℝ)) (i : ℕ) :
    2 * (angle L i) ^ 2 + ((L : ℝ) ^ 150)⁻¹ ≤ angle L (i + 1) := by
  have one : 1 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  have a : 4 * (((L : ℝ) ^ 140)⁻¹) ^ 2 ≤ ((L : ℝ) ^ 140)⁻¹ / 2 := by
    field_simp
    exact (by linarith : 4 * 2 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))
  have b : ((L : ℝ) ^ 150)⁻¹ ≤ ((L : ℝ) ^ 140)⁻¹ / 2 := by
    field_simp
    exact (by linarith : 2 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))
  rw [angle, angle, pow_succ (2 : ℕ) i, pow_mul]
  conv_rhs => rw [← inv_pow]
  linarith only [a, b, sq_nonneg (((2 : ℝ) ^ (2 ^ i))⁻¹ / 8 - ((L : ℝ) ^ 140)⁻¹),
    sq_nonneg (((2 : ℝ) ^ (2 ^ i))⁻¹)]

theorem angle_end (h : Scale u L) : angle L u ≤ ((L : ℝ) ^ 120)⁻¹ := by
  have lo : 16 ≤ (L : ℝ) := by exact_mod_cast (show 16 ≤ L by have := h.large; omega)
  have one : 1 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  have z : (L : ℝ) ^ 140 ≤ (2 : ℝ) ^ (2 ^ u) := by
    exact_mod_cast (Nat.pow_le_pow_right h.lp (by decide : 140 ≤ 150)).trans h.iterations
  have t : 2 * ((L : ℝ) ^ 140)⁻¹ ≤ ((L : ℝ) ^ 120)⁻¹ := by
    field_simp
    exact (by linarith : 2 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))
  unfold angle
  linarith only [inv_anti₀ (by positivity) z, t, show 0 ≤ ((L : ℝ) ^ 140)⁻¹ by positivity]

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}

/-- The sequence of commutator test sets obtained by applying the same word budget at every level.
-/
def tower (T : Finset G) (u : ℕ) : ℕ → Finset G
  | 0 => T
  | i + 1 => brackets (tower T u i) (cutoff u)

theorem tower_alpha (a : Alphabet T) (u i : ℕ) : Alphabet (tower T u i) := by
  induction i with
  | zero => exact a
  | succ i ih => exact brackets_alpha ih _

theorem tower_sub (a : Alphabet T) (sub : T ⊆ S ^ (initial u)) (i : ℕ) :
    tower T u i ⊆ S ^ (initial u * expense u ^ i) := by
  induction i with
  | zero => simpa [tower]
  | succ i ih =>
    rw [tower, pow_succ, ← mul_assoc]
    exact (brackets_subset (tower_alpha a _ _) _).trans (flatten ih)

theorem level_room (h : Scale u L) {i : ℕ} (hi : i ≤ u + 1) :
    initial u * expense u ^ i ≤ cost u :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold expense; omega) hi)).trans h.levels_le

theorem tower_local (h : Scale u L) (s : Alphabet S) (a : Alphabet T)
    (sub : T ⊆ S ^ (initial u)) {i : ℕ} (hi : i ≤ u + 1) :
    tower T u i ⊆ S ^ (cost u) :=
  (tower_sub a sub i).trans (pow_subset_pow_right s.unit (level_room h hi))

theorem tower_words (h : Scale u L) (s : Alphabet S) (a : Alphabet T)
    (sub : T ⊆ S ^ (initial u)) {i : ℕ} (hi : i ≤ u) :
    tower T u i ⊆ S ^ L ∧ (tower T u i) ^ (cutoff u) ⊆ S ^ L := by
  refine ⟨(tower_local h s a sub (show i ≤ u + 1 by omega)).trans
    (pow_subset_pow_right s.unit h.cost_le), flatten_le s.unit (tower_sub a sub i) ?_⟩
  have t := (level_room h (i := i + 1) (by omega)).trans h.cost_le
  rw [pow_succ, ← mul_assoc] at t
  exact (Nat.mul_le_mul_left _ (by unfold expense; omega : cutoff u ≤ expense u)).trans t

theorem tower_quiet (h : Scale u L) (s : Alphabet S) (a : Alphabet T)
    (sub : T ⊆ S ^ (initial u)) (d : Detector S L u) (near : ∀ t ∈ T, d.near t (1 / 100)) :
    ∀ x ∈ tower T u (u + 1), d.quiet x := by
  have lo : 16 ≤ (L : ℝ) := by exact_mod_cast (show 16 ≤ L by have := h.large; omega)
  have rot (i : ℕ) (hi : i ≤ u) : ∀ x ∈ tower T u i, d.near x (angle L i) := by
    induction i with
    | zero => exact fun x hx => d.mono (near x hx) (angle_start L)
    | succ i ih =>
      intro w hw
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_brackets.mp hw
      obtain ⟨b, c⟩ := tower_words h s a sub (show i ≤ u by omega)
      exact d.mono (d.shrink _ (b hx) _ (b hy) _ (c hz) _ (angle_nonneg _ _)
        (ih (by omega) _ hx) (ih (by omega) _ hy)) (angle_step lo _)
  intro w hw
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_brackets.mp hw
  obtain ⟨b, c⟩ := tower_words h s a sub (le_refl u)
  exact d.kill _ (b hx) _ (b hy) _ (c hz)
    (d.mono (rot _ le_rfl _ hx) (angle_end h)) (d.mono (rot _ le_rfl _ hy) (angle_end h))

end BGT.Gap
