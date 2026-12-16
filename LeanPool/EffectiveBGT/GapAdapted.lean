/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapSlow
public import LeanPool.EffectiveBGT.GapAbelian

/-! A consecutive window of powers with uniformly bounded Lipschitz constant. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T W Y : Finset G}
variable {H : Subgroup G} {g : G} {u L M R : ℕ}


open Classical in
/-- The condition that conjugation through time `M` sends the set into its third power. -/
def Slow (B : Finset G) (g : G) (M : ℕ) : Prop :=
  ∀ j ≤ M, ∀ x ∈ B, g ^ j * x * (g ^ j)⁻¹ ∈ B ^ 3

open Classical in
theorem Slow.words (s : Slow T g M) {j : ℕ} (hj : j ≤ M) {x : G} {i : ℕ} (hx : x ∈ T ^ i) :
    g ^ j * x * (g ^ j)⁻¹ ∈ T ^ (3 * i) := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero, mem_one] at hx
    simp [hx]
  | succ i ih =>
    rw [pow_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hx
    rw [Nat.mul_succ, pow_add, show g ^ j * (y * z) * (g ^ j)⁻¹ =
      (g ^ j * y * (g ^ j)⁻¹) * (g ^ j * z * (g ^ j)⁻¹) by group]
    exact mul_mem_mul (ih hy) (s _ hj _ hz)

open Classical in
theorem section_alpha (s : Alphabet S) (H : Subgroup G) (R : ℕ) :
    Alphabet (sectionBall S H R) := by
  refine ⟨section_spec.mpr ⟨one_mem_pow s.unit, H.one_mem⟩,?_⟩
  intro t ht
  obtain ⟨a, b⟩ := section_spec.mp ht
  exact section_spec.mpr ⟨inv_power s.inv a, H.inv_mem b⟩

open Classical in
theorem section_gen (s : Alphabet S) (ys : Y ⊆ S ^ L) (r : L ≤ R) :
    gen (sectionBall S (gen Y) R) = gen Y := by
  apply le_antisymm (gen_le.mpr fun _ e => (section_spec.mp e).2)
  exact gen_mono fun _ hy => section_spec.mpr ⟨s.pad (ys hy) r, letter hy⟩

open Classical in
theorem section_conjugates (hg : g ∈ Subgroup.normalizer H) {n : ℕ} {x : G}
    (hx : x ∈ conjugates g (sectionBall S H R) n) : x ∈ H := by
  obtain ⟨i, _, y, hy, rfl⟩ := mem_conjugates.mp hx
  exact conjugate_mem ((Subgroup.normalizer (H : Set G)).pow_mem hg i) (section_spec.mp hy).2

open Classical in
theorem section_limit (s : Alphabet S) (gs : g ∈ S ^ L) (hg : g ∈ Subgroup.normalizer H)
    {n : ℕ} (bound : L * n ≤ R) :
    conjugates g (sectionBall S H R) n * sectionBall S H R ⊆ sectionBall S H (4 * R) := by
  intro t ht
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp ht
  refine section_spec.mpr ⟨?_, H.mul_mem (section_conjugates hg hx) (section_spec.mp hy).2⟩
  obtain ⟨i, hi, z, hz, rfl⟩ := mem_conjugates.mp hx
  have b := s.pad (repeated gs i) ((Nat.mul_le_mul_left _ hi).trans bound)
  exact mem_power_le s.unit (mem_power (mem_power b (section_spec.mp hz).1) (inv_power s.inv b))
    (section_spec.mp hy).1 (by omega)

open Classical in
theorem adapted_generators (h : Scale u L) (s : Alphabet S) (vol : (S ^ (L ^
    growthVolumeExponent)).card ≤ L ^ u)
    (ys : Y ⊆ S ^ L) (gs : g ∈ S ^ L) (hg : g ∈ Subgroup.normalizer (gen Y)) :
    ∃ B, Alphabet B ∧ gen B = gen Y ∧ Slow B g (16 ^ (u ^ 4)) := by
  obtain ⟨R, r, cap⟩ := adapted_scale h s vol (gen Y)
  let W := sectionBall S (gen Y) R
  let M := 16 ^ (u ^ 4)
  have m : M ≤ L := by
    have := h.big
    unfold M
    rw [show 16 = 2 ^ 4 by decide, ← pow_mul, h.exp]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ u)).trans
      ((pow_succ' _ 4).symm.le.trans (Nat.pow_le_pow_right h.up (by decide)))
  have two : 2 ^ u ≤ L := by
    rw [h.exp]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  have lim : L * (2 ^ u * M) ≤ R := by
    refine (Nat.mul_le_mul_left L (Nat.mul_le_mul two m)).trans ?_
    rw [← sq, ← pow_succ']
    exact (Nat.pow_le_pow_right h.lp (by decide : 3 ≤ 4)).trans r
  have z : (conjugates g W (2 ^ u * M) * W).card ≤ 2 ^ u * W.card :=
    (card_le_card (section_limit s gs hg lim)).trans cap
  obtain ⟨i, _, a⟩ := step_small (section_alpha s (gen Y) R) z
  refine ⟨_, alpha_conjugates g (section_alpha s (gen Y) R) (i * M),?_, a⟩
  apply le_antisymm (gen_le.mpr (fun _ hx => section_conjugates hg hx))
  have p := section_gen s ys ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans r)
  exact p.ge.trans (gen_mono (sub_conjugates _ _ _))

end BGT.Gap
