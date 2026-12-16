/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Stable
public import LeanPool.EffectiveBGT.Boundary

/-! # Fixed window in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.LogRank.Series
open Finset Fixed
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c d b m k p : ℕ} {W A : Finset G}

open Classical in
theorem exponent_pos (c b d : ℕ) : 0 < exponent c b d := by
  unfold exponent base
  positivity

open Classical in
theorem fixed_amplify (S : Series U Z c) (init : Region U (Z 0) A b) (hd : d ≤ c) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (W ^ 2).card ∧ A ⊆ W ∧ W ⊆ A ^ (price c d m) ∧
      Growth W (exponent c b d) ∧
      ∀ x ∈ A, ∀ y ∈ W ^ m, ∃ z ∈ W ^ d, z⁻¹ * (y⁻¹ * x * y) ∈ Z (c - d) := by
  induction d generalizing m with
  | zero =>
    refine ⟨A, trivial_region init.one init.sym init.incl init.sub, Finset.Subset.refl _,
      by simp [price], by simpa [exponent] using S.frozen_growth init,?_⟩
    intro x hx y hy
    have uy := in_pow init.sub _ _ hy
    refine ⟨1, one_mem_pow init.one,?_⟩
    rw [Nat.sub_zero, S.top]
    exact U.mul_mem (U.inv_mem U.one_mem) (U.mul_mem (U.mul_mem (U.inv_mem uy)
      (init.sub x hx)) uy)
  | succ d ih =>
    obtain ⟨V, R, inc, sub, g, h⟩ := ih (by omega) (4 * m)
    obtain ⟨t, lo, hi, st⟩ := stable_scale R.one g (exponent_pos ..)
      (show 1 ≤ 10 * m + c + 10 by omega)
    let i := c - (d + 1)
    have eq : c - d = i + 1 := by unfold i; omega
    let E := expand V (Z (i + 1)) t
    have ve : V ⊆ E := expand_left _ _
    have one := ve R.one
    have ew : E ⊆ E ^ 4 := into_power one (by decide)
    have ht : 1 ≤ t := (show 1 ≤ 10 * m + c + 10 by omega).trans lo
    have sym : ∀ x ∈ E, x⁻¹ ∈ E := by
      intro x hx
      rcases mem_union.mp hx with a|a
      · exact ve (R.sym x a)
      exact mem_union_right _ (slice_sym (Balls.symmetric R.sym _) _ x a)
    have ins : ∀ x ∈ E, x ∈ U := fun _ hx =>
      in_pow R.sub _ _ (expand_bound R.one ht _ hx)
    refine ⟨E ^ 4, trivial_region (one_mem_pow one) (Balls.symmetric sym _)
      (fun x hx => ew (ve (R.incl x hx))) (in_pow ins _), inc.trans (ve.trans ew),?_,?_,?_⟩
    · rw [price, show 16 * (10 * m + c + 10) ^ 2 = 8 * (2 * (10 * m + c + 10) ^ 2) by ring]
      exact enlarged_bound ht hi init.one R.one sub _
    · rw [show exponent c b (d + 1) = 12 * exponent c b d by rw [exponent, pow_succ', mul_assoc,
        exponent]]
      exact upgrade_growth S R g ht st _
    intro x hx y hy
    rw [← pow_mul] at hy
    obtain ⟨z, mz, ez⟩ := S.reduce R (4 * m) (i + 1) t hy
    obtain ⟨v, mv, ev⟩ := h x hx z mz
    rw [eq] at ev
    have zz := in_pow R.sub _ _ mz
    have zlen := mul_pow (mul_pow (Balls.symmetric R.sym _ _ mz)
      (show x ∈ V ^ 1 by simpa using inc hx)) mz
    have err : v⁻¹ * (z⁻¹ * x * z) ∈ slice (V ^ (2 * t)) (Z (i + 1)) := mem_filter.mpr
      ⟨pad R.one (mul_pow (Balls.symmetric R.sym _ _ mv) zlen) (by omega), ev⟩
    have short : z⁻¹ * x * z ∈ E ^ (d + 1) := by
      rw [pow_succ]
      exact Finset.mem_mul.mpr ⟨v, pow_subset_pow_left ve mv, _, mem_union_right _ err,
        mul_inv_cancel_left _ _⟩
    have uz := U.mul_mem (U.mul_mem (U.inv_mem zz) (init.sub _ hx)) zz
    refine ⟨_, pow_subset_pow_left ew short,?_⟩
    convert S.comm i (U.inv_mem uz) ((Z (i + 1)).inv_mem ez) using 1
    group

open Classical in
theorem fixed_control (S : Series U Z c) (init : Region U (Z 0) A b) (m : ℕ) :
    ∃ W : Finset G, Region U (Z 0) W (W ^ 2).card ∧ A ⊆ W ∧ W ⊆ A ^ (price c c m) ∧
      Growth W (exponent c b c) ∧ ∀ x ∈ A, ∀ y ∈ W ^ m, y⁻¹ * x * y ∈ W ^ (c + 1) := by
  obtain ⟨V, R, inc, sub, g, h⟩ := S.fixed_amplify init (le_refl c) m
  refine ⟨V, R, inc, sub, g,?_⟩
  intro x hx y hy
  obtain ⟨z, mz, ez⟩ := h x hx y hy
  rw [Nat.sub_self] at ez
  rw [pow_succ]
  exact Finset.mem_mul.mpr ⟨_, mz, _, R.incl _ ez, mul_inv_cancel_left _ _⟩


open Classical in
theorem fixed_window (ep : p = 64 ^ (2 * exponent c (k ^ 7) c))
    (S : Series U Z c) (init : Region U (Z 0) A (k ^ 7)) :
    let T := 2 * (start k p c) ^ 2
    ∃ B : Finset G, (Global.total G).Covered (p : ℝ) B ∧ A ⊆ B ∧
      B ⊆ A ^ (price c c (1000 * T) * (4 * T)) ∧
      ∃ R : Local.Paths.Regular (Global.total G) B (p : ℝ),
        (A : Set G) ⊆ R.inner (rho k / 10) := by
  let T := 2 * (start k p c) ^ 2
  dsimp only
  have hp : 2 ≤ p := by
    rw [ep]
    exact (by decide : 2 ≤ 64 ^ 1).trans
      (Nat.pow_le_pow_right (by decide) (by have := exponent_pos c (k ^ 7) c; omega))
  obtain ⟨W, H, inc, sub, g, ctrl⟩ := S.fixed_control init (1000 * T)
  obtain ⟨t, lo, hi, st⟩ := stable_scale H.one g (exponent_pos ..)
    (show 1 ≤ start k p c by unfold start; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have good := st 64 (by decide)
  rw [← ep] at good
  obtain ⟨v, tv, vt, smooth⟩ := smooth_scale H.one lo good
  have len : width k p c + 1 ≤ t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans lo
  have vp : 1 ≤ v := by omega
  have h := chart_cover H.one H.sym tv vt good
  have upper_v : 2 * v ≤ 4 * T := by change t ≤ T at hi; omega
  refine ⟨W ^ (2 * v), h, inc.trans (into_power H.one (by omega)),?_,?_⟩
  · rw [pow_mul A]
    exact (pow_subset_pow_left (n := 2 * v) sub).trans
      (pow_subset_pow_right (one_mem_pow init.one) upper_v)
  exact control_model hp H.one h ctrl (by clear * - upper_v; omega) (by omega) smooth

end BGT.LogRank.Series
