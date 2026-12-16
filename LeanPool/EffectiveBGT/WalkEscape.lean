/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkWindow
public import LeanPool.EffectiveBGT.WalkProjection

/-! Escape and the energy of a finitely supported test function. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {r : ℕ} {S : Finset G} {A : ℝ}

theorem escaping_word (unit : 1 ∈ S) (inv : ∀ s ∈ S, s⁻¹ ∈ S)
    (inf : Infinite (Subgroup.closure (S : Set G))) (k : ℕ) :
    ∃ x ∈ S ^ (k + 1), x ∉ S ^ k := by
  by_contra! h
  let acts := fun x : G => ∀ y ∈ S ^ k, x * y ∈ S ^ k
  have act (x : G) (hx : x ∈ S) : acts x :=
    fun y hy => h _ (by rw [pow_succ']; exact mul_mem_mul hx hy)
  have comp {x y : G} (hx : acts x) (hy : acts y) : acts (x * y) := by
    intro z hz
    rw [mul_assoc]
    exact hx _ (hy _ hz)
  have both (x : G) (hx : x ∈ Subgroup.closure (S : Set G)) : acts x ∧ acts x⁻¹ := by
    refine Subgroup.closure_induction (p := fun g _ => acts g ∧ acts g⁻¹) ?_ ?_ ?_ ?_ hx
    · exact fun g hg => ⟨act _ hg, act _ (inv _ hg)⟩
    · simp [acts]
    · intro a b _ _ ha hb
      rw [_root_.mul_inv_rev]
      exact ⟨comp ha.1 hb.1, comp hb.2 ha.2⟩
    · intro a _ ha
      rw [inv_inv]
      exact ha.symm
  have sub : (Subgroup.closure (S : Set G) : Set G) ⊆ ↑(S ^ k) := by
    intro x hx
    simpa only [mul_one, mem_coe] using (both x hx).1 _ (one_mem_pow unit)
  exact inf.not_finite ((S ^ k).finite_toSet.subset sub).to_subtype

namespace Window
variable (W : Window P ι r)

theorem jump_mul {f : ι → ℝ} (h : W.Supported r f) {x y : G}
    (hx : x ∈ P.dom ^ (4 * r)) (hy : y ∈ P.dom ^ (4 * r)) :
    W.jump f (x * y) = W.jump f x + W.move x (W.jump f y) := by
  unfold Moves.jump
  rw [W.compose h hx hy]
  unfold Moves.move
  rw [mulVec_sub]
  abel

theorem jump_bound (ctrl : P.Controls A) {f : ι → ℝ} (h : W.Supported r f)
    {n : ℕ} (hn : n ≤ 4 * r) {x : G} (hx : x ∈ P.dom ^ n) :
    len (W.jump f x) ≤ (n : ℝ) * Real.sqrt (A * W.en f) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, mem_one] at hx
    simp [hx, Moves.jump, W.on_center h]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y, hy, s, hs, rfl⟩ := mem_mul.mp hx
    have z := ctrl (fun a => len (W.jump f a) ^ 2) (fun _ _ => sq_nonneg _) s hs
    rw [W.jump_mul h (pow_subset_pow_right W.unit (by omega : n ≤ 4 * r) hy)
      (W.letter hs (by omega)), Nat.cast_succ, add_mul, one_mul]
    refine (len_add _ _).trans (add_le_add (ih (by omega) hy) ?_)
    rw [W.move_len]
    exact Real.le_sqrt_of_sq_le z

theorem disjoint_shift {f : ι → ℝ} (h : W.Supported r f)
    {x : G} (hx : x ∈ P.dom ^ (2 * r + 1)) (out : x ∉ P.dom ^ (2 * r)) :
    W.move x f ⬝ᵥ f = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases a : f i = 0
  · rw [a, mul_zero]
  have z : W.move x f i = 0 := by
    rw [Moves.move, Local.Paths.shift_apply]
    by_contra b
    have p := W.pos
    have g := W.exact_move _ (pow_subset_pow_right W.unit
      (by omega : 2 * r + 1 ≤ 8 * r) hx) _ (W.larger h (by omega) _ b)
    rw [Equiv.apply_symm_apply] at g
    apply out
    have y := mem_power_le W.unit (h _ a) (inv_power W.inv (h _ b))
      (by omega : r + r ≤ 2 * r)
    rwa [g, mul_inv_cancel_right] at y
  rw [z, zero_mul]

theorem en_lower (ctrl : P.Controls A) (ap : 0 ≤ A)
    (inf : Infinite (Subgroup.closure (P.dom : Set G))) {f : ι → ℝ} (supp : W.Supported r f)
    (mass_one : ∑ i, f i = 1) :
    1 ≤ (Fintype.card ι : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ 2 * A * W.en f := by
  obtain ⟨x, hx, out⟩ := escaping_word W.unit W.inv inf (2 * r)
  have p := W.pos
  have t := W.jump_bound ctrl supp (by omega) hx
  have sq := pow_le_pow_left₀ (len_nn _) t 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg ap (W.en_nonneg _))] at sq
  have lo : len f ^ 2 ≤ len (W.jump f x) ^ 2 := by
    rw [Moves.jump, len_sub_sq, W.disjoint_shift supp hx out, mul_zero, sub_zero]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have b : 1 ≤ (Fintype.card ι : ℝ) * len f ^ 2 := by
    rw [len_sq]
    simpa [mass_one, normSq] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f
  refine b.trans ((mul_le_mul_of_nonneg_left (lo.trans sq) (by positivity)).trans_eq ?_)
  ring

theorem en_seed : W.en (W.iterate 0) ≤ 4 := by
  have z : len W.seed ^ 2 = 1 := by simp [len_sq, seed, normSq]
  rw [iterate]
  exact (W.en_le _).trans_eq (by rw [z, mul_one])

end Window
end BGT.Walks
