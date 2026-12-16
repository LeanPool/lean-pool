/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Frozen
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity.Finset

/-! # Stable in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.LogRank.Series
open Finset Fixed
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n D u b t d m : ℕ} {W A X Y : Finset G}

open Classical in
/-- The relative growth bound on all positive multiples of a reference scale. -/
def Stable (W : Finset G) (D t : ℕ) :=
  ∀ n : ℕ, 1 ≤ n → (W ^ (n * t)).card ≤ n ^ (2 * D) * (W ^ t).card

open Classical in
/-- Take the last scale above a polynomial threshold. -/
theorem stable_scale (one : (1 : G) ∈ W) (grow : Growth W D) (pos : 0 < D) (hu : 1 ≤ u) :
    ∃ t, u ≤ t ∧ t ≤ 2 * u ^ 2 ∧ Stable W D t := by
  let ok (t : ℕ) := t ^ (2 * D) * W.card ≤ (W ^ t).card * u ^ (2 * D)
  have lim {x : ℕ} (hx : ok x) : x ≤ 2 * u ^ 2 := by
    have e := hx.trans (Nat.mul_le_mul_right _ (grow x))
    rw [mul_right_comm _ W.card, pow_mul x, pow_mul u, ← _root_.mul_pow] at e
    have a := Nat.le_of_mul_le_mul_right e (card_pos.mpr ⟨_, one⟩)
    have h : x ^ 2 ≤ (x + 1) * u ^ 2 := le_of_not_gt fun h =>
      (Nat.pow_lt_pow_left h pos.ne').not_ge a
    by_contra! h'
    nlinarith [Nat.mul_le_mul_right (u ^ 2) (show 1 ≤ x by omega)]
  let F := (range (2 * u ^ 2 + 1)).filter ok
  have good : ok u := by
    unfold ok
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (card_le_card (into_power one hu))
  have mem : u ∈ F := mem_filter.mpr ⟨mem_range.mpr (by have := lim good; omega), good⟩
  let t := F.max' ⟨u, mem⟩
  have ht : u ≤ t := le_max' F _ mem
  have a : ok t := (mem_filter.mp (max'_mem F ⟨u, mem⟩)).2
  refine ⟨t, ht, lim a,?_⟩
  intro n hn
  by_cases e : n = 1
  · simp [e]
  have no : ¬ ok (n * t) := by
    intro w
    have l : n * t ≤ t := le_max' F _ (mem_filter.mpr
      ⟨mem_range.mpr (by have := lim w; omega), w⟩)
    nlinarith [show 2 ≤ n by omega]
  unfold ok at no a
  rw [_root_.mul_pow] at no
  apply Nat.le_of_mul_le_mul_right _ (show 0 < u ^ (2 * D) by positivity)
  rw [mul_assoc]
  exact (lt_of_not_ge no).le.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ a)

open Classical in
theorem cover_slice_at (one : (1 : G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (good : (W ^ (n + t)).card ≤ b * (W ^ t).card) (I : Subgroup G) :
    ∃ F : Finset G, F.card ≤ b ∧ slice (W ^ (n)) I ⊆ slice (W ^ (2 * t)) I * F := by
  let V := slice (W ^ (n)) I
  have small : (V * W ^ t).card ≤ b * (W ^ t).card := by
    apply le_trans _ good
    apply card_le_card
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
    exact pad one (mul_pow (mem_filter.mp hy).1 hz) (by omega)
  obtain ⟨F, sub, sz, cov⟩ := ruzsa_covering_mul (A := V) (B := W ^ t) (K := b)
    ⟨_, one_mem_pow one⟩ (by exact_mod_cast small)
  refine ⟨F⁻¹, by rw [card_inv]; exact_mod_cast sz,?_⟩
  intro x hx
  obtain ⟨y, hy, z, hz, e⟩ := Finset.mem_mul.mp (cov (slice_sym (Balls.symmetric sym _) I x hx))
  have zi : z ∈ I := by
    have : z = y⁻¹ * x⁻¹ := by rw [← e, inv_mul_cancel_left]
    rw [this]
    exact I.mul_mem (I.inv_mem (mem_filter.mp (sub hy)).2) (I.inv_mem (mem_filter.mp hx).2)
  have len : z ∈ W ^ (2 * t) := by
    obtain ⟨a, ma, v, mv, rfl⟩ := Finset.mem_div.mp hz
    rw [div_eq_mul_inv, two_mul]
    exact mul_pow ma (Balls.symmetric sym _ _ mv)
  exact Finset.mem_mul.mpr ⟨z⁻¹, mem_filter.mpr ⟨Balls.symmetric sym _ _ len, I.inv_mem zi⟩,
    y⁻¹, Finset.mem_inv.mpr ⟨y, hy, rfl⟩, by rw [← mul_inv_rev, e, inv_inv]⟩

open Classical in
theorem trivial_region (one : (1 : G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (incl : ∀ x ∈ Z 0, x ∈ W) (sub : ∀ x ∈ W, x ∈ U) :
    Region U (Z 0) W (W ^ 2).card :=
  ⟨one, sym, incl, sub, W ^ 2, le_rfl, in_pow sub _, fun _ hx =>
    Finset.mem_mul.mpr ⟨_, hx, _, one, mul_one _⟩⟩

open Classical in
theorem upgrade_growth (S : Series U Z c) (H : Region U (Z 0) W b)
    (g : Growth W D) (ht : 1 ≤ t) (st : Stable W D t) (i : ℕ) :
    Growth ((expand W (Z i) t) ^ 4) (12 * D) := by
  let E := expand W (Z i) t
  have inc : W ⊆ E := expand_left _ _
  have one := inc H.one
  intro n
  by_cases hn : n = 0
  · simpa [hn] using (card_pos.mpr (show (E ^ 4).Nonempty from ⟨_, one_mem_pow one⟩))
  have small : (W ^ (4 * n) * W).card ≤ (4 * n + 2) ^ D * W.card := by
    rw [← pow_succ]
    exact g _
  obtain ⟨X, _, cx, cov⟩ := ruzsa_covering_mul (A := W ^ (4 * n)) (B := W) (K := ↑((4 * n + 2) ^ D))
    ⟨_, H.one⟩ (by exact_mod_cast small)
  have h := st (12 * n + 1) (by omega)
  rw [add_mul, one_mul] at h
  obtain ⟨F, cf, cover⟩ := cover_slice_at H.one H.sym h (Z i)
  have bound : E ^ (4 * n) ⊆ X * (E ^ 4) * F := by
    intro y hy
    obtain ⟨z, mz, ez⟩ := S.reduce H (4 * n) i t hy
    have len := pow_subset_pow_left (n := 4 * n) (expand_bound H.one ht (Z i)) hy
    rw [← pow_mul] at len
    have sm : z⁻¹ * y ∈ slice (W ^ (12 * n * t)) (Z i) := mem_filter.mpr
      ⟨pad H.one (mul_pow (Balls.symmetric H.sym _ _ mz) len)
        (by nlinarith [Nat.mul_le_mul_left n ht]), ez⟩
    obtain ⟨a, ha, f, hf, ef⟩ := Finset.mem_mul.mp (cover sm)
    obtain ⟨x, hx, w, hw, e⟩ := Finset.mem_mul.mp (cov mz)
    have w2 : w ∈ E ^ 2 := by
      obtain ⟨l, hl, r, hr, rfl⟩ := Finset.mem_div.mp hw
      rw [div_eq_mul_inv, sq]
      exact mul_mem_mul (inc hl) (inc (H.sym _ hr))
    have p : w * a ∈ E ^ 4 := by
      rw [show 4 = 2 + 2 by decide, pow_add]
      exact mul_mem_mul w2 (into_power one (by decide) (mem_union_right _ ha))
    exact Finset.mem_mul.mpr ⟨_, mul_mem_mul hx p, _, hf, by
      rw [← mul_assoc x, e, mul_assoc, ef, mul_inv_cancel_left]⟩
  have e : (4 * n + 2) ^ D * (12 * n + 1) ^ (2 * D) ≤ (n + 1) ^ (12 * D) := by
    have np : 1 ≤ n := by omega
    have u : 4 * n + 2 ≤ (n + 1) ^ 3 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) n]
    have v : 12 * n + 1 ≤ (n + 1) ^ 4 := by
      nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) n, Nat.le_self_pow (by decide : 2 ≠ 0) n]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left u D) (Nat.pow_le_pow_left v (2 * D))).trans
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [← pow_mul]
  apply (card_le_card bound).trans
  apply card_mul_le.trans
  apply (Nat.mul_le_mul (card_mul_le.trans (Nat.mul_le_mul_right _ (Nat.cast_le.mp cx))) cf).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ e

end BGT.LogRank.Series
