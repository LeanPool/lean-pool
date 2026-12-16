/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitCorollariesStatement

/-! # Polynomial in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.LogRank
open Finset
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n b : ℕ} {W X : Finset G}

open Classical in
/-- An increasing finite central series for the ambient subgroup. -/
structure Series (U : Subgroup G) (Z : ℕ → Subgroup G) (c : ℕ) : Prop where
  top : Z c = U
  le : ∀ i, Z i ≤ U
  mono : Monotone Z
  normal : ∀ i {x y : G}, x ∈ U → y ∈ Z i → x⁻¹ * y * x ∈ Z i
  comm : ∀ i {x y : G}, x ∈ U → y ∈ Z (i + 1) → x * y * x⁻¹ * y⁻¹ ∈ Z i

open Classical in
theorem in_pow (h : ∀ x ∈ W, x ∈ U) (n : ℕ) : ∀ x ∈ W ^ n, x ∈ U := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
    exact U.mul_mem (ih _ hy) (h _ hz)

open Classical in
theorem powers_cover (cov : W ^ 2 ⊆ X * W) (n : ℕ) : W ^ (n + 1) ⊆ X ^ n * W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ W (n + 1), pow_succ X, mul_assoc]
    exact (mul_subset_mul ih (Finset.Subset.refl _)).trans (by
      rw [mul_assoc, ← sq]; exact mul_subset_mul (Finset.Subset.refl _) cov)

open Classical in
theorem mul_pow {x y : G} {m : ℕ} (a : x ∈ W ^ n) (b : y ∈ W ^ m) : x * y ∈ W ^ (n + m) := by
  rw [pow_add]; exact mul_mem_mul a b

open Classical in
theorem pad {x : G} {m : ℕ} (one : (1 : G) ∈ W) (h : x ∈ W ^ n) (le : n ≤ m) :
    x ∈ W ^ m := pow_subset_pow_right one le h

namespace Series
variable (S : Series U Z c)
include S

open Classical in
omit [DecidableEq G] in
theorem times {x y z w : G} (h : x⁻¹ * y ∈ Z i) (k : z⁻¹ * w ∈ Z i) (hz : z ∈ U) :
    (x * z)⁻¹ * (y * w) ∈ Z i := by
  simpa only [mul_assoc, mul_inv_rev, mul_inv_cancel_left] using
    (Z i).mul_mem (S.normal i hz h) k

open Classical in
omit S [DecidableEq G] in
theorem chain {x y z : G} (h : x⁻¹ * y ∈ Z i) (k : y⁻¹ * z ∈ Z i) :
    x⁻¹ * z ∈ Z i := by
  simpa only [mul_assoc, mul_inv_cancel_left] using (Z i).mul_mem h k

open Classical in
/-- The finite pool of elements obtained by repeatedly taking commutators with `x`. -/
def pool (x : G) : ℕ → Finset G → Finset G
  | 0, _ => {1}
  | i + 1, Y => Y ∪ pool x i (Y.image (fun z => x⁻¹ * z * x * z⁻¹))

open Classical in
omit S in
theorem pool_one (x : G) (Y : Finset G) (i : ℕ) : (1 : G) ∈ pool x i Y := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih => rw [pool]; exact mem_union_right _ (ih _)

open Classical in
omit S in
theorem pool_size (x : G) (Y : Finset G) (i : ℕ) :
    (pool x i Y).card ≤ i * Y.card + 1 := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih =>
    rw [pool, Nat.succ_mul]
    apply (card_union_le _ _).trans
    rw [add_comm (i * Y.card), add_assoc]
    exact Nat.add_le_add_left ((ih _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ card_image_le) _)) _

open Classical in
theorem pool_in {x : G} (hx : x ∈ U) {Y : Finset G} (hy : ∀ y ∈ Y, y ∈ Z i) :
    ∀ z ∈ pool x i Y, z ∈ Z i := by
  induction i generalizing Y with
  | zero => simp [pool]
  | succ i ih =>
    rw [pool]
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact hy z h
    apply S.mono (Nat.le_succ i)
    apply ih _ z h
    intro w hw
    obtain ⟨y, m, rfl⟩ := mem_image.mp hw
    simpa using S.comm i (U.inv_mem hx) (hy _ m)

open Classical in
theorem conj {x : G} (hx : x ∈ U) (j : ℕ) {Y : Finset G} (hy : ∀ y ∈ Y, y ∈ Z i)
    {y : G} (m : y ∈ Y) :
    ∃ z ∈ (pool x i Y) ^ ((j + 1) ^ i), z⁻¹ * ((x ^ j)⁻¹ * y * x ^ j) ∈ Z 0 := by
  induction j generalizing i Y y with
  | zero =>
    cases i with
    | zero => exact ⟨1, one_mem_pow (pool_one _ _ _), by simpa using hy _ m⟩
    | succ i => exact ⟨y, by simp [pool, m], by simp⟩
  | succ j ih =>
    cases i with
    | zero => exact ⟨1, one_mem_pow (pool_one _ _ _), by
        simpa using S.normal 0 (U.pow_mem hx (j + 1)) (hy _ m)⟩
    | succ i =>
      let f := fun z : G => x⁻¹ * z * x * z⁻¹
      have low : ∀ a ∈ Y.image f, a ∈ Z i := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
        simpa [f] using S.comm i (U.inv_mem hx) (hy _ hb)
      obtain ⟨a, ma, ea⟩ := ih low (mem_image_of_mem f m)
      obtain ⟨b, mb, eb⟩ := ih hy m
      have ub := S.le _ (in_pow (S.pool_in hx hy) _ _ mb)
      refine ⟨a * b,?_,?_⟩
      · have inc : pool x i (Y.image f) ⊆ pool x (i + 1) Y := by
          rw [pool]; exact subset_union_right
        apply pad (pool_one _ _ _) (mul_pow (Finset.pow_subset_pow_left inc ma) mb)
        rw [pow_succ _ i, pow_succ (j + 1 + 1) i]
        rw [add_comm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      · have h := S.times ea eb ub
        convert h using 2
        unfold f
        rw [pow_succ' x]
        group

open Classical in
theorem collect {x : G} (hx : x ∈ U) (hy : ∀ y ∈ X, y ∈ Z i)
    {z : G} (m : z ∈ X ^ n) :
    ∃ j ≤ n, ∃ w ∈ (pool x i (X.erase x)) ^ (n * (n + 1) ^ i), (x ^ j * w)⁻¹ * z ∈ Z 0 := by
  let Y := pool x i (X.erase x)
  have one : (1 : G) ∈ Y := pool_one _ _ _
  have sub : ∀ y ∈ X.erase x, y ∈ Z i := fun y h => hy y (mem_of_mem_erase h)
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, mem_one] at m
    exact ⟨0, le_rfl, 1, one_mem_pow one, by simp [m]⟩
  | succ n ih =>
    rw [pow_succ'] at m
    obtain ⟨y, ey, v, ev, rfl⟩ := Finset.mem_mul.mp m
    obtain ⟨j, hj, w, mw, ew⟩ := ih ev
    have le : n * (n + 1) ^ i ≤ n * (n + 2) ^ i :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    by_cases h : y = x
    · subst y
      refine ⟨j + 1, by omega, w, pad one mw (le.trans (Nat.mul_le_mul_right _ (by omega))),?_⟩
      simpa only [pow_succ' x, mul_assoc, mul_inv_rev, inv_mul_cancel_left] using ew
    obtain ⟨a, ma, ea⟩ := S.conj hx j sub (mem_erase.mpr ⟨h, ey⟩)
    have uw := S.le _ (in_pow (S.pool_in hx sub) _ _ mw)
    refine ⟨j, by omega, a * w, pad one (mul_pow ma mw) ?_,?_⟩
    · rw [Nat.succ_mul, add_comm _ ((n + 1 + 1) ^ i)]
      exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) le
    have e : (x ^ j * a)⁻¹ * (y * x ^ j) ∈ Z 0 := by
      simpa only [mul_assoc, mul_inv_rev] using ea
    rw [← mul_assoc (x ^ j)]
    apply chain (S.times e (show w⁻¹ * w ∈ Z 0 by simp) uw)
    simpa only [mul_assoc, mul_inv_rev, inv_mul_cancel_left] using ew

open Classical in
/-- The polynomial bound on the number of cosets of `I` needed to cover each power of `X`. -/
def Count (I : Subgroup G) (X : Finset G) (d : ℕ) :=
  ∀ n : ℕ, ∃ F : Finset G, F.card ≤ (n + 1) ^ d ∧
    ∀ z ∈ X ^ n, ∃ r ∈ F, r⁻¹ * z ∈ I

open Classical in
theorem count (sub : ∀ x ∈ X, x ∈ Z i) (size : X.card ≤ b) :
    Count (Z 0) X (degree i b) := by
  induction i generalizing X b with
  | zero =>
    intro n
    exact ⟨{1}, by simp [degree], fun z hz => ⟨1, by simp, by simpa using in_pow sub n _ hz⟩⟩
  | succ i ih =>
    suffices ∀ (h : ℕ) (B : Finset G), B.card ≤ h → ∀ {Y : Finset G} {d : ℕ},
        (∀ y ∈ Y, y ∈ Z (i + 1)) → Y.card ≤ d → (∀ y ∈ Y, y ∈ Z i ∨ y ∈ B) →
        Count (Z 0) Y (level (i + 1) (degree i) h d) by
      rw [degree]
      exact this b X size sub size fun _ hy => Or.inr hy
    intro h
    induction h with
    | zero =>
      intro B hb Y d low small hi
      have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
      rw [level]
      exact ih (fun y hy => (hi y hy).resolve_right (by simp [e])) small
    | succ h step =>
      intro B hb Y d low small hi
      by_cases existsBad : ∃ x ∈ Y, x ∉ Z i
      · obtain ⟨x, hx, bad⟩ := existsBad
        have E := (hi _ hx).resolve_left bad
        let V := pool x (i + 1) (Y.erase x)
        have ux := S.le _ (low x hx)
        have rem : ∀ y ∈ Y.erase x, y ∈ Z (i + 1) := fun y hy => low y (mem_of_mem_erase hy)
        have vs : V.card ≤ (i + 1 + 1) * d + 1 := (pool_size _ _ _).trans
          (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) (card_erase_le.trans small)) _)
        have top : ∀ y ∈ V, y ∈ Z i ∨ y ∈ B.erase x := by
          intro y hy
          rw [show V = _ from pool.eq_2 _ _ _] at hy
          rcases mem_union.mp hy with l|r
          · exact (hi y (mem_of_mem_erase l)).imp_right fun a =>
              mem_erase.mpr ⟨(mem_erase.mp l).1, a⟩
          left
          apply S.pool_in ux _ y r
          intro a ha
          obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
          simpa using S.comm i (U.inv_mem ux) (rem _ hz)
        have cv := step (B.erase x) (by rw [card_erase_of_mem E]; omega)
          (S.pool_in ux rem) vs top
        intro n
        obtain ⟨F, sz, cov⟩ := cv (n * (n + 1) ^ (i + 1))
        refine ⟨((range (n + 1)).image (x^·)) * F, card_mul_le.trans ?_,?_⟩
        · rw [level, pow_add, pow_one, pow_mul]
          apply Nat.mul_le_mul (card_image_le.trans (card_range _).le)
          apply sz.trans
          apply Nat.pow_le_pow_left
          apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n + 1) (Nat.le_succ (i + 1 + 1)))
          rw [pow_succ _ (i + 1)]
          have a := Nat.one_le_pow (i + 1) (n + 1) (by omega)
          nlinarith
        intro z hz
        obtain ⟨j, hj, w, mw, ew⟩ := S.collect ux low hz
        obtain ⟨r, mr, er⟩ := cov _ mw
        exact ⟨x ^ j * r, mul_mem_mul (mem_image_of_mem _ (mem_range.mpr (by omega : j < n + 1)))
            mr,
          chain (y := x ^ j * w) (by simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
              using er) ew⟩
      push Not at existsBad
      -- Use an empty exceptional alphabet at the next stage.
      have cv := step ∅ (by simp) (Y := Y) (d := (i + 1 + 1) * d + 1) low
        (small.trans (by nlinarith)) (fun y hy => Or.inl (existsBad y hy))
      intro n
      obtain ⟨F, sz, cov⟩ := cv n
      refine ⟨F, sz.trans (Nat.pow_le_pow_right (by omega) ?_), cov⟩
      rw [level]
      nlinarith


open Classical in
theorem growth (one : (1 : G) ∈ W) (incl : ∀ x ∈ Z 0, x ∈ W)
    (cov : W ^ 2 ⊆ X * W) (sub : ∀ x ∈ X, x ∈ U) (size : X.card ≤ b) (n : ℕ) :
    (W ^ n).card ≤ (n + 1) ^ degree c (b + 1) * (W ^ 2).card := by
  obtain ⟨F, sz, h⟩ := S.count (i := c) (by rwa [S.top]) (size.trans (Nat.le_succ _)) n
  apply le_trans _ (Nat.mul_le_mul_right _ sz)
  apply le_trans _ (Finset.card_mul_le (s := F))
  apply card_le_card
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp (powers_cover cov n (pad one hz (Nat.le_succ _)))
  obtain ⟨r, mr, er⟩ := h _ hx
  rw [sq]
  exact Finset.mem_mul.mpr ⟨r, mr, _, mul_mem_mul (incl _ er) hy, by group⟩

open Classical in
theorem good (one : (1 : G) ∈ W) (incl : ∀ x ∈ Z 0, x ∈ W)
    (cov : W ^ 2 ⊆ X * W) (sub : ∀ x ∈ X, x ∈ U) (size : X.card ≤ b) (u : ℕ) :
    ∃ t, u ≤ t ∧ t ≤ upper u ∧ (W ^ (64 * t)).card ≤ ratio c b * (W ^ t).card := by
  let d := degree c (b + 1)
  have eu : u + 1 ≤ 64 ^ (u + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have two : 2 ≤ 64 ^ (u + 1) := (by decide : 2 ≤ 64 ^ 1).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! h
  have more (j : ℕ) (hj : j ≤ u + 4) :
      ratio c b ^ j * (W ^ 2).card ≤ (W ^ (64 ^ (u + 1 + j))).card := by
    induction j with
    | zero => simpa using card_le_card (pow_subset_pow_right one two)
    | succ j ih =>
      have t := h (64 ^ (u + 1 + j)) ((Nat.le_succ u).trans (eu.trans
        (Nat.pow_le_pow_right (by decide) (by omega)))) (Nat.pow_le_pow_right (by decide)
          (show u + 1 + j ≤ 2 * u + 5 by omega))
      rw [← Nat.add_assoc, pow_succ' (ratio c b), mul_assoc, pow_succ' 64]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans t.le
  have q := (more (u + 4) le_rfl).trans (S.growth one incl cov sub size _)
  have bad := Nat.le_of_mul_le_mul_right q (card_pos.mpr ⟨_, one_mem_pow one⟩)
  let a := u + 1 + (u + 4)
  have bound : 64 ^ a + 1 ≤ 64 ^ (a + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow a 64 (by decide)
    omega
  apply (not_lt_of_ge (bad.trans (Nat.pow_le_pow_left bound d)))
  unfold ratio
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  change (a + 1) * d < 4 * (d + 1) * (u + 4)
  unfold a
  nlinarith

end Series
end BGT.LogRank
