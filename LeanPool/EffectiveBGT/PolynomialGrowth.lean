/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitDoubling

/-! # Polynomial growth in the approximate-group development -/

@[expose] public noncomputable section

namespace BGT.LogRank
open Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {p n m q r : ℕ} {d : ℝ}

attribute [local irreducible] index power size chartParam colours growthParam radius

open Classical in
theorem index_pos (hp : 0 < p) : 0 < index p := by
  unfold index colours size
  positivity

open Classical in
theorem cost_pos (c n m : ℕ) : 0 < cost c n m := by
  induction n generalizing m with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, upper]
    exact Nat.mul_pos (ih _) (by positivity)

open Classical in
theorem power_pos (k : ℕ) : 0 < power k := by
  rw [power, windowPower, lastScale, upper]
  exact Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (cost_pos _ _ _) (by positivity))) (by decide)

open Classical in
theorem growth_param (hd : 0 < d) : 2 ≤ growthParam d := by
  rw [growthParam]
  exact (by decide : 2 ≤ 25 ^ 1).trans (Nat.pow_le_pow_right (by decide) (Nat.ceil_pos.mpr hd))

open Classical in
theorem class_budget (hd : 1 / 2 < d) : growthParam d ^ 2 ≤ 2^⌊30 * d⌋₊ := by
  have e : 10*⌈d⌉₊ ≤ ⌊30 * d⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ d)]
  rw [growthParam, ← pow_mul]
  apply (Nat.pow_le_pow_left (by decide : 25 ≤ 2 ^ 5) _).trans
  rw [← pow_mul, show 5 * (⌈d⌉₊*2) = 10*⌈d⌉₊ by ring]
  exact Nat.pow_le_pow_right (by decide) e

open Classical in
theorem choose_scales (big : 16 ≤ r) (room : (5 * n * m) ^ 2 ≤ r) :
    ∃ q : ℕ, 0 < q ∧ 5 ^ q * n * m ≤ r ∧ r ≤ 25 ^ q := by
  let j := Nat.log 5 r / 2
  have a : (5 ^ j) ^ 2 ≤ r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show j * 2 ≤ Nat.log 5 r by unfold j; omega)).trans
      (Nat.pow_log_le_self _ (by omega))
  refine ⟨j + 1, by omega,?_,?_⟩
  · rw [pow_succ, mul_assoc, mul_assoc]
    have b : 5 ^ j * (5 * n * m) ≤ r := by
      have e : (5 ^ j * (5 * n * m)) ^ 2 ≤ r ^ 2 := by
        rw [_root_.mul_pow, sq r]
        exact Nat.mul_le_mul a room
      exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge e)
    simpa only [mul_assoc] using b
  rw [show 25 = 5 ^ 2 by decide, ← pow_mul]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 5) r).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold j; omega))

open Classical in
theorem choose_ball (one : (1 : G) ∈ S) (big : 16 ≤ r) (np : 1 ≤ n) (mp : 1 ≤ m)
    (room : (5 * n * m) ^ 2 ≤ r) (bound : ((S ^ r).card : ℝ) ≤ (r : ℝ) ^ d * S.card) :
    ∃ t ≥ n, t * m ≤ r ∧ (S ^ (5 * t)).card ≤ growthParam d * (S ^ t).card := by
  obtain ⟨j, hj, b, h⟩ := choose_scales big room
  have e : (r : ℝ) ^ d ≤ ((growthParam d) ^ j : ℕ) := by
    apply (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ r by omega) : (1 : ℝ) ≤ r) (Nat.le_ceil d)).trans
    rw [Real.rpow_natCast, growthParam]
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    rw [← pow_mul, mul_comm ⌈d⌉₊, pow_mul]
    exact Nat.pow_le_pow_left h _
  have small : (S ^ r).card ≤ (growthParam d) ^ j * S.card := by
    exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
  have goal : ∃ i < j, (S ^ (5 * (5 ^ i * n))).card ≤ growthParam d * (S ^ (5 ^ i * n)).card := by
    by_contra! fail
    have grow (i : ℕ) (hi : i < j) :
        (growthParam d) ^ (i + 1) * S.card < (S ^ (5 ^ (i + 1) * n)).card := by
      rw [pow_succ' 5, mul_assoc]
      apply lt_of_le_of_lt _ (fail i hi)
      induction i with
      | zero =>
        rw [pow_one, pow_zero, one_mul]
        exact Nat.mul_le_mul_left _ (card_le_card (into_power one np))
      | succ i ih =>
        rw [pow_succ' (growthParam d) (i + 1), mul_assoc]
        have w := (ih (by omega)).trans (fail i (by omega)).le
        rw [pow_succ' 5 i, mul_assoc]
        exact Nat.mul_le_mul_left _ w
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have low := Nat.le_trans (Nat.le_mul_of_pos_right _ mp) b
    exact (grow i (by omega)).not_ge ((card_le_card (pow_subset_pow_right one low)).trans small)
  obtain ⟨i, hi, g⟩ := goal
  exact ⟨_, Nat.le_mul_of_pos_left _ (by positivity), (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi.le))).trans b, g⟩

open Classical in
theorem at_ball {M L : ℕ} (em : index p = M) (el : power p = L)
    (one : (1 : G) ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (gen : Subgroup.closure (S : Set G) = ⊤)
    (hp : 2 ≤ p) {t : ℕ} (ht : M ≤ t) (len : t * (2 * L) ≤ r)
    (grow : (S ^ (5 * t)).card ≤ p * (S ^ t).card) {D : ℕ} (cost : p ^ 2 ≤ D) :
    Structure G M D (↑(S ^ r)) := by
  rw [mul_comm 5, pow_mul] at grow
  obtain ⟨U, I, hn, fin, sm, ⟨nil, h⟩, idx⟩ :=
    fifth_structure hp (one_mem_pow one) (Balls.symmetric sym t) grow
  rw [em] at idx
  rw [el] at sm
  have sub : S ^ M ⊆ (S ^ t) ^ 2 := (pow_subset_pow_right one ht).trans
    (into_power (one_mem_pow one) (by decide))
  obtain ⟨fi, c⟩ := bounded_index one sym U M
    ((card_le_card (image_mono _ sub)).trans idx)
  have eq : U.relIndex (Subgroup.closure (S : Set G)) = U.index := by
    rw [gen, Subgroup.relIndex_top_right]
  have : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (eq ▸ fi.index_ne_zero)
  apply core_structure U (eq.ge.trans c) (MonoidHom.id U) Function.injective_id I (h.trans cost)
  intro x hx
  have a : x.val ∈ ((S ^ t) ^ 2) ^ L := sm ⟨x, hx, rfl⟩
  rw [← pow_mul, ← pow_mul] at a
  exact pow_subset_pow_right one len a

open Classical in
/-- Below exponent one half the whole group has already been reached. -/
theorem fill (one : (1 : G) ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (gen : Subgroup.closure (S : Set G) = ⊤)
    {R : ℕ} (big : 16 ≤ R) (low : d ≤ 1 / 2)
    (bound : ((S ^ R).card : ℝ) ≤ (R : ℝ) ^ d * S.card) : ∀ x : G, x ∈ S ^ R := by
  intro z
  by_contra outz
  have shell (i : ℕ) (le : i + 3 ≤ R) : (S ^ i).card + S.card ≤ (S ^ (i + 3)).card := by
    have step : ∃ x ∈ S ^ (i + 1 + 1), x ∉ S ^ (i + 1) := by
      by_contra! h
      have stable : S ^ (i + 1 + 1) ⊆ S ^ (i + 1) := fun _ hx => h _ hx
      have e := stable_cover one sym ⊥ (i + 1) (image_mono _ stable) z (by rw [gen]; trivial)
      obtain ⟨y, hy, eq⟩ := mem_image.mp e
      have m := QuotientGroup.eq.mp eq
      rw [Subgroup.mem_bot, inv_mul_eq_one] at m
      exact outz (pow_subset_pow_right one (by omega) (m ▸ hy : z ∈ S ^ (i + 1)))
    obtain ⟨x, hx, out⟩ := step
    let T := S.image (fun y => x * y)
    have dis : Disjoint (S ^ i) T := by
      rw [Finset.disjoint_left]
      intro z hz ht
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      apply out
      rw [pow_succ]
      simpa using mul_mem_mul hz (sym y hy)
    have sub : T ⊆ S ^ (i + 3) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      rw [pow_succ]
      exact mul_mem_mul hx hy
    have c := card_le_card (Finset.union_subset (pow_subset_pow_right one
      (by omega : i ≤ i + 3)) sub)
    rw [card_union_of_disjoint dis] at c
    have eq : T.card = S.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
    rwa [eq] at c
  have spaced (i : ℕ) (le : 3 * i + 1 ≤ R) : (i + 1) * S.card ≤ (S ^ (3 * i + 1)).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 3 * (i + 1) + 1 = 3 * i + 1 + 3 by omega, add_mul, one_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (shell _ (by omega))
  let n := (R - 1) / 3
  have e : 3 * n + 1 ≤ R := by unfold n; omega
  have t := (spaced n e).trans (card_le_card (pow_subset_pow_right one e))
  have p : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, one⟩)
  have b : ((n + 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ d := by
    apply le_of_mul_le_mul_right _ p
    exact (by exact_mod_cast t : ((n + 1 : ℕ) : ℝ) * S.card ≤ (↑(S ^ R).card : ℝ)).trans bound
  have u := b.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ R by exact_mod_cast (show 1 ≤ R by omega)) low)
  rw [← Real.sqrt_eq_rpow] at u
  have c : R ≤ 3 * (n + 1) := by unfold n; omega
  have l : 3 < n + 1 := by unfold n; omega
  have v := c.trans_lt (Nat.mul_lt_mul_of_pos_right l (show 0 < n + 1 by omega))
  apply not_lt_of_ge u
  rw [Real.sqrt_lt (by positivity) (by positivity), sq]
  exact_mod_cast v


open Classical in
theorem full_structure (full : ∀ x : G, x ∈ S ^ r) (M n : ℕ) :
    Structure G M (2 ^ n) (↑(S ^ r)) := by
  let V : Subgroup G := ⊤
  have : Finite G := Finite.of_injective (fun x : G => (⟨x, full x⟩ : ↥(S ^ r)))
    (fun _ _ h => congrArg Subtype.val h)
  obtain ⟨hn, cls⟩ := lower_quotient (G := V) 0
  exact ⟨V, inferInstance, (⊤ : Subgroup V).lowerCentralSeries 0, inferInstance, inferInstance,
    by rw [show V = ⊤ from rfl, Subgroup.index_top]; exact Nat.factorial_pos M,
    inferInstance, lower_normal V 0, fun _ _ => full _, hn,
    Nat.pow_le_pow_right (by decide) (cls.trans (Nat.zero_le _))⟩

end BGT.LogRank

namespace BGT
open LogRank Finset
open scoped Pointwise
attribute [local irreducible] index power size chartParam colours growthParam radius

open Classical in
theorem explicitGrowth : ExplicitGrowth := by
  intro d hd G inst dec S one sym gen r hr bound
  rw [radius] at hr
  obtain ⟨big, room⟩ := max_le_iff.mp hr
  rcases le_or_gt d (1 / 2) with low|high
  · exact full_structure (fill one sym gen big low bound) _ _
  have hp := growth_param hd
  have np := index_pos (lt_of_lt_of_le (by decide : 0 < 2) hp)
  have mp : 0 < 2 * power (growthParam d) := Nat.mul_pos (by decide) (power_pos _)
  obtain ⟨t, ht, len, grow⟩ := choose_ball one big np mp room bound
  exact at_ball rfl rfl one sym gen hp ht len grow (class_budget high)

open Classical in
theorem explicitAbsoluteGrowth : ExplicitAbsoluteGrowth := by
  intro d hd G inst dec S one sym gen r hr bound
  have big : (1 : ℝ) ≤ S.card := by
    exact_mod_cast (show 1 ≤ S.card from card_pos.mpr ⟨_, one⟩)
  obtain ⟨V, _, N, hn, fi, idx, fin, _, sm, nil, c⟩ :=
    explicitGrowth d hd G S one sym gen r hr (bound.trans (le_mul_of_one_le_right
      (by positivity) big))
  have sz : Nat.card N ≤ (S ^ r).card := by
    let f : N → ↥(S ^ r) := fun x => ⟨_, sm ⟨x.val, x.property, rfl⟩⟩
    have inj : Function.Injective f := by
      intro x y he
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(S ^ r) => z.val) he))
    exact (Nat.card_le_card_of_injective f inj).trans_eq
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
  obtain ⟨H, nH, iH, bH, cH⟩ := centralize V N
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c)
  exact ⟨H, nH, iH, bH.trans (Nat.mul_le_mul idx
    (Nat.factorial_le (sz.trans (Nat.le_floor bound)))), cH⟩

end BGT
