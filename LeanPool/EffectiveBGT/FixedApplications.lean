/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FixedRank
public import LeanPool.EffectiveBGT.ExplicitCorollaries

/-! # Fixed applications in the approximate-group development -/

@[expose] public section

namespace BGT.Fixed
open LogRank Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {p r : ℕ}

attribute [local irreducible] count length loss param scale threshold growthParam minimumRadius

open Classical in
theorem count_pos (hp : 0 < p) : 0 < count p := by
  unfold count loss
  positivity

open Classical in
theorem price_pos (c n m : ℕ) : 0 < price c n m := by
  induction n generalizing m with
  | zero => simp [price]
  | succ n ih =>
    rw [price]
    exact Nat.mul_pos (ih _) (by positivity)

open Classical in
theorem length_pos (k : ℕ) : 0 < length k := by
  rw [length, scale, start]
  exact Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (price_pos _ _ _) (by positivity))) (by decide)

open Classical in
theorem fifth_structure (hp : 2 ≤ p) (one : (1 : G) ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (bound : (S ^ 5).card ≤ p * S.card) :
    ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal), Finite I ∧
      (I.map U.subtype : Set G) ⊆ (↑((S ^ 2) ^ length p) : Set G) ∧
      (∃ _ : Group.IsNilpotent (U ⧸ I), 2 ^ Group.nilpotencyClass (U ⧸ I) ≤ p ^ 2) ∧
      ((S ^ 2).image (QuotientGroup.mk (s := U))).card ≤ count p := by
  obtain ⟨B, hB, c, cover⟩ := Balls.centers (K := p) one sym (by exact_mod_cast bound)
  rw [Nat.floor_natCast] at c
  have sq : (S ^ 2) ^ 2 ⊆ B * S ^ 2 := by rw [← pow_mul]; exact cover
  have cu : B ⊆ (S ^ 2) ^ 3 := by
    rw [← pow_mul]; exact hB.trans (pow_subset_pow_right one (by decide))
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have st := Fixed.logRankSubgroup p h G (S ^ 2) (one_mem_pow one) (Balls.symmetric sym _)
    ⟨B, cu, Nat.cast_le.mpr c, sq⟩
  rw [Nat.ceil_natCast, max_eq_right hp, Nat.floor_natCast] at st
  obtain ⟨U, I, hn, fin, sm, _, nil, _, idx⟩ := st
  exact ⟨U, I, hn, fin, sm, nil, idx⟩

open Classical in
theorem explicitDoubling : ExplicitDoubling := by
  intro K _ k M G inst dec A S ne size one sym sub
  have hk : 2 ≤ k := le_max_left _ _
  let R := 2 * k ^ 4
  have hr : 2 ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
  have p := hr.trans (Nat.le_self_pow (by decide : 6 ≠ 0) R)
  obtain ⟨Y, X, y, inv, grow, cx, cov⟩ := differences (Local.bound_param K)
    (Local.param_pos K) ne size
  obtain ⟨U, I, hn, fi, _, ⟨nil, h⟩, idx⟩ := Fixed.fifth_structure p y inv grow
  rw [← pow_mul] at h
  unfold M threshold at sub ⊢
  exact criterion one sym sub U I h ((coset_product U cov).trans (Nat.mul_le_mul cx idx))

open Classical in
theorem at_ball {M L : ℕ} (em : count p = M) (el : length p = L)
    (one : (1 : G) ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (gen : Subgroup.closure (S : Set G) = ⊤)
    (hp : 2 ≤ p) {t : ℕ} (ht : M ≤ t) (len : t * (2 * L) ≤ r)
    (grow : (S ^ (5 * t)).card ≤ p * (S ^ t).card) {D : ℕ} (cost : p ^ 2 ≤ D) :
    Structure G M D (↑(S ^ r)) := by
  rw [mul_comm 5, pow_mul] at grow
  obtain ⟨U, I, hn, fin, sm, ⟨nil, h⟩, idx⟩ :=
    Fixed.fifth_structure hp (one_mem_pow one) (Balls.symmetric sym t) grow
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
theorem explicitGrowth : ExplicitGrowth := by
  intro d hd G inst dec S one sym gen r hr bound
  rw [minimumRadius] at hr
  obtain ⟨big, room⟩ := max_le_iff.mp hr
  rcases le_or_gt d (1 / 2) with low|high
  · exact full_structure (fill one sym gen big low bound) _ _
  have hp := growth_param hd
  have np := count_pos (lt_of_lt_of_le (by decide : 0 < 2) hp)
  have mp : 0 < 2 * length (growthParam d) := Nat.mul_pos (by decide) (length_pos _)
  obtain ⟨t, ht, len, grow⟩ := choose_ball one big np mp room bound
  exact Fixed.at_ball rfl rfl one sym gen hp ht len grow (class_budget high)

open Classical in
theorem explicitAbsoluteGrowth : ExplicitAbsoluteGrowth := by
  intro d hd G inst dec S one sym gen r hr bound
  have big : (1 : ℝ) ≤ S.card := by
    exact_mod_cast (show 1 ≤ S.card from card_pos.mpr ⟨_, one⟩)
  obtain ⟨V, _, N, hn, fi, idx, fin, _, sm, nil, c⟩ :=
    Fixed.explicitGrowth d hd G S one sym gen r hr (bound.trans (le_mul_of_one_le_right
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

open Classical in
theorem explicitMargulis : ExplicitMargulis := by
  intro X mx G gr act iso K hK cov x finite k M
  obtain ⟨F, c, cover⟩ := cov x
  have pos : 0 < M := by
    have hk : 2 ≤ k := le_max_left _ _
    unfold M threshold
    exact Nat.mul_pos (by positivity) (count_pos (by positivity))
  apply Displacement.at_radius iso x pos c cover finite
  intro A S ne size one sym sub
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have e := Fixed.explicitDoubling K hk G A S ne size one sym
  rw [Nat.ceil_natCast] at e
  exact e sub

end BGT.Fixed
