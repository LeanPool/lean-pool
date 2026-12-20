/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Budget
public import Mathlib.Data.Finset.Powerset

/-! # Mode Packing -/

@[expose] public section

noncomputable section
namespace Twist.Lower
variable {n : ℕ} [NeZero n]

/-- Each nonzero mode has a coordinate at distance at least a quarter turn. -/
def Separated (s : Finset (ZMod n)) : Prop :=
  ∀ k : ZMod n, k ≠ 0 → ∃ a ∈ s, 1 / 4 ≤ rho (k * a)

/-- Coordinates of mode `k` whose distance from zero is at least an eighth turn. -/
def bigSet (s : Finset (ZMod n)) (k : ZMod n) : Finset (ZMod n) :=
  s.filter fun a => 1 / 8 ≤ rho (k * a)

/-- The mode has a positive annihilator bounded in terms of its large coordinates. -/
def shortOrder (s : Finset (ZMod n)) (k : ZMod n) : Prop :=
  ∃ u : ℕ, 0 < u ∧ u ≤ 5 ^ (bigSet s k).card ∧ (u : ZMod n) * k = 0

theorem rho_neg (x : ZMod n) : rho (-x) = rho x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [rho, rho, ZMod.neg_val, ite_eq_right hx]
  have := ZMod.val_lt x
  congr 2
  omega

private theorem rho_small {x : ZMod n} (h : 4 * x.val < n) : rho x < 1 / 4 := by
  rw [rho, div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)]
  have ht : (4 : ℝ) * (min x.val (n - x.val) : ℕ) < n :=
    by exact_mod_cast (show 4 * min x.val (n - x.val) < n by omega)
  linarith

private def quarter (x : ZMod n) : Fin 4 :=
  ⟨4 * x.val / n, (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (by decide))⟩

private theorem close_quarters {x y : ZMod n} (h : quarter x = quarter y) :
    rho (x - y) < 1 / 4 := by
  have he : 4 * x.val / n = 4 * y.val / n := congrArg Fin.val h
  rcases le_total y.val x.val with hle | hle
  · apply rho_small
    rw [ZMod.val_sub hle]
    have := quarter_bound he
    omega
  · rw [← rho_neg, neg_sub]
    apply rho_small
    rw [ZMod.val_sub hle]
    have := quarter_bound he.symm
    omega

private theorem close_small {x y : ZMod n} (hx : rho x < 1 / 8) (hy : rho y < 1 / 8) :
    rho (x - y) < 1 / 4 := by
  have h (u : ZMod n) (hu : rho u < 1 / 8) : 8 * u.val < n ∨ 8 * (-u).val < n := by
    rw [rho, div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)] at hu
    have hi : 8 * min u.val (n - u.val) < n := by
      exact_mod_cast (show (8 : ℝ) * (min u.val (n - u.val) : ℕ) < n by linarith)
    rw [ZMod.neg_val]
    split <;> omega
  rcases h x hx with ax|ax <;> rcases h y hy with ay|ay
  · exact close_quarters (Fin.ext ((Nat.div_eq_of_lt (by omega : 4 * x.val < n)).trans
      (Nat.div_eq_of_lt (by omega : 4 * y.val < n)).symm))
  · rw [sub_eq_add_neg]
    exact rho_small (by have := ZMod.val_add_le x (-y); omega)
  · rw [← rho_neg, neg_sub, sub_eq_add_neg]
    exact rho_small (by have := ZMod.val_add_le y (-x); omega)
  · rw [← rho_neg, neg_sub, show y - x = -x - -y by abel]
    exact close_quarters (Fin.ext ((Nat.div_eq_of_lt (by omega : 4 * (-x).val < n)).trans
      (Nat.div_eq_of_lt (by omega : 4 * (-y).val < n)).symm))

private def tag (J : Finset (ZMod n)) (k : ZMod n) (i : J) := quarter (k * i.val)

theorem pack_support {s : Finset (ZMod n)} (hs : Separated s) (J : Finset (ZMod n)) :
    (Finset.univ.filter fun k => bigSet s k = J).card ≤ 4 ^ J.card := by
  have hcard : (Finset.univ : Finset (↥J → Fin 4)).card = 4 ^ J.card := by
    simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (tag J) (fun _ _ => Finset.mem_univ _)
  intro k hk l hl he
  by_contra hkl
  obtain ⟨a, ha, hbig⟩ := hs (k - l) (sub_ne_zero.mpr hkl)
  rw [sub_mul] at hbig
  apply (not_lt.mpr hbig)
  by_cases hj : a ∈ J
  · exact close_quarters (congrFun he ⟨a, hj⟩)
  have hsmall (q : ZMod n) (heq : bigSet s q = J) : rho (q * a) < 1 / 8 := by
    apply lt_of_not_ge
    intro hh
    exact hj (heq ▸ Finset.mem_filter.mpr ⟨ha, hh⟩ : a ∈ J)
  exact close_small (hsmall k (Finset.mem_filter.mp hk).2) (hsmall l (Finset.mem_filter.mp hl).2)

theorem count_support {s : Finset (ZMod n)} (hs : Separated s) (A : Finset (ZMod n))
    (j : ℕ) (hA : ∀ k ∈ A, (bigSet s k).card = j) :
    A.card ≤ 2 * 4 ^ j * s.card.choose j := by
  let f := fun J : Finset (ZMod n) => Finset.univ.filter fun k => bigSet s k = J
  have hsub : A ⊆ (s.powersetCard j).biUnion f := by
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨bigSet s k, Finset.mem_powersetCard.mpr
      ⟨Finset.filter_subset _ _, hA k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    A.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ J ∈ s.powersetCard j, (f J).card := Finset.card_biUnion_le
    _ ≤ ∑ _J ∈ s.powersetCard j, 4 ^ j := Finset.sum_le_sum fun J hJ => by
      simpa only [(Finset.mem_powersetCard.mp hJ).2] using pack_support hs J
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      rw [mul_comm (s.card.choose j), mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)

private theorem rho_mul_le (u : ℕ) (x : ZMod n) :
    rho ((u: ZMod n) * x) ≤ u * rho x := by
  have h (a : ZMod n) : rho ((u: ZMod n) * a) ≤ (u : ℝ) * a.val / n := by
    unfold rho
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hu : (u : ZMod n).val ≤ u := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
    exact_mod_cast (min_le_left _ _ |>.trans
      ((ZMod.val_mul_le _ _).trans (Nat.mul_le_mul_right _ hu)))
  rcases le_total x.val (n - x.val) with hle | hle
  · conv_rhs => unfold rho; rw [min_eq_left hle, ← mul_div_assoc]
    exact h x
  · have hx : x ≠ 0 := by
      intro e
      subst x
      rw [ZMod.val_zero, Nat.sub_zero] at hle
      exact NeZero.ne n (Nat.eq_zero_of_le_zero hle)
    conv_rhs => unfold rho; rw [min_eq_right hle, ← mul_div_assoc, ← (show
      (-x).val = n - x.val by rw [ZMod.neg_val, ite_eq_right hx])]
    rw [← rho_neg, ← mul_neg]
    exact h (-x)

theorem extra_coordinate {s : Finset (ZMod n)} (hs : Separated s) (k : ZMod n)
    (hnot : ¬shortOrder s k) :
    ∃ a ∈ s, a ∉ bigSet s k ∧ 1 / 4 ≤ (5 : ℝ) ^ (bigSet s k).card * rho (k * a) := by
  let J := bigSet s k
  let L := 5 ^ J.card
  let code (u : Fin (L + 1)) := tag J ((u.val: ZMod n) * k)
  have hcard : Fintype.card (↥J → Fin 4) < Fintype.card (Fin (L + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left (by decide : 4 ≤ 5) _)
  obtain ⟨u, v, huv, hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  wlog hu : v.val ≤ u.val generalizing u v
  · exact this v u huv.symm hcode.symm (le_of_not_ge hu)
  let q := u.val - v.val
  have hq : 0 < q := Nat.sub_pos_of_lt (lt_of_le_of_ne hu (fun h => huv (Fin.ext h.symm)))
  have hq' : q ≤ L := by have := u.isLt; unfold q; omega
  have hqk : (q: ZMod n) * k ≠ 0 := fun hh => hnot ⟨q, hq, hq', hh⟩
  obtain ⟨a, ha, hlarge⟩ := hs _ hqk
  have hna : a ∉ J := by
    intro hm
    rw [show (q: ZMod n) = (u.val: ZMod n) - v.val by exact Nat.cast_sub hu, sub_mul,
      sub_mul] at hlarge
    exact (not_lt.mpr hlarge) (close_quarters (congrFun hcode ⟨a, hm⟩))
  refine ⟨a, ha, hna, ?_⟩
  rw [mul_assoc] at hlarge
  exact (hlarge.trans (rho_mul_le _ _)).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hq') (rho_nn _))

private theorem count_roots (u : ℕ) (hu : 0 < u) :
    (Finset.univ.filter fun k : ZMod n => (u: ZMod n) * k = 0).card ≤ u := by
  conv_rhs => rw [← Finset.card_range u]
  apply Finset.card_le_card_of_injOn (fun k : ZMod n => u * k.val / n)
  · intro k _
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
      (Nat.mul_lt_mul_of_pos_left k.val_lt hu))
  · have h (x : ZMod n) (hx : (u: ZMod n) * x = 0) : n * (u * x.val / n) = u * x.val := by
      have e : ((u * x.val : ℕ) : ZMod n) = 0 := by simpa using hx
      have hz := congrArg ZMod.val e
      rw [ZMod.val_natCast, ZMod.val_zero] at hz
      simpa only [hz, zero_add] using Nat.mod_add_div (u * x.val) n
    intro k hk l hl he
    apply ZMod.val_injective n
    apply Nat.eq_of_mul_eq_mul_left hu
    exact (h k (Finset.mem_filter.mp hk).2).symm.trans
      ((congrArg (n*·) he).trans (h l (Finset.mem_filter.mp hl).2))

theorem count_short {s : Finset (ZMod n)} (A : Finset (ZMod n))
    (j : ℕ) (hA : ∀ k ∈ A, shortOrder s k ∧ (bigSet s k).card = j) :
    A.card ≤ 4 * 25 ^ j := by
  let f := fun u : ℕ => Finset.univ.filter fun k : ZMod n => (u: ZMod n) * k = 0
  have hsub : A ⊆ (Finset.Icc 1 (5 ^ j)).biUnion f := by
    intro k hk
    obtain ⟨⟨u, hu, hu', he⟩, hj⟩ := hA k hk
    rw [hj] at hu'
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu, hu'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  calc
    A.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.Icc 1 (5 ^ j), (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.Icc 1 (5 ^ j), 5 ^ j := Finset.sum_le_sum fun i hi =>
      (count_roots i (Finset.mem_Icc.mp hi).1).trans (Finset.mem_Icc.mp hi).2
    _ = 25 ^ j := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, ← mul_pow]
      norm_num
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end Twist.Lower
