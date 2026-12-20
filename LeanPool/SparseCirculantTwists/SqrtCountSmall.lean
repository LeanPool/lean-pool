/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtCountDefs

/-! Small supports give a bound on the additive order of a mode. The same
quarter - box encoding and the bound on cyclic fibers will also count large supports. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower

variable {n : ℕ} [NeZero n]

/-- Multiplication by a natural number expands phase distance by at most its size. -/
theorem rho_nat_mul_le (u : ℕ) (x : ZMod n) :
    rho ((u : ZMod n) * x) ≤ u * rho x := by
  have h (a : ZMod n) : rho ((u : ZMod n) * a) ≤ (u : ℝ) * a.val / n := by
    unfold rho
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (le_trans (min_le_left _ _) (le_trans (ZMod.val_mul_le _ _)
      (Nat.mul_le_mul_right _ (show (u : ZMod n).val ≤ u by
        rw [ZMod.val_natCast]; exact Nat.mod_le _ _))))
  rcases le_total x.val (n - x.val) with hle | hle
  · conv_rhs => unfold rho; rw [min_eq_left hle, ← mul_div_assoc]
    exact h x
  · have hx : x ≠ 0 := by
      intro e
      subst x
      rw [ZMod.val_zero, Nat.sub_zero] at hle
      exact NeZero.ne n (Nat.eq_zero_of_le_zero hle)
    conv_rhs =>
      unfold rho
      rw [min_eq_right hle, ← mul_div_assoc,
        ← (show (-x).val = n - x.val by rw [ZMod.neg_val, ite_eq_right hx])]
    rw [← rho_neg, ← mul_neg]
    exact h (-x)

/-- Off the original support the multiplied coordinates are in the central arc. -/
theorem rho_mul_off {s : Finset (ZMod n)} {σ τ : ℝ} {Q q : ℕ}
    (hσ : σ * Q ≤ τ) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    {k a : ZMod n} (ha : a ∈ s) (hout : a ∉ support s σ k) :
    rho ((q : ZMod n) * k * a) < τ := by
  have hlt : rho (k * a) < σ :=
    lt_of_not_ge fun hh => hout (Finset.mem_filter.mpr ⟨ha, hh⟩)
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mul_assoc]
  refine (rho_nat_mul_le q (k * a)).trans_lt ?_
  calc
    (q : ℝ) * rho (k * a) < (q : ℝ) * σ := mul_lt_mul_of_pos_left hlt hpos
    _ ≤ (Q : ℝ) * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ)
      ((rho_nn _).trans hlt.le)
    _ ≤ τ := by rw [mul_comm]; exact hσ

/-- The missed coordinates may be computed using only the original support. -/
theorem missed_support {s : Finset (ZMod n)} {σ τ : ℝ} {Q q : ℕ}
    (hτ : τ < 1 / 8) (hσ : σ * Q ≤ τ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (k : ZMod n) :
    missed s τ ((q : ZMod n) * k) = missed (support s σ k) τ ((q : ZMod n) * k) := by
  ext a
  constructor
  · intro ha
    obtain ⟨ha, ht⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨?_, ht⟩
    by_contra hn
    have := rho_mul_off hσ hq hqQ ha hn
    linarith
  · intro ha
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, ht⟩

/-- Record a half-open quarter interval. -/
def box (x : ZMod n) : Fin 4 :=
  ⟨4 * x.val / n, (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (by decide))⟩

theorem rho_lt_quarter {x : ZMod n} (h : 4 * x.val < n) : rho x < 1 / 4 := by
  rw [rho, div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)]
  have ht : (4 : ℝ) * (min x.val (n - x.val) : ℕ) < n :=
    by exact_mod_cast (show 4 * min x.val (n - x.val) < n by omega)
  linarith

theorem close_box {x y : ZMod n} (h : box x = box y) : rho (x - y) < 1 / 4 := by
  have he : 4 * x.val / n = 4 * y.val / n := congrArg Fin.val h
  rcases le_total y.val x.val with hle | hle
  · apply rho_lt_quarter
    rw [ZMod.val_sub hle]
    have := quarter_bound he
    omega
  · rw [← rho_neg, neg_sub]
    apply rho_lt_quarter
    rw [ZMod.val_sub hle]
    have := quarter_bound he.symm
    omega

/-- Quotient digit distinguishing preimages of multiplication by q. -/
def fiberDigit {q : ℕ} (hq : 1 ≤ q) (x : ZMod n) : Fin q :=
  ⟨q * x.val / n, (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt hq)⟩

theorem fiberDigit_injective {q : ℕ} (hq : 1 ≤ q) {x y : ZMod n}
    (he : (q : ZMod n) * x = (q : ZMod n) * y)
    (hd : fiberDigit hq x = fiberDigit hq y) : x = y := by
  have hd' : q * x.val / n = q * y.val / n := congrArg Fin.val hd
  have hm : q * x.val % n = q * y.val % n := by
    have h : ((q * x.val : ℕ) : ZMod n) = ((q * y.val : ℕ) : ZMod n) := by simpa using he
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  apply ZMod.val_injective n
  apply Nat.eq_of_mul_eq_mul_left hq
  calc
    q * x.val = q * x.val % n + n * (q * x.val / n) := (Nat.mod_add_div _ _).symm
    _ = q * y.val % n + n * (q * y.val / n) := by rw [hm, hd']
    _ = q * y.val := Nat.mod_add_div _ _

private theorem count_kernel {q : ℕ} (hq : 1 ≤ q) :
    (Finset.univ.filter fun k : ZMod n => (q : ZMod n) * k = 0).card ≤ q := by
  have h : (Finset.univ : Finset (Fin q)).card = q := by simp
  refine le_trans (b := (Finset.univ : Finset (Fin q)).card) ?_ h.le
  apply Finset.card_le_card_of_injOn (fiberDigit hq) (fun _ _ => Finset.mem_univ _)
  intro x hx y hy hd
  exact fiberDigit_injective hq
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hd

private theorem order_bound {s : Finset (ZMod n)} (hs : Separated s)
    {σ τ : ℝ} {Q j : ℕ} (hτ : τ < 1 / 8) (hσ : σ * Q ≤ τ)
    (k : ZMod n) (hj : (support s σ k).card = j) (hsmall : 8 ^ j < Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 8 ^ j ∧ (q : ZMod n) * k = 0 := by
  let J := support s σ k
  let L := 8 ^ j
  let code (u : Fin (L + 1)) (a : ↥J) := box ((u.val: ZMod n) * k * a.val)
  have hcard : Fintype.card (↥J → Fin 4) < Fintype.card (Fin (L + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, J, hj, L]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left (by decide : 4 ≤ 8) _)
  obtain ⟨u, v, huv, hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  wlog hu : v.val ≤ u.val generalizing u v
  · exact this v u huv.symm hcode.symm (le_of_not_ge hu)
  let q := u.val - v.val
  have hq : 1 ≤ q := Nat.sub_pos_of_lt (lt_of_le_of_ne hu (fun h => huv (Fin.ext h.symm)))
  have hq' : q ≤ 8 ^ j := by have := u.isLt; unfold q; change q ≤ L; omega
  refine ⟨q, hq, hq', ?_⟩
  by_contra hn
  obtain ⟨a, ha, hlarge⟩ := hs _ hn
  by_cases hm : a ∈ J
  · rw [show (q : ZMod n) = (u.val: ZMod n) - v.val by exact Nat.cast_sub hu, sub_mul,
    sub_mul] at hlarge
    exact (not_lt.mpr hlarge) (close_box (congrFun hcode ⟨a, hm⟩))
  have : rho ((q : ZMod n) * k * a) < τ := rho_mul_off hσ hq (hq'.trans hsmall.le) ha hm
  linarith

/-- If the support is small relative to the available multiplier range, every
mode has bounded additive order, independently of its support's location. -/
theorem count_small {s : Finset (ZMod n)} (hs : Separated s)
    {σ τ : ℝ} {Q j : ℕ} (hτ : τ < 1 / 8) (hσ : σ * Q ≤ τ) (A : Finset (ZMod n))
    (hj : ∀ k ∈ A, (support s σ k).card = j) (hsmall : 8 ^ j < Q) :
    A.card ≤ 64 ^ j := by
  let f := fun q : ℕ => Finset.univ.filter fun k : ZMod n => (q : ZMod n) * k = 0
  have hsub : A ⊆ (Finset.Icc 1 (8 ^ j)).biUnion f := by
    intro k hk
    obtain ⟨q, hq, hq', he⟩ := order_bound hs hτ hσ k (hj k hk) hsmall
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq, hq'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  calc
    A.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.Icc 1 (8 ^ j), (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.Icc 1 (8 ^ j), 8 ^ j := Finset.sum_le_sum fun i hi =>
      (count_kernel (n:=n) (Finset.mem_Icc.mp hi).1).trans (Finset.mem_Icc.mp hi).2
    _ = 64 ^ j := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, ← mul_pow]
      norm_num

end Twist.RootGap
