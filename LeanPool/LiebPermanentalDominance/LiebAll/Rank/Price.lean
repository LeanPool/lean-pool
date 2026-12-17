/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import Mathlib.Algebra.Polynomial.Roots

/-!
# The first Newton coefficient and a lower bound for the Schmidt gain

We extract the linear price directly from the Newton identity in ProductInputSoundness.
-/
public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee Lieb.SWD Finset Polynomial

-- The following coefficient lemma is private in HeightDropSeven.
private theorem prod_X_add_C_coeff {α : Type*} (f : α → ℂ) :
    ∀ S : Finset α,
      (∏ x ∈ S, (X + C (f x))).coeff S.card = 1 ∧
      (∀ m, S.card < m → (∏ x ∈ S, (X + C (f x))).coeff m = 0) ∧
      (1 ≤ S.card → (∏ x ∈ S, (X + C (f x))).coeff (S.card - 1) = ∑ x ∈ S, f x) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun m hm => by
      rw [Finset.prod_empty, Polynomial.coeff_one, ite_eq_right (by simp at hm; omega)],
      fun h => by simp at h⟩
  | insert a S ha ih =>
    obtain ⟨hlead, hhi, hsub⟩ := ih
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hstep : ∀ (p : Polynomial ℂ) (r : ℂ) (k : ℕ),
        ((X + C r) * p).coeff k = (if k = 0 then 0 else p.coeff (k - 1)) + r * p.coeff k := by
      intro p r k
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep, ite_eq_right (Nat.succ_ne_zero S.card), Nat.add_sub_cancel, hlead,
        hhi (S.card + 1) (Nat.lt_succ_self _), mul_zero, add_zero]
    · intro m hm
      rw [hstep, ite_eq_right (by omega), hhi (m - 1) (by omega), hhi m (by omega), mul_zero,
        add_zero]
    · intro _
      simp only [Nat.add_sub_cancel, Finset.sum_insert ha]
      rw [hstep]
      cases hSc : S.card with
      | zero =>
        have hS : S = ∅ := Finset.card_eq_zero.1 hSc
        subst hS; simp
      | succ k =>
        rw [hSc] at hlead hsub
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        have hsub' := hsub (Nat.succ_pos k)
        rw [Nat.add_sub_cancel] at hsub'
        rw [hsub', hlead, mul_one, add_comm]


private theorem firstTwo {q : ℕ} (hq : 1 ≤ q) (a : ℕ → ℂ) :
    (∑ k ∈ range (q + 1), (∏ j ∈ Ico k q, (X + C (j : ℂ))) * C (a k)).coeff q = a 0 ∧
    (∑ k ∈ range (q + 1), (∏ j ∈ Ico k q, (X + C (j : ℂ))) * C (a k)).coeff (q - 1) =
      (∑ j ∈ range q, (j : ℂ)) * a 0 + a 1 := by
  have hc (k : ℕ) := prod_X_add_C_coeff (fun j : ℕ => (j : ℂ)) (Ico k q)
  simp only [Nat.card_Ico] at hc
  simp only [finsetSum_coeff, coeff_mul_C]
  constructor
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simpa using congrArg (· * a 0) (hc 0).1
    intro k _ hk
    rw [(hc k).2.1 _ (by omega), zero_mul]
  · rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < q + 1)),
      sum_eq_single_of_mem 1 (mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩)]
    · have h := (hc 0).2.2 (by omega)
      simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at h
      rw [(hc 1).1, one_mul, Nat.Ico_zero_eq_range, h]
    intro k hk hk1
    have := (mem_erase.mp hk).1
    rw [(hc k).2.1 _ (by have := (mem_range.mp (mem_erase.mp hk).2); omega), zero_mul]

theorem newton_one {γ : YoungDiagram} {q : ℕ} {S : Finset (ℕ × ℕ)}
    (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q) (hS : IsLegalRemoval γ S) :
    newtonCoeff q 1 S = (∑ x ∈ S, ((2 : ℚ) * q - 1 + boxContent x)) -
      ∑ k ∈ range S.card, (k : ℚ) := by
  have hq : 1 ≤ q := by omega
  have hSq := (card_le_rowLen_of_isLegalRemoval hS).trans hrow
  let f := fun x => 2 * (q : ℂ) - 1 + (boxContent x : ℂ)
  let a := fun k => (newtonCoeff q k S : ℂ)
  have hpoly : (∏ j ∈ Ico S.card q, (X + C (j : ℂ))) * (∏ x ∈ S, (X + C (f x))) =
      ∑ k ∈ range (q + 1), (∏ j ∈ Ico k q, (X + C (j : ℂ))) * C (a k) := by
    apply Polynomial.funext
    intro z
    have h := dual_skewContentProd_eq_sum_newtonCoeff rfl hcol hrow hS z
    rw [dual_skewContentProd_eq rfl hcol hrow hS] at h
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_prod, f, a, ← add_assoc,
      sub_eq_add_neg] using h
  let U := (Ico S.card q).disjSum S
  let g := Sum.elim (fun j : ℕ => (j : ℂ)) f
  have hu : U.card = q := by simp only [U, card_disjSum, Nat.card_Ico]; omega
  have hprod : ∏ x ∈ U, (X + C (g x)) =
      ∑ k ∈ range (q + 1), (∏ j ∈ Ico k q, (X + C (j : ℂ))) * C (a k) := by
    rw [← hpoly, prod_disjSum]; rfl
  have h := prod_X_add_C_coeff g U
  rw [hu, hprod] at h
  obtain ⟨h₀, h₁⟩ := firstTwo hq a
  rw [h.2.2 hq, ← h₀, h.1, mul_one, sum_disjSum] at h₁
  have hsum := sum_range_add_sum_Ico (fun j : ℕ => (j : ℂ)) hSq
  change (∑ j ∈ Ico S.card q, (j : ℂ)) + (∑ x ∈ S, f x) = _ at h₁
  apply Rat.cast_injective (α := ℂ)
  push_cast
  change a 1 = (∑ x ∈ S, f x) - _
  linear_combination -h₁ + hsum

/-- Every selected box contributes a square root at least √m. -/
theorem gain_one {q m : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q)
    (hm : ∀ x ∈ fullStrip γ, (m : ℤ) ≤ (q : ℤ) - boxContent x) :
    ((q * (m : ℚ) * ∏ x ∈ fullStrip γ, (((q : ℚ) + boxContent x) / (q - (boxContent x : ℚ)))) : ℚ) ≤
      sharedSchmidtGain q 1 (fullStrip γ) := by
  let k : ℕ := 1
  set Z := fullStrip γ
  have hcontent : ∀ x ∈ Z, (0 : ℤ) < (q : ℤ) + boxContent x ∧ (0 : ℤ) < (q : ℤ) - boxContent x := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have h1 : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
    have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
    simp only [boxContent]
    omega
  have hsw_nonneg : ∀ J ∈ Z.powersetCard k, (0 : ℝ) ≤ (sliceWeight J Z : ℝ) := by
    intro J hJ
    obtain ⟨hJZ, _⟩ := Finset.mem_powersetCard.1 hJ
    -- Either `J` has adjacent same-row content `c` with `c + 1 ∈ Z \ J` (so `sliceWeight J Z = 0`),
    -- or every factor `1 + 1/(c - a)` has `c - a ≠ -1` (since `c, a ∈ ℤ` are distinct, `1 +
    -- 1/(c - a) ≥ 0`!)
    have hfac : ∀ x ∈ J, ∀ y ∈ Z \ J, (0 : ℚ) ≤ 1 + 1 / ((boxContent x : ℚ) -
      (boxContent y : ℚ)) := by
      intro x hx y hy
      have hxZ := hJZ hx
      have hyZ := (Finset.mem_sdiff.1 hy).1
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.1 hy).2 (h ▸ hx)
      have hcne : boxContent x ≠ boxContent y := fun h => hxy
        (boxContent_injOn_fullStrip γ hxZ hyZ h)
      set d : ℤ := boxContent x - boxContent y
      have hd : d ≠ 0 := sub_ne_zero.2 hcne
      have h1 : (1 : ℚ) + 1 / (d : ℚ) = ((d + 1 : ℤ) : ℚ) / (d : ℚ) := by
        have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd
        push_cast; field_simp
      have hcast : (d : ℚ) = (boxContent x : ℚ) - (boxContent y : ℚ) := by simp [d]
      rw [← hcast, h1]
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · exact div_nonneg_of_nonpos (by exact_mod_cast (by omega : d + 1 ≤ 0))
          (by exact_mod_cast hlt.le)
      · exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ d + 1)) (by exact_mod_cast hgt.le)
    have hsw_q : (0 : ℚ) ≤ sliceWeight J Z :=
      Finset.prod_nonneg fun x hx => Finset.prod_nonneg fun y hy => hfac x hx y hy
    exact_mod_cast hsw_q
  have hq : 1 ≤ q := by omega
  have hZ : Z.card = q := (card_fullStrip γ).trans hrow
  have hsum : ∑ J ∈ Z.powersetCard 1, (sliceWeight J Z : ℝ) = q := by
    have h := sum_sliceWeight_powersetCard (boxContent_injOn_fullStrip γ)
      (show 1 ≤ Z.card by omega)
    rw [← Rat.cast_sum, h, hZ, Nat.choose_one_right]
    simp
  have hle : q * Real.sqrt m ≤ ∑ J ∈ Z.powersetCard 1,
      (sliceWeight J Z : ℝ) * Real.sqrt (∏ x ∈ J, ((q : ℝ) - boxContent x)) := by
    conv_lhs => rw [← hsum, sum_mul]
    refine sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (hsw_nonneg _ hJ)
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hJ
    obtain ⟨x, rfl⟩ := card_eq_one.mp hc
    rw [prod_singleton]
    exact_mod_cast hm x (hs (mem_singleton_self _))
  let V := ∏ x ∈ Z, (((q : ℝ) + boxContent x) / ((q : ℝ) - boxContent x))
  have hv : 0 ≤ V := by
    refine prod_nonneg fun x hx => div_nonneg ?_ ?_
    · exact_mod_cast (hcontent x hx).1.le
    · exact_mod_cast (hcontent x hx).2.le
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold sharedSchmidtGain
  push_cast
  rw [Nat.choose_one_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2)
    (div_nonneg hv hq'.le))
  change q * (m : ℝ) * V ≤ V / q * ((q : ℝ) * Real.sqrt m) ^ 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  exact le_rfl

end LiebAll.Rank
