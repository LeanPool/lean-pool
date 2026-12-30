/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SliceMean

/-!
# A geometric tilt of the Schmidt gain

For a random slice J let Y be the sum of q minus the contents on J.
The exponent qY minus its mean has weighted average zero. Tilting the
product on J by this exponent therefore gives a new lower bound by Jensen.
-/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

private theorem exp_bound {p M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t)
    {a b : ℕ} (h : M * t ^ a / t ^ b ≤ p) :
    Real.sqrt M * (1 + ((a : ℝ)-b) * Real.log t / 2) ≤ Real.sqrt p := by
  let x := ((a : ℝ)-b) * Real.log t / 2
  have he : Real.exp x ^ 2 = t^a / t^b := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * x =
        (a : ℝ) * Real.log t - b * Real.log t by unfold x; push_cast; ring,
      Real.exp_sub, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log ht]
  apply le_trans (b := Real.sqrt M * Real.exp x)
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [add_comm]
    exact Real.add_one_le_exp x
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hm, he, ← mul_div_assoc]
  exact h

theorem tilt_gain {q k : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hk : k ≤ q)
    {M t : ℚ} (hm : 0 ≤ M) (ht : 0 < t)
    (a b : Finset (ℕ × ℕ) → ℕ)
    (hz : ∑ J ∈ (fullStrip γ).powersetCard k,
      (sliceWeight J (fullStrip γ) : ℝ) * ((a J : ℝ) - b J) = 0)
    (h : ∀ J ∈ (fullStrip γ).powersetCard k,
      (M : ℝ) * (t : ℝ) ^ (a J) / (t : ℝ) ^ (b J) ≤ ∏ x ∈ J, ((q : ℝ) - boxContent x)) :
    ((q.choose k * M * ratio q (fullStrip γ) : ℚ) : ℝ) ≤
      sharedSchmidtGain q k (fullStrip γ) := by
  have hm' := Rat.cast_nonneg (K := ℝ) |>.mpr hm
  have ht' := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hle : (q.choose k : ℝ) * Real.sqrt M ≤ rootSum q k (fullStrip γ) := by
    let C := Real.sqrt M * Real.log t / 2
    rw [← sum_weight hrow hk, ← add_zero ((∑ _ ∈ _, _) * _), ← zero_mul C, ← hz,
      sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun J hJ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_bound hm' ht' (h J hJ)) (weight_nonneg hJ))
    unfold C
    exact le_of_eq (by ring)
  apply gain_of_rootSum hrow hcol hk
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hle 2)
  rw [mul_pow, Real.sq_sqrt hm']
  push_cast
  exact le_of_eq (by ring)

/-- The sum of reflected tip coordinates relative to the width-fourteen cutoff. -/
@[expose] def tipSum (S : Finset ℕ) := ∑ x ∈ S, (27-x)

/-- The correction exponent for the size-k mark in the width-fourteen tilt. -/
@[expose] def phase (k : ℕ) := 7*k*(14-k)

theorem tipSum_eq {γ : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 14) (hj : J ⊆ fullStrip γ) :
    (tipSum (J.image (shift 14)) : ℚ) = J.card * 14 - ∑ x ∈ J, (boxContent x : ℚ) := by
  have hs := isLegalRemoval_fullStrip γ
  have hi := (shift_inj (by decide) hc hw.le hs).mono (coe_subset.mpr hj)
  unfold tipSum
  rw [sum_image hi, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have := shift_spec (by decide) hc hw.le hs x (hj hx)
  exact_mod_cast (by omega : ((27-shift 14 x : ℕ) : ℤ) = 14 - boxContent x)

private theorem tip_center_aux {γ : YoungDiagram} {m : ℕ}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 14)
    (hm : m = 2 ∨ m = 4) :
    ∑ J ∈ (fullStrip γ).powersetCard (m+1),
      sliceWeight J (fullStrip γ) *
        (((14 * tipSum (J.image (shift 14)) + phase (m+1) : ℕ) : ℚ) -
          (((m+1) * tipSum ((fullStrip γ).image (shift 14)) : ℕ) : ℚ)) = 0 := by
  let S := fullStrip γ
  have hs : S.card = 14 := (card_fullStrip γ).trans hw
  have hk : m+1 ≤ S.card := by omega
  have hi := boxContent_injOn_fullStrip γ
  have h₁ := slice_first_moment hi hk
  have h₂ := sum_sliceWeight_powersetCard hi hk
  let C : ℚ := 14 * ((m+1)*14) + phase (m+1) -
    (m+1) * (14*14 - ∑ x ∈ S, (boxContent x : ℚ))
  apply Eq.trans (b := (∑ J ∈ S.powersetCard (m+1), sliceWeight J S) * C -
    14 * ∑ J ∈ S.powersetCard (m+1), sliceWeight J S * ∑ x ∈ J, (boxContent x : ℚ))
  · rw [sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨hj,hcard⟩ := mem_powersetCard.mp hJ
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, tipSum_eq hc hw hj,
      tipSum_eq hc hw (Subset.refl _),
      hcard, card_fullStrip, hw]
    unfold C S
    push_cast
    ring
  rw [h₁, h₂, hs]
  rcases hm with rfl | rfl <;> unfold C <;> norm_num [phase, Nat.choose] <;> ring

theorem tip_center {γ : YoungDiagram} {k : ℕ}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 14) (hk : k = 3 ∨ k = 5) :
    ∑ J ∈ (fullStrip γ).powersetCard k,
      (sliceWeight J (fullStrip γ) : ℝ) *
        (((14 * tipSum (J.image (shift 14)) + phase k : ℕ) : ℝ) -
          ((k * tipSum ((fullStrip γ).image (shift 14)) : ℕ) : ℝ)) = 0 := by
  rcases hk with rfl | rfl
  · have h := congrArg (Rat.cast (K := ℝ)) (tip_center_aux hc hw (Or.inl rfl))
    push_cast at h ⊢
    exact h
  have h := congrArg (Rat.cast (K := ℝ)) (tip_center_aux hc hw (Or.inr rfl))
  push_cast at h ⊢
  exact h

end LiebAll.Rank
