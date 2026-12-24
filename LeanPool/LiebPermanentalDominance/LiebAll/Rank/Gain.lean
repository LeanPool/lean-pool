/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Search

/-! # Bounds for the first and third Schmidt gains -/

public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee Finset

/-- The ratio of shifted content factors to reflected content factors over the strip. -/
@[expose] def ratio (q : ℕ) (Z : Finset (ℕ × ℕ)) : ℚ :=
  ∏ x ∈ Z, (((q : ℚ) + boxContent x) / (q - (boxContent x : ℚ)))

/-- The weighted sum of square roots indexed by marked subsets of size k. -/
@[expose] noncomputable def rootSum (q k : ℕ) (Z : Finset (ℕ × ℕ)) :=
  ∑ J ∈ Z.powersetCard k, (sliceWeight J Z : ℝ) *
    Real.sqrt (∏ x ∈ J, ((q : ℝ) - boxContent x))

theorem weight_nonneg {γ : YoungDiagram} {k : ℕ} {J : Finset (ℕ × ℕ)}
    (hJ : J ∈ (fullStrip γ).powersetCard k) :
    (0 : ℝ) ≤ (sliceWeight J (fullStrip γ) : ℝ) := by
  set Z := fullStrip γ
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
    have hcne : boxContent x ≠ boxContent y := fun h => hxy (boxContent_injOn_fullStrip γ hxZ hyZ h)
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

theorem sum_weight {q k : ℕ} {γ : YoungDiagram} (hrow : γ.rowLen 0 = q) (hk : k ≤ q) :
    ∑ J ∈ (fullStrip γ).powersetCard k, (sliceWeight J (fullStrip γ) : ℝ) = q.choose k := by
  have hZ := (card_fullStrip γ).trans hrow
  rw [← Rat.cast_sum, sum_sliceWeight_powersetCard (boxContent_injOn_fullStrip γ)
    (by omega : k ≤ (fullStrip γ).card), hZ, Rat.cast_natCast]

theorem gain_of_rootSum {q k : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hk : k ≤ q)
    {M : ℚ} (h : (M : ℝ) * q.choose k ≤ (rootSum q k (fullStrip γ)) ^ 2) :
    ((M * ratio q (fullStrip γ) : ℚ) : ℝ) ≤ sharedSchmidtGain q k (fullStrip γ) := by
  have hc : (0 : ℝ) < q.choose k := by exact_mod_cast Nat.choose_pos hk
  have hv : 0 ≤ (ratio q (fullStrip γ) : ℝ) := by
    apply Rat.cast_nonneg.mpr
    apply prod_nonneg
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have h1 := mem_range.mp hj
    have h2 := γ.colLen_anti 0 j (Nat.zero_le _)
    simp only [boxContent]
    apply div_nonneg
    · exact_mod_cast (by omega : (0 : ℤ) ≤ q + ((j : ℤ) - (γ.colLen j - 1 : ℕ)))
    · exact_mod_cast (by omega : (0 : ℤ) ≤ q - ((j : ℤ) - (γ.colLen j - 1 : ℕ)))
  rw [Rat.cast_mul]
  calc
    _ = (ratio q (fullStrip γ) : ℝ) / q.choose k * ((M : ℝ) * q.choose k) := by field_simp
    _ ≤ (ratio q (fullStrip γ) : ℝ) / q.choose k * (rootSum q k (fullStrip γ))^2 :=
      mul_le_mul_of_nonneg_left h (div_nonneg hv hc.le)
    _ = _ := by unfold ratio sharedSchmidtGain rootSum; push_cast; rfl

theorem gain_min {q k m : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hk : k ≤ q)
    (hm : ∀ J ∈ (fullStrip γ).powersetCard k, (m : ℝ) ≤ ∏ x ∈ J, ((q : ℝ) - boxContent x)) :
    ((q.choose k * (m : ℚ) * ratio q (fullStrip γ) : ℚ) : ℝ) ≤
      sharedSchmidtGain q k (fullStrip γ) := by
  have hle : (q.choose k : ℝ) * Real.sqrt m ≤ rootSum q k (fullStrip γ) := by
    conv_lhs => rw [← sum_weight hrow hk, sum_mul]
    exact sum_le_sum fun J hJ =>
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hm J hJ)) (weight_nonneg hJ)
  apply gain_of_rootSum hrow hcol hk
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hle 2)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  exact le_of_eq (by ring)

private theorem tips_three {hi m a b : ℕ} {T J : Finset ℕ}
    (hg : Tips hi m a b T) (hs : J ⊆ T) (hj : J.card = 3) :
    m*a*b ≤ ∏ x ∈ J, (hi+1-x) := by
  have hne := card_pos.mp (show 0 < J.card by omega)
  let x := J.max' hne
  have hx : x ∈ J := J.max'_mem _
  have h₂ : (J.erase x).card = 2 := by have := card_erase_add_one hx; omega
  have hne' := card_pos.mp (show 0 < (J.erase x).card by omega)
  let y := (J.erase x).max' hne'
  have hy : y ∈ J.erase x := (J.erase x).max'_mem _
  have h₁ : ((J.erase x).erase y).card = 1 := by have := card_erase_add_one hy; omega
  obtain ⟨z, hz⟩ := card_eq_one.mp h₁
  have hz' : z ∈ (J.erase x).erase y := by rw [hz]; simp
  have hzy : z < y := lt_of_le_of_ne ((J.erase x).le_max' _ (mem_erase.mp hz').2)
    (mem_erase.mp hz').1
  have hyx : y < x := lt_of_le_of_ne (J.le_max' _ (mem_erase.mp hy).2) (mem_erase.mp hy).1
  have hx' := hs hx
  have hy' := hs (mem_erase.mp hy).2
  have hz'' := hs (mem_erase.mp (mem_erase.mp hz').2).2
  rw [← mul_prod_erase J _ hx, ← mul_prod_erase (J.erase x) _ hy, hz, prod_singleton, mul_assoc]
  exact Nat.mul_le_mul (Nat.le_sub_of_add_le (hg.1 _ hx'))
    (Nat.mul_le_mul (Nat.le_sub_of_add_le (hg.2.1 _ hx' _ hy' hyx))
      (Nat.le_sub_of_add_le (hg.2.2 _ hx' _ hy' _ hz'' hzy hyx)))

theorem gain_three {q m a b : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hq : 3 ≤ q)
    (hg : Tips (2 * q - 2) m a b ((fullStrip γ).image (shift q))) :
    ((q.choose 3 * ((m*a*b : ℕ) : ℚ) * ratio q (fullStrip γ) : ℚ) : ℝ) ≤
      sharedSchmidtGain q 3 (fullStrip γ) := by
  apply gain_min hrow hcol hq
  intro J hJ
  obtain ⟨hs, hj⟩ := mem_powersetCard.mp hJ
  have hInj : Set.InjOn (shift q) J := fun _ hx _ hy =>
    shift_inj hcol le_rfl hrow.le (isLegalRemoval_fullStrip γ) (hs hx) (hs hy)
  have h := tips_three hg (image_mono _ hs : J.image (shift q) ⊆ _)
    ((card_image_of_injOn hInj).trans hj)
  rw [prod_image hInj] at h
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans_eq ?_
  rw [Nat.cast_prod]
  refine prod_congr rfl fun x hx => ?_
  have := shift_spec hcol le_rfl hrow.le (isLegalRemoval_fullStrip γ) x (hs hx)
  exact_mod_cast (by omega : ((2*q-2+1-shift q x : ℕ) : ℤ) = q - boxContent x)

end LiebAll.Rank
