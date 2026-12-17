/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Payment

/-! # Product bounds with prescribed contents and a free interval -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The larger of the two normalized weights for an individual strip entry. -/
@[expose] def jointWeight (q r : ℕ) (μ ν : ℚ) (x : ℕ) : ℚ :=
  max (weightAt q r x / μ) (weightRest q r x / ν)

/-- The joint product cap when a fixed subset is present and the remaining entries lie in an
interval. -/
@[expose] def regionCap (q r k : ℕ) (μ ν : ℚ) (T I : Finset ℕ) : ℚ :=
  ((up r q : ℚ)^2 / (down q q : ℚ)^3) * (μ^k * ν^(q-k)) *
    ((∏ x ∈ T, jointWeight q r μ ν x) * ∏ x ∈ I, max 1 (jointWeight q r μ ν x))

theorem joint_prod_le {q k : ℕ} {μ ν : ℚ} {T I S J : Finset ℕ}
    (f g : ℕ → ℚ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hm : 0 < μ) (hn : 0 < ν) (ht : T ⊆ S) (hi : S \ T ⊆ I)
    (hj : J ⊆ S) (hs : S.card = q) (hk : J.card = k) :
    let W := fun x => max (f x / μ) (g x / ν)
    (∏ x ∈ J, f x) * (∏ x ∈ S \ J, g x) ≤
      (μ^k * ν^(q-k)) * ((∏ x ∈ T, W x) * ∏ x ∈ I, max 1 (W x)) := by
  intro W
  have hw (x : ℕ) : 0 ≤ W x :=
    le_trans (div_nonneg (hf x) hm.le) (le_max_left _ _)
  have ha : (∏ x ∈ J, f x) ≤ ∏ x ∈ J, (μ * W x) := by
    refine prod_le_prod₀ (fun x _ => hf x) fun x _ => ?_
    rw [mul_comm]
    exact (div_le_iff₀ hm).mp (le_max_left _ _)
  have hb : (∏ x ∈ S \ J, g x) ≤ ∏ x ∈ S \ J, (ν * W x) := by
    refine prod_le_prod₀ (fun x _ => hg x) fun x _ => ?_
    rw [mul_comm]
    exact (div_le_iff₀ hn).mp (le_max_right _ _)
  have hc := mul_le_mul hb ha (prod_nonneg fun x _ => hf x)
    (prod_nonneg fun x _ => mul_nonneg hn.le (hw x))
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset hj,
    hs, hk, mul_mul_mul_comm (ν^(q-k)), prod_sdiff hj, mul_comm (ν^(q-k))] at hc
  have hd := capped_prod hi W (fun x _ => hw x) 1 (by norm_num)
  simp only [div_one, one_pow, one_mul] at hd
  rw [mul_comm]
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← prod_sdiff ht, mul_comm]
  exact mul_le_mul_of_nonneg_left hd (prod_nonneg fun x _ => hw x)

theorem region_prod_le {q r k : ℕ} {μ ν : ℚ} {T I S J : Finset ℕ}
    (hm : 0 < μ) (hn : 0 < ν) (ht : T ⊆ S) (hi : S \ T ⊆ I)
    (hj : J ⊆ S) (hs : S.card = q) (hk : J.card = k) :
    ((up r q : ℚ)^2 / (down q q : ℚ)^3) *
      (∏ x ∈ J, weightAt q r x) * (∏ x ∈ S \ J, weightRest q r x) ≤
        regionCap q r k μ ν T I := by
  unfold regionCap
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact joint_prod_le _ _ (fun _ => by unfold weightAt; positivity)
    (fun _ => by unfold weightRest weightAt; positivity) hm hn ht hi hj hs hk

theorem region_gain {q r k : ℕ} {γ : YoungDiagram} {μ ν : ℚ} {T I : Finset ℕ}
    (hrq : r < q) (hq : k ≤ q)
    (hcol : γ.colLen 0 ≤ r) (hrow : γ.rowLen 0 = q)
    (hm : 0 < μ) (hn : 0 < ν) (hk : 0 < regionCap q r k μ ν T I)
    (ht : T ⊆ (fullStrip γ).image (shift q))
    (hi : (fullStrip γ).image (shift q) \ T ⊆ I) :
    let S := (fullStrip γ).image (shift q)
    let H := (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q
    let L := (∏ x ∈ S, (x : ℚ)) / down q q
    (((q.choose k : ℚ) / regionCap q r k μ ν T I * (L^3/H^2) : ℚ) : ℝ) ≤
      sharedSchmidtGain q k (fullStrip γ) := by
  let S := (fullStrip γ).image (shift q)
  have hs := isLegalRemoval_fullStrip γ
  have hc : S.card = q := (card_image_of_injOn
    (shift_inj hrq hcol hrow.le hs)).trans ((card_fullStrip γ).trans hrow)
  obtain ⟨J,hj,hjc,hg⟩ := gain_witness hrq hq hcol hrow
  have he := quadratic_of_prod hj (region_prod_le (r := r) hm hn ht hi hj hc hjc)
    (fun x h => (shift_bounds hrq hcol hrow.le hs x h).2)
  apply le_trans _ hg
  rw [Rat.cast_le]
  apply (mul_le_mul_of_nonneg_left he (div_nonneg (Nat.cast_nonneg (q.choose k)) hk.le)).trans
  rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']

end LiebAll.Rank
