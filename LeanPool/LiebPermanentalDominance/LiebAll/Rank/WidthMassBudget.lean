/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthMassNewton

/-! # Pointwise comparison using the available width prices -/

public section

namespace LiebAll.Rank
namespace WidthMass
open Finset Lieb Lieb.Durfee

variable {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}

theorem signed (hi : S.card ≤ q) :
    mixedGap q r S = posVal q r S - (-1 : ℚ)^S.card * negVal q S := by
  have hd : (∏ k ∈ range S.card, (-(q : ℚ) + k)) =
      (-1 : ℚ)^S.card * ∏ k ∈ range S.card, ((q : ℚ) - k) := by
    rw [← card_range S.card, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [mixedGap, posVal, negVal, up_eq, down_eq hi, hd, div_mul_eq_div_div,
    div_eq_mul_inv _ ((-1 : ℚ)^S.card), ← inv_pow, inv_neg, inv_one]
  ring

theorem neg_nonneg (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) : 0 ≤ negVal q S := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine prod_nonneg fun x hx => ?_
  rw [← shift_cast hc le_rfl hw hs x hx]
  exact Nat.cast_nonneg _

theorem gain_nonneg (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (k : ℕ) (hk : k ≤ S.card) : 0 ≤ widthGain q r S k := by
  have he : ∀ x ∈ S, (boxContent x : ℚ) < q := by
    intro x hx
    have h := shift_spec hc le_rfl hw hs x hx
    exact_mod_cast (by omega : boxContent x < (q:ℤ))
  have ht := reflCoeff_pos (boxContent_injOn_of_isLegalRemoval hs) he hk
  have hv := neg_nonneg hc hw hs
  unfold widthGain
  positivity

/-- The width gain restricted to removals of a specified size. -/
@[expose] def indexed (q r k i : ℕ) (S : Finset (ℕ × ℕ)) :=
  if S.card = i then widthGain q r S k else 0

/-- The sum of gains allocated to one coefficient by larger removals. -/
@[expose] def budget (q r : ℕ) (p : ℕ → ℕ → ℚ) (k : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∑ i ∈ Icc (k+1) q, p i k * indexed q r k i S

theorem total (p : ℕ → ℕ → ℚ) (hi : S.card ≤ q) :
    ∑ k ∈ Ico 1 q, budget q r p k S =
      ∑ k ∈ Ico 1 S.card, p S.card k * widthGain q r S k := by
  have hsub : Ico 1 S.card ⊆ Ico 1 q :=
    fun k hk => mem_Ico.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.trans_le hi⟩
  rw [← sum_subset hsub (f := fun k => budget q r p k S)]
  · refine sum_congr rfl fun k hk => ?_
    have hmem : S.card ∈ Icc (k+1) q := mem_Icc.mpr ⟨(mem_Ico.mp hk).2,hi⟩
    simp [budget,indexed,mul_ite,hmem]
  · intro k hk h
    have hn : S.card ∉ Icc (k+1) q := fun hh =>
      h (mem_Ico.mpr ⟨(mem_Ico.mp hk).1,(mem_Icc.mp hh).1⟩)
    simp [budget,indexed,mul_ite,hn]

theorem pointwise (hr : 0 < r) (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    {a : ℚ} {p : ℕ → ℕ → ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : ∀ i k, 0 ≤ p i k)
    (hcert : ∀ S, IsLegalRemoval γ S → 0 < S.card → Even S.card →
      negVal q S ≤ a * posVal q r S +
        ∑ k ∈ Ico 1 S.card, p S.card k * widthGain q r S k)
    (hs : IsLegalRemoval γ S) :
    (∑ k ∈ Ico 1 q, (1-a) * (newtonCoeff q k S / (up r k : ℚ))) -
      ∑ k ∈ Ico 1 q, budget q r p k S ≤ mixedGap q r S := by
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  rw [total _ hi]
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    rw [mixedGap_empty]
    have hzero : ∑ k ∈ Ico 1 q, (1-a)*(newtonCoeff q k ∅/(up r k : ℚ)) = 0 := by
      exact sum_eq_zero fun k hk => by rw [newtonCoeff_empty (mem_Ico.mp hk).1]; simp
    simp [hzero]
  rw [signed hi, ← mul_sum]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left
    (proper_le hr hc hw hs) (sub_nonneg.mpr ha')) le_rfl).trans ?_
  rcases Nat.even_or_odd S.card with he|ho
  · rw [he.neg_one_pow]
    linarith [hcert S hs (card_pos.mpr h) he]
  · rw [ho.neg_one_pow]
    have hpay : 0 ≤ ∑ k ∈ Ico 1 S.card, p S.card k * widthGain q r S k :=
      sum_nonneg fun k hk => mul_nonneg (hp _ _) (gain_nonneg hc hw hs k (mem_Ico.mp hk).2.le)
    have hpos : 0 ≤ posVal q r S := by
      rw [expansion hr hc hw hs]
      exact sum_nonneg fun k _ => div_nonneg (newton_nonneg hc hw hs k) (Nat.cast_nonneg _)
    linarith [mul_nonneg ha hpos, neg_nonneg hc hw hs]

end WidthMass

end LiebAll.Rank
