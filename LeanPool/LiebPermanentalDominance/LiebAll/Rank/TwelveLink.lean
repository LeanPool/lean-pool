/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveScan
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Conditional

/-! # Converting shifted content products to reflected moments -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee

variable {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}

theorem reduced_moment (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (u : ℕ) :
    reflected S ((12:ℚ)+u) =
      ((∏ x ∈ S.image (shift 12), (23+u-x : ℕ) : ℕ) : ℚ) := by
  rw [reflected, prod_image (shift_inj (by decide) hc hw hs), Nat.cast_prod]
  refine prod_congr rfl fun x hx => ?_
  have := shift_spec (by decide) hc hw hs x hx
  exact_mod_cast (by omega : (12:ℤ)+u-boxContent x = (23+u-shift 12 x : ℕ))

theorem small_content (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) : ∀ x ∈ S, (boxContent x : ℚ) < 12 := by
  intro x hx
  have := shift_spec (by decide) hc hw hs x hx
  exact_mod_cast (by omega : boxContent x < 12)

theorem reduced_num (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (hsize : S.card = 12) :
    newtonCoeff 12 12 S = (num (S.image (shift 12)) : ℚ) := by
  rw [num,prod_image (shift_inj (by decide) hc hw hs),Nat.cast_prod]
  norm_num [newtonCoeff,hsize]
  refine prod_congr rfl fun x hx => ?_
  have := shift_cast (by decide) hc hw hs x hx
  norm_num at this
  linarith

theorem high_second (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (hi : S.card = 12) :
    newtonCoeff 12 2 S = second 12 (poly 12 (S.image (shift 12))) := by
  have h := fun d (hd : d ≤ 12) => coeff_formula (by decide) hc hw hs hd
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, tail_zero, poly_zero,
    one_mul] at h₀
  have ht0 : tail 0 S.card = base S.card := by rw [tail, Nat.Ico_zero_eq_range,base]
  have ht1 : tail 1 S.card = base S.card := by
    rw [← ht0,tail,tail,← prod_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ S.card)]
    simp [lin]
  have hb₀ : (base S.card).coeff 0 = 1 := ht0 ▸ tail_zero 0 S.card
  norm_num [sum_range_succ,tail_zero,← h₀,ht0,ht1,hb₀] at h₁ h₂
  have hf : first S.card (poly 12 (S.image (shift 12))) = newtonCoeff 12 1 S := by
    unfold first
    linarith
  conv_rhs => arg 1; rw [← hi]
  rw [second,hf]
  linarith

theorem price_jet (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (hi : S.card = 12)
    {j : Jet} (hj : j.Models (poly 12 (S.image (shift 12)))) :
    3025 * newtonCoeff 12 1 S + 25 * newtonCoeff 12 2 S + 22 * newtonCoeff 12 3 S ≤
      ((jetPrice j).toNat : ℚ) := by
  obtain ⟨h₁,h₃⟩ := get_prices (by decide) hc hw hs (by decide) (by omega)
  rw [h₁,h₃,high_second hc hw hs hi,hi]
  apply le_trans (b := (jetPrice j : ℚ)) _ (by exact_mod_cast Int.self_le_toNat _)
  have hb : (Jet.indices id 12).Models (base 12) := Jet.models_indices id 12
  obtain ⟨-, hp1,hp2,hp3⟩ := hj
  obtain ⟨-, hb1,hb2,hb3⟩ := hb
  simp only [jetPrice,third,second,first,hp1,hp2,hp3,hb1,hb2,hb3,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one,Int.cast_ofNat,le_refl]

end LiebAll.Rank.Twelve
