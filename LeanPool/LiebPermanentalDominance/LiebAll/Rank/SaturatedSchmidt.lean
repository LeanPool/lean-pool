/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedWeight
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.MassRules
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Gain
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedOccupancy
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedAverage
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.TensorContractions

/-! # Filtered Schmidt columns -/
open Equiv MonoidAlgebra Finset Matrix
open Lieb Lieb.SWD Lieb.Durfee Lieb.Durfee.HD7
open scoped ComplexOrder
namespace LiebAll.Rank

variable {n s : ℕ}

private theorem match_cast {q k : ℕ} (hs : k ≤ s) (hk : k ≤ q)
    (a : (Fin s → Fin q) → ℂ) (w : (Fin q → Fin q) → ℂ) (hw : IsSymT w) :
    ∃ x : ℝ, 0 ≤ x ∧ mSumK k a w = (x : ℂ) := by
  have h : 0 ≤ mSumK k a w := by
    rw [mSumK_eq_mul_sum_markedNormSq hs hk a w hw]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun μ _ => markedNormSq_nonneg _ _ _ μ a w)
  exact ⟨_, (Complex.nonneg_iff.mp h).1, Complex.ext rfl (Complex.nonneg_iff.mp h).2.symm⟩

private theorem match_cancel {a b p u v r t D : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hv : 0 < v) (hr : 0 ≤ r)
    (h : (u / p) ^ 2 * (r / a) ≤ b / a * v * (t / (b * p))) (hd : D * v * p ≤ u ^ 2) :
    D * r ≤ t := by
  have h₁ : u^2 * r ≤ t * v * p := by
    field_simp at h
    nlinarith only [h]
  apply le_of_mul_le_mul_right _ (mul_pos hv hp)
  calc
    _ = D * v * p * r := by ring
    _ ≤ u^2 * r := mul_le_mul_of_nonneg_right hd hr
    _ ≤ t * v * p := h₁
    _ = _ := by ring

private theorem match_gain (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hwP : IsSymProd w)
    {k : ℕ} (hk : k < n + 2) (D : ℚ)
    (hd : (D : ℝ) * (∏ x ∈ fullStrip (YoungDiagram.ofPartition γ),
      (((n + 2 : ℕ) : ℝ) - boxContent x)) *
      (n + 2).choose k ≤ (rootSum (n + 2) k (fullStrip (YoungDiagram.ofPartition γ))) ^ 2) :
    (D : ℂ) * mSumK (n+2) a w ≤ mSumK k a w := by
  let q := n+2
  let Z := fullStrip (YoungDiagram.ofPartition γ)
  have hs : q ≤ s := by
    have he := removeDiag_card (isLegalRemoval_fullStrip (YoungDiagram.ofPartition γ))
    rw [card_fullStrip,hw,YoungDiagram.card_ofPartition] at he
    unfold q
    omega
  obtain ⟨r,hr,hr'⟩ := match_cast hs le_rfl a w (isSymT_of_isSymProd hwP)
  obtain ⟨t,_,ht⟩ := match_cast (hk.le.trans hs) hk.le a w (isSymT_of_isSymProd hwP)
  have h := sharedSchmidt_ineq_C γ hc hw a ha w hwP hk
  dsimp only at h
  rw [hr', ht] at h ⊢
  rw [← Complex.ofReal_ratCast, ← Complex.ofReal_mul]
  apply Complex.real_le_real.mpr
  have hv : 0 < ∏ x ∈ Z, ((q : ℝ)-boxContent x) := by
    refine prod_pos fun x hx => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hj
    exact_mod_cast (by unfold q boxContent; omega :
      (0 : ℤ) < (q : ℤ) - boxContent ((YoungDiagram.ofPartition γ).colLen j - 1, j))
  refine match_cancel (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hk.le.trans hs)))
    (Nat.cast_pos.mpr (Nat.choose_pos hk.le)) hv hr ?_ hd
  apply Complex.real_le_real.mp
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod, Complex.ofReal_sub,
    Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_pow,rootSum]
  rw [Nat.cast_mul] at h
  simp only [Complex.ofReal_div, Complex.ofReal_natCast] at h
  exact h

private theorem projected_mass_match (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hwS : IsSymT w)
    {k : ℕ} (hk : k < n + 2) (D : ℚ)
    (h : (D : ℂ) * mSumK (n + 2) a w ≤ mSumK k a w) :
    0 ≤ sectorMass γ a w (fun S => newtonCoeff (n+2) k S - D * newtonCoeff (n+2) (n+2) S) := by
  rw [mass_sub,sub_nonneg]
  have he (l : ℕ) (hl : l ≤ n+2) : mSumK l a w =
      (((n+1).factorial : ℂ)^s)⁻¹ * (sectorMass γ a w (newtonCoeff (n+2) l) : ℂ) := by
    rw [mass_cast]
    exact mSumK_eq_sum_eigenW_newtonCoeff γ hc hw.le a ha w hwS l hl
  rw [he k hk.le, he _ le_rfl, mul_left_comm, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.real_le_real] at h
  exact le_of_mul_le_mul_left h (by positivity)

public theorem filtered_schmidt (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (hw' : (YoungDiagram.ofPartition γ).rowLen 1 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hwP : IsSymProd w)
    {k : ℕ} (hk : k < n + 2) (D : ℚ)
    (hd : let Z := fullStrip (stripTail (YoungDiagram.ofPartition γ))
      (D : ℝ) * (∏ x ∈ Z, (((n + 2 : ℕ) : ℝ) - boxContent x)) *
        (n + 2).choose k ≤ (rootSum (n + 2) k Z) ^ 2) :
    0 ≤ sectorMass γ a w (fun S => filteredCost (n+2) S *
      (newtonCoeff (n+2) k S - D * newtonCoeff (n+2) (n+2) S)) := by
  refine saturated_mass γ hc hw hw' a ha w hwP _ (costScale_pos hw) _ _
    (fun _ hs => conditioned_cost (YoungDiagram.card_ofPartition γ) hc hw hw' hs) ?_
  intro b u hb hu hu'
  let α := YoungDiagram.ofPartition γ
  have he : (stripTail α).card + (n+2) = s := by
    have hz := card_fullStrip α
    rw [fullStrip_eq_sdiff_stripTail, card_sdiff_of_subset
      (YoungDiagram.cells_subset_iff.mpr (isHorizStripOver_stripTail α).1), ← YoungDiagram.card,
      ← YoungDiagram.card, YoungDiagram.card_ofPartition, hw] at hz
    omega
  have hs : n+2 ≤ s := by omega
  have hp : centralProj γ *ᵥ (lastProj (n+1) s (n+2) *ᵥ b) =
      lastProj (n+1) s (n+2) *ᵥ b := by
    have hcom : centralProj γ * lastProj (n+1) s (n+2) = lastProj (n+1) s (n+2) *
      centralProj γ := by
      exact last_comm γ hs
    rw [Matrix.mulVec_mulVec, hcom, ← Matrix.mulVec_mulVec, hb]
  apply projected_mass_match γ hc hw _ hp u (isSymT_of_isSymProd hu) hk D
  let β := (stripTail α).toPartition (show (stripTail α).card = s-(n+2) by omega)
  have hβ : YoungDiagram.ofPartition β = stripTail α := YoungDiagram.ofPartition_toPartition _
  refine saturated_matching γ hw hs β hβ b hb u hu' k _ ?_
  intro v hv
  have hβc : (YoungDiagram.ofPartition β).colLen 0 < n+2 := by
    rw [hβ, Nat.lt_succ_iff, ← YoungAux.rowLen_eq_zero_iff, stripTail_rowLen]
    exact (YoungAux.rowLen_eq_zero_iff _ _).mpr hc.le
  have hβw : (YoungDiagram.ofPartition β).rowLen 0 = n+2 := by
    rw [hβ,stripTail_rowLen]
    exact hw'
  apply match_gain β hβc hβw v hv u hu hk D
  rw [hβ]
  exact hd

end LiebAll.Rank
