/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelvePlan
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveProper
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveTree

/-! # Height drop at width twelve -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

theorem direct_check : properCheck 12 10 6 = true := by decide +kernel

private theorem direct {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12) (hs : IsLegalRemoval γ S)
    (hi : S.card < 12) : 0 ≤ mixedGap 12 10 S :=
  (proper_price (by decide) hc hw hs (by decide) (by decide) direct_check hi).1

private def basic (Z : Finset (ℕ × ℕ)) (k : ℕ) (S : Finset (ℕ × ℕ)) :=
  newtonCoeff 12 k S - (((12 : ℕ).choose k : ℚ)^2 / reflCoeff Z k 12) * newtonCoeff 12 12 S

theorem payment_result (hplan : ∀ L ∈ remaining, ∃ P, verify L P) :
    SectorBound 12 10 12 := by
  intro s n heq
  obtain rfl : n = 10 := by omega
  intro γ hc hw a ha w hp
  change 0 ≤ sectorMass γ a w (mixedGap 12 10)
  let α := YoungDiagram.ofPartition γ
  let Z := fullStrip α
  let T := Z.image (shift 12)
  have hs := isLegalRemoval_fullStrip α
  have hi := shift_inj (by decide) hc hw hs
  have hcol := hc.trans_lt (by decide : 10 < 10+2)
  have hmon := fun {f g : Finset (ℕ × ℕ) → ℚ} =>
    mass_mono hcol hw ha (isSymT_of_isSymProd hp) (f := f) (g := g)
  have hn : sectorMass γ a w (fun _ => 0) = 0 := by simp [sectorMass]
  by_cases h : α.rowLen 0 = 12
  case neg =>
    rw [← hn]
    exact hmon fun S hS => direct hc hw hS
      ((card_le_rowLen_of_isLegalRemoval hS).trans_lt (lt_of_le_of_ne hw h))
  have hz : Z.card = 12 := (card_fullStrip _).trans h
  have ht : T.card = 12 := (card_image_of_injOn hi).trans hz
  have hsame : ∀ S, IsLegalRemoval α S → S = Z ∨ S.card < 12 := by
    intro S hS
    have hh := subset_fullStrip_of_isLegalRemoval hS
    by_cases hm : S.card < 12
    · exact .inr hm
    exact .inl (eq_of_subset_of_card_le hh (by omega))
  rcases scan_sound ht (shift_bounds (by decide) hc hw hs) scan_checked with
    hl | ⟨j,hj,hbase⟩ | ⟨L,hL,hL'⟩
  · rw [← hn]
    apply hmon
    intro S hS
    rcases hsame S hS with rfl | hS'
    · rw [full_gap hc hw hs hz,sub_nonneg]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
    exact direct hc hw hS hS'
  · have hnn : ∀ k, k < 12 → 0 ≤ sectorMass γ a w (basic Z k) :=
      fun _ hk => simple_column hc h ha hp hk
    let f := fun S => 3025 * basic Z 1 S + 25 * basic Z 2 S + 22 * basic Z 3 S
    have hpos : 0 ≤ sectorMass γ a w f := by
      unfold f
      rw [mass_add,mass_add,mass_scale,mass_scale,mass_scale]
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (hnn 1 (by decide)))
        (mul_nonneg (by positivity) (hnn 2 (by decide)))) (mul_nonneg (by positivity) (hnn 3
          (by decide)))
    have hh : sectorMass γ a w f ≤ sectorMass γ a w (fun S => 16500 * mixedGap 12 10 S) := by
      apply hmon
      intro S hS
      rcases hsame S hS with he | hS'
      · subst S
        have hx := full_prices hc hw hs hz hj hbase
        unfold f basic
        rw [show ((12:ℕ).choose 1) = 12 by decide,show ((12:ℕ).choose 2) = 66 by decide,
          show ((12:ℕ).choose 3) = 220 by decide]
        push_cast
        linarith only [hx]
      have hh : newtonCoeff 12 12 S = 0 := by simp [newtonCoeff,not_le.mpr hS']
      simpa only [f,basic,hh,mul_zero,sub_zero] using proper_bound hc hw hS hS'
    rw [mass_scale] at hh
    exact nonneg_of_mul_nonneg_right (hpos.trans hh) (by positivity)
  · obtain ⟨P,hP⟩ := hplan L hL
    have hnn : 0 ≤ sectorMass γ a w (charge L.toFinset P) := by
      rw [hL']
      apply charge_nonneg hc h ha hp
      simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hP
      rw [hL'] at hP
      exact hP.1.1.2
    have hh : sectorMass γ a w (charge L.toFinset P) ≤
        sectorMass γ a w (fun S => 10^12 * mixedGap 12 10 S) :=
      hmon fun _ hS => verify_bound hc h hS hL' hP
    rw [mass_scale] at hh
    exact nonneg_of_mul_nonneg_right (hnn.trans hh) (by positivity)

end LiebAll.Rank.Twelve
