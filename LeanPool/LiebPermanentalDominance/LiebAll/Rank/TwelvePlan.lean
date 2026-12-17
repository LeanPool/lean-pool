/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveColumns
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveColumns
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChoices
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveArithmetic

/-! # From verified width-twelve plans to estimates on every sector -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

/-- The sum of the net offer charges on the specified removal. -/
def charge (T : Finset ℕ) : Plan → Finset (ℕ × ℕ) → ℚ
  | [], _ => 0
  | (b,k,p)::P, S => p * column T b k S + charge T P S

theorem charge_nonneg {s : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin 12) → ℂ} {w : (Fin 12 → Fin 12) → ℂ}
    (hc : (YoungDiagram.ofPartition γ).colLen 0 ≤ 10)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = 12)
    (ha : centralProj (d := 12) γ *ᵥ a = a) (hp : IsSymProd w)
    (P : Plan)
    (h : ∀ v ∈ P, 1 ≤ v.2.1 ∧ v.2.1 ≤ 5 ∧
      (v.1 = 0 ∨ v.1 = 1 ∧ 22 ∉ (fullStrip (YoungDiagram.ofPartition γ)).image (shift 12))) :
    0 ≤ sectorMass γ a w (charge ((fullStrip (YoungDiagram.ofPartition γ)).image
      (shift 12)) P) := by
  induction P with
  | nil => simp [sectorMass,charge]
  | cons v P ih =>
    obtain ⟨b,k,p⟩ := v
    let T := (fullStrip (YoungDiagram.ofPartition γ)).image (shift 12)
    obtain ⟨hk,hk',hb⟩ := h _ List.mem_cons_self
    rw [show charge T ((b,k,p)::P) = (fun S => p * column T b k S + charge T P S) from rfl,
      mass_add,mass_scale]
    exact add_nonneg (mul_nonneg (by positivity) (column_nonneg hc hw ha hp hk hk' hb))
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

variable {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}

theorem gap_eq (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12) (hs : IsLegalRemoval γ S) :
    gap (S.image (shift 12)) = mixedGap 12 10 S := by
  rw [mixedGap_shift (by decide) hc hw hs]
  simp [gap,value,Nat.cast_prod]

theorem coeff_eq (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (k : ℕ) :
    coeff (S.image (shift 12)) k = newtonCoeff 12 k S := by
  have hv (T : Finset ℕ) : value T = evals T := by funext i; simp [value,evals,Nat.cast_prod]
  rw [coeff,card_image_of_injOn (shift_inj (by decide) hc hw hs),hv,
    diff_eq (by decide) hc hw hs, mul_div_cancel_left₀ _ (by positivity)]

theorem charge_eq (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (T : Finset ℕ) (P : Plan)
    (he : T = S.image (shift 12) ∨ S.card < 12) :
    charge T P S = payment (S.image (shift 12)) P - credit T P * newtonCoeff 12 12 S := by
  have had (b : ℕ) : adjust (S.image (shift 12)) b = if b = 0 then 1 else filteredCost 12 S := by
    by_cases hb : b = 0
    · simp [adjust,hb]
    simpa [adjust,hb] using adjust_eq hc hw hs
  induction P with
  | nil => simp [charge,payment,credit]
  | cons v P ih =>
    obtain ⟨b,k,p⟩ := v
    rw [charge,ih]
    simp only [payment,credit,List.map_cons,List.sum_cons,coeff_eq hc hw hs]
    rcases he with rfl | hi
    · rw [had,column]
      ring
    · have hh : newtonCoeff 12 12 S = 0 := by simp [newtonCoeff,not_le.mpr hi]
      rw [had,column,hh]
      ring

theorem verify_bound (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 12)
    (hs : IsLegalRemoval γ S) {L : List ℕ} {P : Plan}
    (hL : L.toFinset = (fullStrip γ).image (shift 12)) (hv : verify L P) :
    charge L.toFinset P S ≤ 10^12 * mixedGap 12 10 S := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hn,_⟩,hf⟩,hp⟩ := hv
  have hi := card_le_rowLen_of_isLegalRemoval hs
  rw [← gap_eq hc hw.le hs]
  by_cases he : S.card = 12
  · have hS := eq_of_subset_of_card_le (subset_fullStrip_of_isLegalRemoval hs)
      (by rw [card_fullStrip,hw,he])
    subst S
    rw [charge_eq hc hw.le hs _ _ (.inl hL),reduced_num hc hw.le hs he,← hL]
    simpa [value,num,add_comm] using hf
  have hi' : S.card < 12 := by omega
  rw [charge_eq hc hw.le hs _ _ (.inr hi'),show newtonCoeff 12 12 S = 0 by
    simp [newtonCoeff,not_le.mpr hi'],mul_zero,sub_zero]
  obtain ⟨Y,hY,hnd,heq⟩ := choices_cover L (S.image (shift 12)) hn
    (by rw [hL]; exact image_subset_image (subset_fullStrip_of_isLegalRemoval hs))
    (by rw [hL]; exact closed_shift hc hw hs)
  have hy : Y.length = S.card := by
    rw [← List.toFinset_card_of_nodup hnd,heq,card_image_of_injOn (shift_inj
      (by decide) hc hw.le hs)]
  have hh := List.all_eq_true.mp hp Y hY
  simp only [Bool.or_eq_true,beq_iff_eq,hy,he,false_or] at hh
  rw [← heq]
  exact properOK_sound Y P hnd (by omega) (by rw [heq]; exact fun x hx =>
    (shift_bounds (by decide) hc hw.le hs x hx).2) hh

end LiebAll.Rank.Twelve
