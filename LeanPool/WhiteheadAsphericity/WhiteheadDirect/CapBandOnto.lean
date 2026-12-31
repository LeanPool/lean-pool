/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapBand

/-!
# Seams and coverage of the annulus
-/
@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {K L F : Type u} {D : Simplices K L}

namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
local notation "N" => RimGrid.next (P.grid j)
local notation "A" => P.old (P.p j i)
local notation "B" => P.old (P.p j (N i))
local notation "U" => P.ring j i
local notation "V" => P.ring j (N i)
local notation "C₀" => P.center j

theorem band_zero (s : I) : P.band j i 0 s = P.core j i 1 s := by
  classical
  have eq : P.v j i 0 s = s := by
    unfold v
    split <;> simp [min_eq_left s.property.2]
  apply Simplices.Space.ext
  rw [P.core_one]
  simp [band, bandVal, eq]

theorem band_one (s : I) : (P.band j i 1 s).val = wt A (1-s) + wt B s := by
  classical
  have eq : P.v j i 1 s = 0 := by
    unfold v
    split <;> simp [min_eq_right s.property.1]
  simp [band, bandVal, eq]

theorem band_start (r : I) : (P.band j i r 0).val = wt A r + wt U (1-r) := by
  classical
  have eq : P.v j i r 0 = 0 := by
    unfold v
    split <;> simp [min_eq_left (sub_nonneg.mpr r.property.2)]
  simp [band, bandVal, eq]

theorem band_end (r : I) : (P.band j i r 1).val = wt B r + wt V (1-r) := by
  classical
  have eq : P.v j i r 1 = 1 - r := by
    unfold v
    split <;> simp [min_eq_right (sub_le_self 1 r.property.1)]
  simp [band, bandVal, eq]

theorem band_join (r : I) : P.band j i r 1 = P.band j (N i) r 0 := by
  apply Simplices.Space.ext
  rw [P.band_end, P.band_start]

private theorem left (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (one : a + b + c = 1) : ∃ r s, (P.band j i r s).val = wt A a + wt U b + wt V c := by
  let r : I := ⟨a, ha, by linarith⟩
  have h : 1 - (r : ℝ) = b+c := by dsimp [r]; linarith
  by_cases same : A = B
  · have ex : ∃ s : I, (b+c) * (s : ℝ) = c := by
      rcases (add_nonneg hb hc).eq_or_lt with h|h
      · exact ⟨0, by rw [← h, zero_mul]; linarith⟩
      · exact ⟨⟨c/(b+c), div_nonneg hc h.le, (div_le_iff₀ h).mpr (by linarith)⟩,
          mul_div_cancel₀ _ h.ne'⟩
    obtain ⟨s, hs⟩ := ex
    have eq : P.v j i r s = c := by rw [v, ite_eq_left same, h, hs]
    refine ⟨r, s, ?_⟩
    simp only [band, bandVal, eq, h, add_sub_cancel_right]
    rw [same, Tile.add, sub_add_cancel]
  · let s : I := ⟨c, hc, by linarith⟩
    have eq : P.v j i r s = c := by
      rw [v, ite_eq_right same, h, min_eq_left (by dsimp [s]; linarith)]
    refine ⟨r, s, ?_⟩
    simp [band, bandVal, eq, r, s, show 1-a-c=b by linarith]

theorem band_first_onto (y : P.shape.simplex (.inr (⟨j, i⟩, 1))) :
    ∃ r s, (P.band j i r s).val = y.val := by
  obtain ⟨a, b, c, ha, hb, hc, one, eq⟩ := Tile.cover (a := A) (b := U) (c := V)
    (by ext; simp [shape, tile]) (by simp [old, ring]) (P.diff j i) y
  rw [eq]
  exact P.left j i a b c ha hb hc one

theorem band_second_onto (y : P.shape.simplex (.inr (⟨j, i⟩, 2))) :
    ∃ r s, (P.band j i r s).val = y.val := by
  obtain ⟨a, b, c, ha, hb, hc, one, eq⟩ := Tile.cover (a := A) (b := B) (c := V)
    (by ext; simp [shape, tile]) (by simp [old, ring]) (by simp [old, ring]) y
  rw [eq]
  by_cases same : A = B
  · obtain ⟨r, s, h⟩ := P.left j i (a+b) 0 c (add_nonneg ha hb) le_rfl hc (by linarith)
    exact ⟨r, s, by rw [h, ← same, Tile.add, wt_zero, add_zero]⟩
  let r : I := ⟨a+b, add_nonneg ha hb, by linarith⟩
  let s : I := ⟨b+c, add_nonneg hb hc, by linarith⟩
  have h : 1 - (r : ℝ) = c := by dsimp [r]; linarith
  have le : c ≤ (s : ℝ) := by
    dsimp [s]
    linarith
  have eq : P.v j i r s = c := by rw [v, ite_eq_right same, h, min_eq_right le]
  refine ⟨r, s, ?_⟩
  simp [band, bandVal, eq, r, s, show 1-(a+b)=c by linarith]

end CapPlan
end WhiteheadDirect
