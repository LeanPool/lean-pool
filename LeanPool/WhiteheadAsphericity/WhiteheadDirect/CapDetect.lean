/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapBandOnto

/-!
# Detecting sectors by barycentric coordinates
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

open scoped Classical in
theorem core_center (r s : I) (k : F) :
    (P.core j i r s).val (P.center k) = if k = j then 1 - (r : ℝ) else 0 := by
  by_cases h : k = j <;> simp [core, wt, center, ring, h]

theorem band_center (r s : I) (k : F) :
    (P.band j i r s).val (P.center k) = 0 := by
  simp [band, bandVal, wt, center, old, ring]

theorem core_old (r s : I) (k : K) :
    (P.core j i r s).val (P.old k) = 0 := by
  simp [core, wt, center, old, ring]

theorem band_right (r s : I) (h : A ≠ B) :
    (P.band j i r s).val B = (s : ℝ) - P.v j i r s := by
  have he : P.p j (N i) ≠ P.p j i := fun e => h (congrArg P.old e.symm)
  simp [band, bandVal, wt, old, he, ring]

theorem core_u (r s : I) :
    (P.core j i r s).val U = (r : ℝ) * (1-s) := by
  simp only [core, Pi.add_apply, at_wt, off (P.diff j i), off (P.center_ne_ring j j i).symm,
    zero_add, add_zero]

theorem core_v (r s : I) :
    (P.core j i r s).val V = (r : ℝ) * s := by
  simp only [core, Pi.add_apply, at_wt, off (P.diff j i).symm,
    off (P.center_ne_ring j j _).symm, zero_add]

theorem band_u (r s : I) :
    (P.band j i r s).val U = 1 - (r : ℝ) - P.v j i r s := by
  simp only [band, bandVal, Pi.add_apply, at_wt, off (P.diff j i), add_zero]
  simp [wt, old, ring]

theorem band_v (r s : I) :
    (P.band j i r s).val V = P.v j i r s := by
  simp only [band, bandVal, Pi.add_apply, at_wt, off (P.diff j i).symm, add_zero]
  simp [wt, old, ring]

theorem band_sum (r s : I) :
    (P.band j i r s).val U + (P.band j i r s).val V = 1 - (r : ℝ) := by
  rw [P.band_u, P.band_v, sub_add_cancel]

theorem core_sum (r s : I) :
    (P.core j i r s).val U + (P.core j i r s).val V = (r : ℝ) := by
  rw [P.core_u, P.core_v]
  ring

theorem band_v_zero (r s : I) (hr : (r : ℝ) < 1)
    (h : (P.band j i r s).val V = 0) : s = 0 := by
  rw [P.band_v, v] at h
  apply Subtype.ext
  split at h
  · exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hr).ne'
  · rcases le_total (s : ℝ) (1-r) with l|l
    · rwa [min_eq_left l] at h
    · rw [min_eq_right l] at h
      exact ((sub_pos.mpr hr).ne' h).elim

theorem band_inj (r s t w : I) (hr : (r : ℝ) < 1)
    (eq : P.band j i r s = P.band j i t w) : r = t ∧ s = w := by
  have h := P.band_sum j i r s
  rw [eq, P.band_sum] at h
  obtain rfl : r = t := Subtype.ext (by linarith)
  have he := P.band_v j i r s
  rw [eq, P.band_v] at he
  refine ⟨rfl, Subtype.ext ?_⟩
  by_cases same : A = B
  · rw [v, v, ite_eq_left same, ite_eq_left same] at he
    exact (mul_left_cancel₀ (sub_pos.mpr hr).ne' he).symm
  · have hh := P.band_right j i r s same
    rw [eq, P.band_right _ _ _ _ same, he] at hh
    linarith

theorem core_inj (r s t w : I) (hr : 0 < (r : ℝ))
    (eq : P.core j i r s = P.core j i t w) : r = t ∧ s = w := by
  have h := P.core_sum j i r s
  rw [eq, P.core_sum] at h
  obtain rfl : r = t := Subtype.ext h.symm
  have he := P.core_v j i r s
  rw [eq, P.core_v] at he
  exact ⟨rfl, Subtype.ext (mul_left_cancel₀ hr.ne' he.symm)⟩

end CapPlan
end WhiteheadDirect
