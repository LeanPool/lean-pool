/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapCore

/-!
# The annulus in the simplicial mapping cylinder

The two triangles in a strip are separated by the diagonal. When
the two letters on the outer edge coincide, the whole strip is one
triangle with its outer interval collapsed. Its interior remains
injectively parametrized.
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
/-- The weight at the far ring vertex, with a separate formula for a repeated outer vertex. -/
def v (r s : I) := if A = B then (1 - (r : ℝ))*s else min (s : ℝ) (1-r)

/-- The barycentric coordinates of a point in the band between the outer edge and the ring. -/
def bandVal (r s : I) :=
  let v := P.v j i r s
  wt A ((r : ℝ) - (s-v)) + wt B ((s : ℝ)-v) +
    wt U (1-(r : ℝ)-v) + wt V v

theorem bounds (r s : I) : 0 ≤ P.v j i r s ∧ P.v j i r s ≤ (s : ℝ) ∧
    P.v j i r s ≤ 1 - (r : ℝ) ∧ (s : ℝ) - P.v j i r s ≤ r := by
  unfold v
  have a := sub_nonneg.mpr r.property.2
  split
  · exact ⟨mul_nonneg a s.property.1,mul_le_of_le_one_left s.property.1
        (sub_le_self _ r.property.1),
      mul_le_of_le_one_right a s.property.2,by nlinarith [r.property.1,s.property.2]⟩
  · refine ⟨le_min s.property.1 a,min_le_left _ _,min_le_right _ _,?_⟩
    rcases le_total (s : ℝ) (1 - (r : ℝ)) with h|h
    · rw [min_eq_left h,sub_self]; exact r.property.1
    rw [min_eq_right h]; linarith [s.property.2]

theorem band_first (r s : I) (h : A = B ∨ (s : ℝ) ≤ 1 - (r : ℝ)) :
    P.bandVal j i r s ∈ P.shape.simplex (.inr (⟨j,i⟩,1)) := by
  classical
  have low : wt A ((r : ℝ) - (s-P.v j i r s)) + wt B ((s : ℝ)-P.v j i r s) = wt A r := by
    by_cases he : A = B
    · rw [he,Tile.add,sub_add_cancel]
    · have eq : P.v j i r s = s := by rw [v,ite_eq_right he,min_eq_left (h.resolve_left he)]
      rw [eq,sub_self,sub_zero,wt_zero,add_zero]
  unfold bandVal
  dsimp only
  rw [low]
  exact Tile.mem (a := A) (b := U) (c := V)
    (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile]) r.property.1
    (sub_nonneg.mpr (P.bounds j i r s).2.2.1) (P.bounds j i r s).1 (by ring)

theorem band_second (r s : I) (h : A ≠ B ∧ 1 - (r : ℝ) ≤ (s : ℝ)) :
    P.bandVal j i r s ∈ P.shape.simplex (.inr (⟨j,i⟩,2)) := by
  classical
  have eq : P.v j i r s = 1 - (r : ℝ) := by rw [v,ite_eq_right h.1,min_eq_right h.2]
  unfold bandVal
  dsimp only
  rw [eq,sub_self,wt_zero,add_zero]
  exact Tile.mem (a := A) (b := B) (c := V)
    (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile])
    (by linarith [s.property.2]) (sub_nonneg.mpr h.2) (sub_nonneg.mpr r.property.2) (by ring)

theorem band_mem (r s : I) : ∃ t, P.bandVal j i r s ∈ P.shape.simplex t := by
  by_cases h : A = B ∨ (s : ℝ) ≤ 1 - (r : ℝ)
  · exact ⟨_,P.band_first j i r s h⟩
  push Not at h
  exact ⟨_,P.band_second j i r s ⟨h.1,h.2.le⟩⟩

open scoped Classical in
/-- The point of the cap represented by the band coordinates. -/
def band (r s : I) : P.shape.Space where
  val := P.bandVal j i r s
  property := P.band_mem j i r s

theorem continuous_band : Continuous fun z : I × I => P.band j i z.1 z.2 := by
  let f (z : I × I) := P.band j i z.1 z.2
  have hv : Continuous fun z : I × I => P.v j i z.1 z.2 := by
    unfold v
    split <;> fun_prop
  have hc : Continuous fun z => (f z).val := by
    dsimp only [f,band,bandVal]
    exact (((continuous_wt _ (by fun_prop)).add (continuous_wt _ (by fun_prop))).add
      (continuous_wt _ (by fun_prop))).add (continuous_wt _ hv)
  by_cases e : A = B
  · exact Tile.continuous_tile _ f hc (fun z => P.band_first j i z.1 z.2 (.inl e))
  let S := {z : I × I | (z.2 : ℝ) ≤ 1 - z.1}
  let T := {z : I × I | 1 - (z.1 : ℝ) ≤ z.2}
  have cs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have ct : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have cover : S ∪ T = univ := eq_univ_of_forall (fun z => le_total (z.2 : ℝ) (1 - (z.1 : ℝ)))
  rw [← continuousOn_univ,← cover]
  apply ContinuousOn.union_of_isClosed _ _ cs ct
  · exact continuousOn_iff_continuous_domRestrict.mpr (Tile.continuous_tile _ _
      (hc.comp continuous_subtypeVal) (fun z : S => P.band_first j i _ _ (.inr z.property)))
  · exact continuousOn_iff_continuous_domRestrict.mpr (Tile.continuous_tile _ _
      (hc.comp continuous_subtypeVal) (fun z : T => P.band_second j i _ _ ⟨e,z.property⟩))

end CapPlan
end WhiteheadDirect
