/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapPlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Tile

/-!
# The inner cone of a simplicial cap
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

theorem diff : U ≠ V := by
  rw [ne_eq,P.ring_inj]
  exact ((P.grid j).apart i).symm

theorem core_mem (r s : I) : ∃ t, wt C₀ (1-r) + wt U ((r : ℝ)*(1-s)) + wt V ((r : ℝ)*s) ∈
    P.shape.simplex t := by
  classical
  refine ⟨.inr (⟨j,i⟩,0),Tile.mem (a := C₀) (b := U) (c := V)
    ?_ ?_ ?_ (sub_nonneg.mpr r.property.2) (mul_nonneg r.property.1 (sub_nonneg.mpr s.property.2))
    (mul_nonneg r.property.1 s.property.1) (by ring)⟩ <;> simp [shape,tile]

/-- Parametrize the inner triangle by the radius and the position along its ring edge. -/
def core (r s : I) : P.shape.Space where
  val := wt C₀ (1-r) + wt U ((r : ℝ)*(1-s)) + wt V ((r : ℝ)*s)
  property := P.core_mem j i r s

theorem continuous_core : Continuous fun z : I × I => P.core j i z.1 z.2 := by
  classical
  apply Tile.continuous_tile (.inr (⟨j,i⟩,0))
  · exact ((continuous_wt _ (by fun_prop)).add (continuous_wt _ (by fun_prop))).add
      (continuous_wt _ (by fun_prop))
  · intro z
    obtain ⟨r,s⟩ := z
    exact Tile.mem (a := C₀) (b := U) (c := V)
      (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile])
      (sub_nonneg.mpr r.property.2) (mul_nonneg r.property.1 (sub_nonneg.mpr s.property.2))
      (mul_nonneg r.property.1 s.property.1) (by ring)

theorem core_zero (s : I) : (P.core j i 0 s).val = wt C₀ 1 := by simp [core]
theorem core_one (s : I) : (P.core j i 1 s).val = wt U (1-s) + wt V s := by simp [core]

theorem core_join (r : I) : P.core j i r 1 = P.core j (N i) r 0 := by
  apply Simplices.Space.ext
  simp [core]

theorem core_onto (y : P.shape.simplex (.inr (⟨j, i⟩, 0))) :
    ∃ r s, (P.core j i r s).val = y.val := by
  obtain ⟨a,b,c,ha,hb,hc,one,eq⟩ := Tile.cover (a := C₀) (b := U) (c := V)
    (by ext; simp [shape,tile]) (P.center_ne_ring j j _) (P.diff j i) y
  let r : I := ⟨b+c,add_nonneg hb hc,by linarith⟩
  have ex : ∃ s : I, (b+c) * (s : ℝ) = c := by
    rcases (add_nonneg hb hc).eq_or_lt with h|h
    · exact ⟨0,by rw [← h,zero_mul]; linarith⟩
    · exact ⟨⟨c/(b+c),div_nonneg hc h.le,(div_le_iff₀ h).mpr (by linarith)⟩,
        mul_div_cancel₀ _ h.ne'⟩
  obtain ⟨s,hs⟩ := ex
  exact ⟨r,s,by
    simp only [core,r,eq,hs,show 1-(b+c)=a by linarith,
      show (b+c)*(1-(s : ℝ))=b by linarith]⟩

end CapPlan
end WhiteheadDirect
