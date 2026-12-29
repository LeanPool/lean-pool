/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapDetect
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimDisk

/-!
# Gluing the two radial halves of a cap

The common circle has radial coordinate one half. Both formulas agree
on the entire circle, including the endpoints of every sector.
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

/-- Rescale the radial coordinate to the inner half of the disk. -/
def inn (r : I) : I := ⟨(r : ℝ)/2, by constructor <;> linarith [r.property.1, r.property.2]⟩
/-- Rescale the radial coordinate to the outer half of the disk. -/
def out (r : I) : I := ⟨(1+(r : ℝ))/2, by constructor <;> linarith [r.property.1, r.property.2]⟩

@[simp] theorem inn_zero : inn 0 = 0 := Subtype.ext (by simp [inn])
@[simp] theorem out_one : out 1 = 1 := Subtype.ext (by norm_num [out])
theorem join_radius : inn 1 = out 0 := by apply Subtype.ext; simp [inn, out]

theorem halves (r : I) : (∃ t, inn t = r) ∨ ∃ t, out t = r := by
  rcases le_total (2*(r : ℝ)) 1 with h|h
  · exact .inl ⟨⟨2*(r : ℝ), by linarith [r.property.1], h⟩, Subtype.ext (by simp [inn])⟩
  · exact .inr ⟨⟨2*(r : ℝ)-1, by constructor <;> linarith [r.property.2]⟩,
      Subtype.ext (by simp [out])⟩

private theorem continuous_reparam {Y : Type*} [TopologicalSpace Y]
    (f : I → I → Y) (hf : Continuous (fun z : I × I => f z.1 z.2))
    {g : I → I} (hg : Continuous g) :
    Continuous (fun z : I × I => f (g z.1) z.2) :=
  hf.comp ((hg.comp continuous_fst).prodMk continuous_snd)

private theorem strips :
    ∃ f : C(I × I, P.shape.Space), (∀ r s, f (inn r, s) = P.core j i r s) ∧
      (∀ r s, f (out r, s) = P.band j i r s) := by
  let left (r : I) : I := ⟨min (2*(r : ℝ)) 1,
    le_min (by linarith [r.property.1]) zero_le_one, min_le_right _ _⟩
  let right (r : I) : I := ⟨max (2*(r : ℝ)-1) 0,
    le_max_right _ _, max_le (by linarith [r.property.2]) zero_le_one⟩
  have cl : Continuous left := by unfold left; fun_prop
  have cr : Continuous right := by unfold right; fun_prop
  let f (z : I × I) := if 2*(z.1 : ℝ) ≤ 1 then P.core j i (left z.1) z.2
    else P.band j i (right z.1) z.2
  have cf : Continuous f := by
    refine Continuous.if_le
      (continuous_reparam (P.core j i) (P.continuous_core j i) cl)
      (continuous_reparam (P.band j i) (P.continuous_band j i) cr)
      (by fun_prop) continuous_const ?_
    intro z h
    rw [show left z.1 = 1 from Subtype.ext (by simp [left, h]),
      show right z.1 = 0 from Subtype.ext (by simp [right, h]), P.band_zero]
  have first (r s : I) : f (inn r, s) = P.core j i r s := by
    unfold f
    rw [ite_eq_left (by dsimp [inn]; linarith [r.property.2])]
    exact congrArg (fun t => P.core j i t s) (Subtype.ext (by simp [left, inn, show 2*((r :
      ℝ)/2) = r by ring, min_eq_left r.property.2]))
  refine ⟨⟨f, cf⟩, first, fun r s => ?_⟩
  change f (out r, s) = _
  rcases r.property.1.eq_or_lt with h|h
  · have eq : r = 0 := Subtype.ext h.symm
    rw [eq, ← join_radius, first, P.band_zero]
  unfold f
  rw [ite_eq_right (by dsimp [out]; linarith)]
  exact congrArg (fun t => P.band j i t s) (Subtype.ext (by simp [right, out, show 2*((1+(r :
    ℝ))/2)-1 = r by ring, max_eq_left r.property.1]))

/-- A disk filling of each rim that agrees with the inner cone and outer band charts. -/
structure Fill (P : CapPlan D F) where
  /-- The continuous filling map for each attaching circle. -/
  disk : F → C(Disk 2, P.shape.Space)
  inner : ∀ j i r s, disk j ((P.grid j).point i (inn r) s) = P.core j i r s
  outer : ∀ j i r s, disk j ((P.grid j).point i (out r) s) = P.band j i r s

theorem fill : Nonempty P.Fill := by
  choose f left right using P.strips
  have radial (j : F) : ∃ d : C(Disk 2, P.shape.Space),
      ∀ i r s, d ((P.grid j).point i r s) = f j i (r, s) := by
    apply (P.grid j).fill (fun i r s => f j i (r, s)) (fun i => (f j i).continuous)
    · intro i k s t
      rw [← inn_zero, left, left]
      exact Simplices.Space.ext ((P.core_zero _ _ _).trans (P.core_zero _ _ _).symm)
    · intro i r
      rcases halves r with ⟨t, rfl⟩|⟨t, rfl⟩
      · rw [left, left, P.core_join]
      · rw [right, right, P.band_join]
  choose d hd using radial
  exact ⟨⟨d, fun j i r s => (hd j i _ _).trans (left j i r s),
    fun j i r s => (hd j i _ _).trans (right j i r s)⟩⟩

end CapPlan
end WhiteheadDirect
