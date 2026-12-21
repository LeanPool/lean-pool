/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AttachEquiv
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pause
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PeriodArcs

/-!
# Moving a loop on the rim of a square

The bottom side follows the loop and the other three sides stay at its
current endpoint. The endpoint may move throughout the homotopy.
-/

@[expose] public section

open Set Metric Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
open Rose TwoSphere

private theorem rim_norm (z : Period.S) : ‖(rimMap z).val‖ = 1 := by
  change ‖z.val‖ = 1
  simpa only [mem_sphere,dist_zero_right] using z.property

theorem rimSlide_coords (z : Period.S) :
    ∃ s r : I, z.val = (square s r).val ∧ (s = 0 ∨ s = 1 ∨ r = 1 ∨ r = 0) := by
  refine ⟨U (rimMap z),Vt (rimMap z),congrArg Subtype.val (square_uv (rimMap z)).symm,?_⟩
  rcases boundary_square (rimMap z) (rim_norm z) with h|h|h|h
  · exact .inr (.inr (.inr h))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem rimSlide_mem (s r : I) (h : s = 0 ∨ s = 1 ∨ r = 1 ∨ r = 0) :
    (square s r).val ∈ sphere 0 1 := by
  apply pack_rim
  rcases h with h|h|h|h
  · exact ⟨0,Or.inl h⟩
  · exact ⟨0,Or.inr h⟩
  · exact ⟨1,Or.inr h⟩
  · exact ⟨1,Or.inl h⟩

variable {X : Type*} [TopologicalSpace X] (H : C(I × I, X))
  (closed : ∀ t : I, H (t, 1) = H (t, 0))

/-- Split the rim at half height. At the two cut points the horizontal
coordinate is either zero or one, so the two formulas agree by closedness. -/
def rimSlide : C(I × Period.S,X) where
  toFun p := if (Vt (rimMap p.2)).val ≤ (1 : ℝ) / 2 then H (p.1,U (rimMap p.2)) else H (p.1,0)
  continuous_toFun := by
    refine Continuous.if_le
      (H.continuous.comp (continuous_fst.prodMk (continuous_U.comp
        (rimMap.continuous.comp continuous_snd))))
      (H.continuous.comp (continuous_fst.prodMk continuous_const))
      (continuous_subtype_val.comp (continuous_Vt.comp (rimMap.continuous.comp continuous_snd)))
      continuous_const ?_
    rintro ⟨t,z⟩ he
    change (Vt (rimMap z)).val = (1 : ℝ) / 2 at he
    change H (t,U (rimMap z)) = H (t,0)
    rcases boundary_square (rimMap z) (rim_norm z) with h|h|h|h
    · norm_num [h] at he
    · rw [h]
    · rw [h,closed]
    · norm_num [h] at he

theorem rimSlide_eq (t s r : I) (z : Period.S) (eq : z.val = (square s r).val) :
    rimSlide H closed (t,z) = if r = 0 then H (t,s) else H (t,0) := by
  have he : rimMap z = square s r := Subtype.ext eq
  have hh := boundary_square (rimMap z) (rim_norm z)
  change (if (Vt (rimMap z)).val ≤ (1 : ℝ) / 2 then H (t,U (rimMap z)) else H (t,0)) = _
  rw [he,Pause.horizontal,Pause.vertical] at hh ⊢
  rcases hh with h|h|h|h
  · norm_num [h]
  · simp [h]
  · simp [h,closed]
  · norm_num [h]


theorem rimSlide_natural {Y : Type*} [TopologicalSpace Y] (h : C(I × I, X)) (k : C(I × I, Y))
    (ch : ∀ t : I, h (t,1) = h (t,0)) (ck : ∀ t : I, k (t,1) = k (t,0))
    (F : C(X,Y)) (nat : ∀ t s, F (h (t,s)) = k (t,s)) (t : I) (z : Period.S) :
    F (rimSlide h ch (t,z)) = rimSlide k ck (t,z) := by
  obtain ⟨s,r,eq,-⟩ := rimSlide_coords z
  rw [rimSlide_eq h ch t s r z eq,rimSlide_eq k ck t s r z eq]
  split <;> apply nat

section Family

variable {J : Type*} (H : J → C(I × I, X)) (closed : ∀ j t, H j (t, 1) = H j (t, 0))

/-- The new attaching maps are the terminal loops of the prescribed tracks. -/
def newRim (j : J) : C(Period.S,X) :=
  ⟨fun z => rimSlide (H j) (closed j) (1,z),
    (rimSlide (H j) (closed j)).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem newRim_bottom (j : J) (s : I) (z : Period.S) (eq : z.val = (square s 0).val) :
    newRim H closed j z = H j (1,s) := by
  exact (rimSlide_eq (H j) (closed j) 1 s 0 z eq).trans (ite_eq_left rfl)

theorem newRim_sides (j : J) (s r : I) (z : Period.S) (eq : z.val = (square s r).val)
    (side : s = 0 ∨ s = 1 ∨ r = 1) : newRim H closed j z = H j (1,0) := by
  refine (rimSlide_eq (H j) (closed j) 1 s r z eq).trans ?_
  rcases side with h|h|h
  · simp [h]
  · simp [h,closed]
  · simp [h]

end Family

open OAI.EilenbergGanea.CWCollar CyclicTowers.DiskHEP

/-- A homotopy of the lower edges of the attaching squares, with moving
endpoints, yields a homotopy equivalence of the two attachment spaces. -/
def AttachEquiv.ofRimSlide {U J : Type*} [TopologicalSpace U]
    (a : Attachment U J 2) (b : Attachment X J 2) (e : a.lower ≃ₜ b.lower)
    (H : J → C(I × I, b.lower)) (closed : ∀ j t, H j (t, 1) = H j (t, 0))
    (bottom0 : ∀ j s, b.chart j (square s 0) = (H j (0, s)).val)
    (sides0 : ∀ j s r, s = 0 ∨ s = 1 ∨ r = 1 → b.chart j (square s r) = (H j (0, 0)).val)
    (attach1 : ∀ j z, Cells.attach a j z = e.symm (newRim H closed j z)) :
    AttachEquiv a b where
  e := e
  slide j := {
    toFun := rimSlide (H j) (closed j)
    continuous_toFun := (rimSlide (H j) (closed j)).continuous
    map_zero_left := by
      intro z
      obtain ⟨s,r,eq,side⟩ := rimSlide_coords z
      have he : boundaryInclusion 2 z = square s r := Subtype.ext eq
      apply Subtype.ext
      change (rimSlide (H j) (closed j) (0,z)).val = b.chart j (boundaryInclusion 2 z)
      rw [rimSlide_eq (H j) (closed j) 0 s r z eq,he]
      by_cases h : r = 0
      · rw [ite_eq_left h,h,bottom0]
      · have hs : s = 0 ∨ s = 1 ∨ r = 1 :=
          side.imp_right (fun hs => hs.imp_right (fun hr => hr.resolve_right h))
        rw [ite_eq_right h,sides0 j s r hs]
    map_one_left := by
      intro z
      change newRim H closed j z = e (Cells.attach a j z)
      rw [attach1,e.apply_symm_apply] }

end WhiteheadDirect
