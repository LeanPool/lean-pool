/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Bigon
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BigonDeform
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AttachmentPart
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimSlide

/-!
# Contracting the bigons inside a disk attachment

The second family of disks belongs to the lower space of the partial
attachment. A section and the left arcs cover the original lower space.
Injectivity on these arcs suffices, since the remaining moving points lie
in open disks, where characteristic maps already have unique coordinates.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

namespace Bigon

/-- Only the two extreme transverse coordinates can hit the bottom side
at positive radius. -/
private theorem bottom_param (t r s : I) (ht : t ≠ 0)
    (he : bend (t, r) = Rose.square s 0) : r = 0 ∨ r = 1 := by
  rcases le_total (2 * (s : ℝ)) 1 with h|h
  · let u : I := ⟨1 - 2 * (s : ℝ), sub_nonneg.mpr h, by linarith [s.property.1]⟩
    have hu : 2 * (s : ℝ) = 1 - (u : ℝ) := by dsimp [u]; ring
    exact .inl ((fibre (t, r) (u, 0) (he.trans (left u s hu).symm)).2.resolve_left ht)
  · let u : I := ⟨2 * (s : ℝ) - 1, sub_nonneg.mpr h, by linarith [s.property.2]⟩
    have hu : 2 * (s : ℝ) = 1 + (u : ℝ) := by dsimp [u]; ring
    exact .inr ((fibre (t, r) (u, 1) (he.trans (right u s hu).symm)).2.resolve_left ht)

theorem bend_interior (t r : I) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ‖(bend (t, r)).val‖ < 1 := by
  apply lt_of_le_of_ne (Attachment.disk_norm_le _)
  intro h
  let z := bend (t, r)
  rcases Rose.boundary_square z h with hv|hs
  · have eq : z = Rose.square (Rose.U z) 0 :=
      (Rose.square_uv z).symm.trans (congrArg (Rose.square (Rose.U z)) hv)
    exact (bottom_param t r _ ht0 eq).elim hr0 hr1
  · exact ht1 ((clock_bend t r).symm.trans
      ((congrArg clock (Rose.square_uv z).symm).trans (clock_side _ _ hs)))

theorem bend_left_rim (t : I) : ‖(bend (t, 0)).val‖ = 1 := by
  let u : I := ⟨(1 - (t : ℝ))/2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  rw [left t u (by dsimp [u]; ring)]
  simpa only [mem_sphere, dist_zero_right] using rimSlide_mem u 0 (.inr (.inr (.inr rfl)))

end Bigon

variable {X Y J K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [Finite J] [Finite K]
  (a : Attachment X (J ⊕ K) 2)

/-- The indicated point of a bigon, as a point of the enlarged lower space. -/
def bigonPoint (j : K) (t r : I) : (attachmentPart a).lower :=
  ⟨a.chart (.inr j) (Bigon.bend (t, r)), (attachmentPart.mem_lower_iff a _).mpr
    (.inr ⟨j, _, rfl⟩)⟩

theorem bigonPoint_val (j : K) (t r : I) :
    (bigonPoint a j t r).val = a.chart (.inr j) (Bigon.bend (t, r)) := rfl

theorem attachedDeform (p : C((attachmentPart a).lower, Y)) (s : C(Y, (attachmentPart a).lower))
    (sec : ∀ y, p (s y) = y) (old : ∀ y, (s y).val ∈ a.lower)
    (cover : ∀ x : a.lower, (∃ y, (s y).val = x.val) ∨
      ∃ j t, a.chart (.inr j) (Bigon.bend (t, 0)) = x.val)
    (proj : ∀ j t r, p (bigonPoint a j t r) = p (bigonPoint a j t 1))
    (right : ∀ j t, s (p (bigonPoint a j t 1)) = bigonPoint a j t 1)
    (sides : ∀ j u v, u = 0 ∨ u = 1 ∨ v = 1 →
      a.chart (.inr j) (Rose.square u v) = a.chart (.inr j) (Rose.square 0 0))
    (away : ∀ j t, t ≠ 0 → t ≠ 1 → ∀ y, bigonPoint a j t 0 ≠ s y)
    (inj : ∀ j k t u, t ≠ 0 → t ≠ 1 →
      bigonPoint a j t 0 = bigonPoint a k u 0 → j = k ∧ t = u) :
    ∃ H : C(I × (attachmentPart a).lower, (attachmentPart a).lower),
      (∀ x, H (0, x) = x) ∧ (∀ t x, p (H (t, x)) = p x) ∧
      ∀ x y, p x = p y → H (1, x) = H (1, y) := by
  let b (j : K) : C(I × I, (attachmentPart a).lower) :=
    ⟨fun z => bigonPoint a j z.1 z.2,
      ((a.chart (.inr j)).continuous.comp Bigon.bend.continuous).subtype_mk _⟩
  have ends (j : K) (t r : I) (ht : t = 0 ∨ t = 1) :
      bigonPoint a j t r = bigonPoint a j t 1 := by
    apply Subtype.ext
    rw [bigonPoint_val, bigonPoint_val]
    rcases ht with rfl|rfl
    · rw [Bigon.zero, Bigon.zero 1]
    · obtain ⟨u, v, h, hs⟩ := Bigon.one r
      obtain ⟨u', v', h', hs'⟩ := Bigon.one 1
      rw [h, h', sides _ _ _ hs, sides _ _ _ hs']
  have off (j : K) (t r : I) (ht : t ≠ 0) (ht' : t ≠ 1) (hr : r ≠ 1) :
      ∀ y, bigonPoint a j t r ≠ s y := by
    by_cases h : r = 0
    · subst r
      exact away j t ht ht'
    intro y he
    have mem : (bigonPoint a j t r).val ∈ a.lower := he.symm ▸ old y
    exact a.interior (.inr j) _ (Bigon.bend_interior t r ht ht' h hr) mem
  refine bigonDeform p s sec b ?_ proj right ends off ?_
  · intro x
    rcases (attachmentPart.mem_lower_iff a _).mp x.property with h|⟨j, z, h⟩
    · rcases cover ⟨x.val, h⟩ with ⟨y, hy⟩|⟨j, t, he⟩
      · exact .inl ⟨y, Subtype.ext hy⟩
      · exact .inr ⟨j, t, 0, Subtype.ext he⟩
    · obtain ⟨⟨t, r⟩, rfl⟩ := Bigon.onto z
      exact .inr ⟨j, t, r, Subtype.ext h⟩
  · intro j k t r u v ht ht' hr he
    change bigonPoint a j t r = bigonPoint a k u v at he
    have notRight : bigonPoint a k u v ≠ bigonPoint a k u 1 :=
      fun h => off j t r ht ht' hr _ (he.trans (h.trans (right k u).symm))
    have hu : ¬ (u = 0 ∨ u = 1) := fun h => notRight (ends k u v h)
    have hv : v ≠ 1 := fun h => notRight (congrArg (bigonPoint a k u) h)
    have eq := congrArg Subtype.val he
    rw [bigonPoint_val, bigonPoint_val] at eq
    by_cases h : r = 0
    · subst r
      have hv0 : v = 0 := by
        by_contra hn
        have hnorm := Bigon.bend_interior u v (fun h => hu (.inl h)) (fun h => hu (.inr h)) hn hv
        exact a.interior (.inr k) _ hnorm (eq ▸ a.boundary (.inr j) _ (Bigon.bend_left_rim t))
      subst v
      exact (inj j k t u ht ht' he).imp_right fun h => ⟨h, rfl⟩
    have hnorm := Bigon.bend_interior t r ht ht' h hr
    have hvnorm : ‖(Bigon.bend (u, v)).val‖ < 1 :=
      lt_of_le_of_ne (Attachment.disk_norm_le _) fun hv' =>
        a.interior (.inr j) _ hnorm (eq.symm ▸ a.boundary (.inr k) _ hv')
    obtain ⟨hj, hz⟩ := a.disjoint (.inr j) (.inr k) _ _ hnorm hvnorm eq
    obtain ⟨htu, hrv⟩ := Bigon.fibre (t, r) (u, v) hz
    exact ⟨Sum.inr.inj hj, htu, hrv.resolve_left ht⟩

end WhiteheadDirect
