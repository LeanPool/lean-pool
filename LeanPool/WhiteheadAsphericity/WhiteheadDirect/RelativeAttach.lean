/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.EdgeMap
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells

/-!
# Restriction of a disk attachment to a closed subspace

An open disk which meets the subspace must have its whole characteristic
image in the subspace. For the other disks, the closed set test reduces
to a test on the lower skeleton. No local finiteness is required.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

variable {X J : Type*} [TopologicalSpace X]

/-- Conditions for restricting a disk attachment to a closed subset formed from retained disks and
lower points. -/
structure RelativeAttach (a : Attachment X J 2) (S : Set X) : Prop where
  closed : IsClosed S
  stable : ∀ j (z : Disk 2), ‖z.val‖ < 1 → a.chart j z ∈ S → ∀ w, a.chart j w ∈ S

namespace RelativeAttach

variable (a : Attachment X J 2) (S : Set X)

/-- The part of the old lower space retained by the subset. -/
def R : Set a.lower := {x | x.val ∈ S}

/-- The disk indices whose entire characteristic disk lies in the subset. -/
abbrev Keep := {j : J // ∀ z, a.chart j z ∈ S}

/-- The retained lower space as a subset of the new carrier. -/
def low : Set S := Subtype.val ⁻¹' a.lower

/-- The characteristic map of a retained disk with codomain restricted to the subset. -/
def chart (j : Keep a S) : C(Disk 2,S) :=
  ⟨fun z => ⟨a.chart j.val z,j.property z⟩,(a.chart j.val).continuous.subtype_mk _⟩

/-- The map presenting the subset by the retained lower space and disks. -/
def q : low a S ⊕ (Σ _ : Keep a S, Disk 2) → S :=
  Sum.elim Subtype.val (fun p => chart a S p.1 p.2)

variable {a S} (h : RelativeAttach a S)

include h in
theorem quotient : IsQuotientMap (q a S) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨?_,fun A => ⟨fun hA => hA.preimage (continuous_subtype_val.sumElim
    (continuous_sigma fun j => (chart a S j).continuous)),?_⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y|⟨j,z⟩,rfl⟩ := a.quotient.surjective x
    · exact ⟨.inl ⟨⟨y.val,hx⟩,y.property⟩,rfl⟩
    rcases (Attachment.disk_norm_le z).lt_or_eq with hz|hz
    · exact ⟨.inr ⟨⟨j,h.stable j z hz hx⟩,z⟩,rfl⟩
    · exact ⟨.inl ⟨⟨_,hx⟩,a.boundary j z hz⟩,rfl⟩
  intro hA
  let B : Set X := Subtype.val '' A
  have mem (x : S) : x.val ∈ B ↔ x ∈ A :=
    ⟨by rintro ⟨y,hy,e⟩; exact Subtype.val_injective e ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  have lowerClosed : IsClosed (a.lower ∩ B) := by
    have hc : IsClosed (low a S) := a.closed_lower.preimage continuous_subtype_val
    have hf : IsClosed ((Subtype.val : low a S → S) ⁻¹' A) := hA.preimage continuous_inl
    convert h.closed.isClosedMap_subtype_val _ (hc.isClosedMap_subtype_val _ hf) using 1
    ext x
    constructor
    · rintro ⟨ha,y,hy,rfl⟩
      exact ⟨y,⟨⟨y,ha⟩,hy,rfl⟩,rfl⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z.property,z.val,hz,rfl⟩
  suffices hh : IsClosed B by
    rw [← Set.preimage_image_eq A Subtype.val_injective]
    exact hh.preimage continuous_subtype_val
  apply a.quotient.isClosed_preimage.mp
  rw [isClosed_sum_iff,isClosed_sigma_iff]
  constructor
  · change IsClosed ((Subtype.val : a.lower → X) ⁻¹' B)
    convert lowerClosed.preimage (continuous_subtype_val (p := (· ∈ a.lower))) using 1
    exact Set.ext fun y => ⟨fun hy => ⟨y.property,hy⟩,fun hy => hy.2⟩
  intro j
  change IsClosed (a.chart j ⁻¹' B)
  by_cases hj : ∀ z, a.chart j z ∈ S
  · let k : Keep a S := ⟨j,hj⟩
    have hc : IsClosed (chart a S k ⁻¹' A) :=
      hA.preimage (continuous_inr.comp (continuous_sigmaMk (i := k)))
    convert hc using 1
    exact Set.ext fun z => mem (chart a S k z)
  · convert lowerClosed.preimage (a.chart j).continuous using 1
    ext z
    refine ⟨fun hz => ⟨?_,hz⟩,fun hz => hz.2⟩
    rcases (Attachment.disk_norm_le z).lt_or_eq with hlt|he
    · obtain ⟨x,_,e⟩ := hz
      exact (hj (h.stable j z hlt (e ▸ x.property))).elim
    · exact a.boundary j z he

/-- The induced disk attachment on the subset. -/
def restrict : Attachment S (Keep a S) 2 where
  lower := low a S
  closed_lower := a.closed_lower.preimage continuous_subtype_val
  chart := chart a S
  boundary j z hz := a.boundary j.val z hz
  interior j z hz := a.interior j.val z hz
  disjoint j k z w hz hw he := by
    obtain ⟨hjk,hzw⟩ := a.disjoint j.val k.val z w hz hw (congrArg Subtype.val he)
    exact ⟨Subtype.ext hjk,hzw⟩
  quotient := h.quotient

/-- Identify the original lower-space intersection with the lower part of the restriction. -/
def lowerEquiv : R a S ≃ₜ h.restrict.lower where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    _).subtype_mk _

@[simp] theorem lowerEquiv_val (x : R a S) : (h.lowerEquiv x).val.val = x.val.val := rfl

@[simp] theorem lowerEquiv_symm_val (x : h.restrict.lower) :
    (h.lowerEquiv.symm x).val.val = x.val.val := rfl

@[simp] theorem chart_val (j : Keep a S) (z : Disk 2) :
    (h.restrict.chart j z).val = a.chart j.val z := rfl

@[simp] theorem attach_val (j : Keep a S) (z : CyclicTowers.DiskHEP.Boundary 2) :
    (h.lowerEquiv.symm (Cells.attach h.restrict j z)).val = Cells.attach a j.val z := rfl


section CW

variable [T2Space X] [CWComplex (univ : Set X)]

private theorem cell (S : CWComplex.Subcomplex (univ : Set X))
    {n : ℕ} (i : Cell (X := X) n) (z : Disk n) (hz : ‖z.val‖ < 1)
    (hs : characteristic i z ∈ (S : Set X)) (w : Disk n) :
    characteristic i w ∈ (S : Set X) := by
  have ho : characteristic i z ∈ RelCWComplex.openCell n i :=
    ⟨z.val,by simpa only [Metric.mem_ball,dist_zero_right] using hz,rfl⟩
  have hi : i ∈ S.I n := by_contra fun hn =>
    (S.disjoint_openCell_subcomplex_of_notMem hn).notMem_of_mem_left ho hs
  exact S.closedCell_subset_of_mem hi ⟨w.val,w.property,rfl⟩

theorem actual (hd : DimLETwo (univ : Set X)) (S : CWComplex.Subcomplex (univ : Set X)) :
    RelativeAttach (actualAttachment 2 hd) (S : Set X) where
  closed := S.closed
  stable := cell S

theorem edge (S : CWComplex.Subcomplex (univ : Set X)) (i : EdgeMap.edge X) (s : I)
    (h0 : s ≠ 0) (h1 : s ≠ 1) (hs : (EdgeMap.path i s).val ∈ (S : Set X)) (t : I) :
    (EdgeMap.path i t).val ∈ (S : Set X) := by
  let z := TwoSphere.pack (fun _ : Fin 1 => s)
  have hz : ‖z.val‖ < 1 := by
    refine (Attachment.disk_norm_le z).lt_of_ne fun e => ?_
    have he := Rose.Charts.time_boundary z (by rw [Metric.mem_sphere,dist_zero_right]; exact e)
    have time : Rose.Charts.time z = s :=
      congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0
    rw [time] at he
    exact he.elim h0 h1
  exact cell S i z hz hs (TwoSphere.pack (fun _ : Fin 1 => t))

end CW

section Homotopy

variable {Y : Type*} [TopologicalSpace Y] {T : Set Y}

/-- Restrict both the source and the target of a map of pairs. -/
def restrictMap (f : C(X, Y)) (hf : MapsTo f S T) : C(S, T) :=
  ⟨fun x => ⟨f x.val,hf x.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Restrict a homotopy of maps of pairs to the specified subspaces. -/
def restrictHomotopy {f g : C(X, Y)} (H : f.Homotopy g)
    (hf : MapsTo f S T) (hg : MapsTo g S T)
    (ht : ∀ t : I, ∀ x ∈ S, H (t,x) ∈ T) :
    (restrictMap f hf).Homotopy (restrictMap g hg) where
  toFun p := ⟨H (p.1,p.2.val),ht p.1 p.2.val p.2.property⟩
  continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (H.apply_zero x.val)
  map_one_left x := Subtype.ext (H.apply_one x.val)

@[simp] theorem restrictMap_val (f : C(X, Y)) (hf : MapsTo f S T) (x : S) :
    (restrictMap f hf x).val = f x.val := rfl

@[simp] theorem restrictHomotopy_val {f g : C(X, Y)} (H : f.Homotopy g)
    (hf : MapsTo f S T) (hg : MapsTo g S T)
    (ht : ∀ t : I, ∀ x ∈ S, H (t,x) ∈ T) (t : I) (x : S) :
    (restrictHomotopy H hf hg ht (t,x)).val = H (t,x.val) := rfl

end Homotopy

end RelativeAttach
end WhiteheadDirect
