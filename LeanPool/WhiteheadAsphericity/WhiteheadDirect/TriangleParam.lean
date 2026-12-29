/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TriangleCoordinates
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimSlide

/-!
# A triangle parametrized by a characteristic square

The three equal pieces of the bottom side trace AB, BC and CA. The
other sides go to A. The radial coordinate measures the sum of the
weights at B and C, and the transverse coordinate divides that weight
between them.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Triangle
open Rose Coordinates

/-- The radial coordinate read from the square coordinates of a disk point. -/
def radius : C(Disk 2,ℝ) :=
  ⟨fun z => rad (U z) (Vt z),by
    have hu := continuous_subtypeVal.comp continuous_U
    have hv := continuous_subtypeVal.comp continuous_Vt
    unfold rad height
    fun_prop⟩

/-- The transverse ratio used to divide the radial weight between two triangle vertices. -/
def ratio : C(Disk 2,ℝ) :=
  ⟨fun z => transverse (radius z) (U z),by
    have hu := continuous_subtypeVal.comp continuous_U
    unfold transverse skew
    fun_prop⟩

/-- The barycentric weight of the second vertex of the triangle. -/
def b : C(Disk 2,ℝ) :=
  ⟨fun z => radius z * (1 - ratio z),radius.continuous.mul (continuous_const.sub ratio.continuous)⟩

/-- The barycentric weight of the third vertex of the triangle. -/
def c : C(Disk 2,ℝ) :=
  ⟨fun z => radius z * ratio z,radius.continuous.mul ratio.continuous⟩

private theorem sum_eq (z : Disk 2) : b z + c z = radius z := by
  change radius z * (1 - ratio z) + radius z * ratio z = radius z
  ring

private theorem radial (s t : I) : radius (square s t) = rad s t := by
  change rad (U (square s t)) (Vt (square s t)) = _
  rw [Pause.horizontal,Pause.vertical]

private theorem ratio_eq (s t : I) : ratio (square s t) = transverse (rad s t) s := by
  change transverse (radius (square s t)) (U (square s t)) = _
  rw [radial,Pause.horizontal]

theorem nonneg (z : Disk 2) : 0 ≤ b z ∧ 0 ≤ c z ∧ b z + c z ≤ 1 := by
  obtain ⟨hr,hu,hq,hq'⟩ := bounds (U z).property (Vt z).property
  exact ⟨mul_nonneg hr (sub_nonneg.mpr hq'),mul_nonneg hr hq,(sum_eq z).trans_le hu⟩

theorem sides (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 1) :
    b (square s t) = 0 ∧ c (square s t) = 0 := by
  have hr : radius (square s t) = 0 := by
    rw [radial]
    rcases h with rfl|rfl|rfl <;> norm_num [rad,height]
  simp [b,c,hr]

theorem ab (s t : I) (h : (s : ℝ) * 3 = (t : ℝ)) :
    b (square s 0) = (t : ℝ) ∧ c (square s 0) = 0 := by
  have hr : rad s 0 = t := by
    rw [rad,height,sub_zero,one_mul,
      min_eq_left (le_min (by linarith [t.property.2]) (by linarith [t.property.2]))]
    linarith
  have hq : transverse t s = 0 := by
    rw [show (s : ℝ) = t / 3 by linarith]
    exact at_left t.property.2
  simp [b,c,radial,ratio_eq,hr,hq]

theorem bc (s t : I) (h : (s : ℝ) * 3 = 1 + (t : ℝ)) :
    b (square s 0) = 1 - (t : ℝ) ∧ c (square s 0) = (t : ℝ) := by
  have hr : rad s 0 = 1 := by
    rw [rad,height,sub_zero,one_mul,
      min_eq_left (by linarith [t.property.2] : 1 ≤ 3 - 3 * (s : ℝ)),
      min_eq_right (by linarith [t.property.1])]
  have hq : transverse 1 s = t := by
    rw [transverse,skew,min_eq_left (by linarith [t.property.2]),max_eq_right
        (by linarith [t.property.1])]
    linarith
  simp [b,c,radial,ratio_eq,hr,hq]

theorem ca (s t : I) (h : (s : ℝ) * 3 = 2 + (t : ℝ)) :
    b (square s 0) = 0 ∧ c (square s 0) = 1 - (t : ℝ) := by
  have hr : rad s 0 = 1 - (t : ℝ) := by
    rw [rad,height,sub_zero,one_mul,
      min_eq_right (by linarith [t.property.1] : 3 - 3 * (s : ℝ) ≤ 1),
      min_eq_right (by linarith [t.property.1])]
    linarith
  have hq : transverse (1 - (t : ℝ)) s = 1 := by
    rw [show (s : ℝ) = 1 - (1 - (t : ℝ)) / 3 by linarith]
    exact at_right (sub_le_self 1 t.property.1)
  simp [b,c,radial,ratio_eq,hr,hq]

private theorem bottom_boundary (s : I) :
    b (square s 0) = 0 ∨ c (square s 0) = 0 ∨ b (square s 0) + c (square s 0) = 1 := by
  rcases le_total ((s : ℝ) * 3) 1 with h|h
  · let t : I := ⟨s * (3 : ℝ),by linarith [s.property.1],h⟩
    exact .inr (.inl (ab s t rfl).2)
  rcases le_total ((s : ℝ) * 3) 2 with k|k
  · let t : I := ⟨(s : ℝ) * 3 - 1,by constructor <;> linarith⟩
    obtain ⟨hb,hc⟩ := bc s t (by dsimp [t]; ring)
    exact .inr (.inr (by rw [hb,hc,sub_add_cancel]))
  · let t : I := ⟨(s : ℝ) * 3 - 2,by constructor <;> linarith [s.property.2]⟩
    exact .inl (ca s t (by dsimp [t]; ring)).1

theorem interior (z : Disk 2) :
    ‖z.val‖ < 1 ↔ 0 < b z ∧ 0 < c z ∧ b z + c z < 1 := by
  constructor
  · intro hz
    have off (h : U z = 0 ∨ U z = 1 ∨ Vt z = 1 ∨ Vt z = 0) : False := by
      have hh := rimSlide_mem (U z) (Vt z) h
      rw [square_uv,mem_sphere,dist_zero_right] at hh
      exact hz.ne hh
    have hs : (U z : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.mpr (fun h => off (.inl h)),
       unitInterval.lt_one_iff_ne_one.mpr (fun h => off (.inr (.inl h)))⟩
    have ht : (Vt z : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.mpr (fun h => off (.inr (.inr (.inr h)))),
       unitInterval.lt_one_iff_ne_one.mpr (fun h => off (.inr (.inr (.inl h))))⟩
    obtain ⟨hr,hu,hq,hq'⟩ := inside hs ht
    exact ⟨mul_pos hr (sub_pos.mpr hq'),mul_pos hr hq,(sum_eq z).trans_lt hu⟩
  · rintro ⟨hb,hc,hs⟩
    apply lt_of_le_of_ne (Attachment.disk_norm_le z)
    intro he
    rcases boundary_square z he with hv|hsides
    · have h := bottom_boundary (U z)
      rw [← hv,square_uv] at h
      exact h.elim hb.ne' (fun h => h.elim hc.ne' hs.ne)
    · have h := (sides (U z) (Vt z) hsides).1
      rw [square_uv] at h
      exact hb.ne' h

theorem inj {z w : Disk 2} (hz : ‖z.val‖ < 1) (hb : b z = b w) (hc : c z = c w) : z = w := by
  obtain ⟨h₁,h₂,_⟩ := (interior z).mp hz
  have hr : radius z = radius w := by rw [← sum_eq,← sum_eq,hb,hc]
  have hp : 0 < radius z := (add_pos h₁ h₂).trans_eq (sum_eq z)
  have he : ratio z = ratio w := by
    change radius z * ratio z = radius w * ratio w at hc
    rw [← hr] at hc
    exact mul_left_cancel₀ hp.ne' hc
  obtain ⟨hu,hv⟩ := recover (s := (U z : ℝ)) (t := (Vt z : ℝ)) (u := (U w : ℝ))
    (v := (Vt w : ℝ)) hp hr he
  exact (square_uv z).symm.trans ((congrArg₂ square (Subtype.ext hu) (Subtype.ext hv)).trans
    (square_uv w))

theorem onto (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
    ∃ z, b z = x ∧ c z = y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · obtain ⟨hb,hc⟩ := sides 0 0 (.inl rfl)
    exact ⟨square 0 0,hb.trans (by linarith),hc.trans (by linarith)⟩
  have hq : y / (x + y) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy h.le,(div_le_one₀ h).mpr (by linarith)⟩
  obtain ⟨s,hs',t,ht,hr,he⟩ := hits h hs hq
  let z := square ⟨s,hs'⟩ ⟨t,ht⟩
  have hr' : radius z = x + y := (radial _ _).trans hr
  have he' : ratio z = y / (x + y) :=
    (ratio_eq ⟨s,hs'⟩ ⟨t,ht⟩).trans ((congrArg (fun r => transverse r s) hr).trans he)
  have hc : c z = y := by
    change radius z * ratio z = y
    rw [hr',he',mul_div_cancel₀ _ h.ne']
  exact ⟨z,by linarith [sum_eq z],hc⟩

end WhiteheadDirect.Triangle
