/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PrintedAnchor

/-!
The scalar profile and its contact line, including strictness away from contact.
-/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open C149.GeneralAllocationTaylor C149.GeneralAllocationAdjacent
variable (P : C149.GeneralQubitScalar.Params)

lemma strict_H_contactLine (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (y : ℝ) (hyb : y < P.beta) (hne : y ≠ P.contactInput hqp hc hab) :
    P.H y < contactLine P.H P.a P.beta (P.contactInput hqp hc hab) y := by
  let z := P.contactAngle hqp hc hab
  have hz := P.contactAngle_mem hqp hc hab
  have hs := P.contactSlope_bounds hqp hc hab
  have hd := P.deriv_H_contact hqp hc hab
  have ht := P.contact_tangent hqp hc hab
  have hY : P.H (P.contactInput hqp hc hab)=P.Y z := by
    rw [contactInput,P.H_curved_at_capacity _ ⟨hz.1.le,hz.2.le⟩,P.Y_eq]
  have he : contactLine P.H P.a P.beta (P.contactInput hqp hc hab) y=
      P.H (P.contactInput hqp hc hab)+P.slope z*(y-P.Cap z) := by
    dsimp only [contactLine]
    rw [hd] at *
    change P.a*P.beta-P.slope z*(P.beta-y)=_
    change P.H (P.contactInput hqp hc hab)+(P.beta-P.Cap z)*P.slope z=P.a*P.beta at ht
    linarith
  rw [he]
  apply max_lt
  · have hm := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hyb)
    rw [min_eq_left hyb.le]
    rw [hd] at ht
    change P.H (P.contactInput hqp hc hab)+(P.beta-P.Cap z)*P.slope z=P.a*P.beta at ht
    change 0<(P.a-P.slope z)*(P.beta-y) at hm
    nlinarith
  · obtain ⟨u,hu,huval⟩ := C149.DRE44.QubitPhysicalProfileLower.exists_angleMaximum
      P.p P.q P.c P.alpha P.beta y P.hp P.hq P.hpq P.hc P.hc1
    rw [←huval]
    change P.G u y<_
    by_cases huz : u=z
    · rw [huz]
      rcases lt_or_gt_of_ne hne with hy | hy
      · have hg := P.G_le_line z y ⟨P.zs_mem.1.trans hz.1.le,hz.2.le⟩
        have hye := P.Y_eq z
        have hm := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hy)
        change 0<(P.a-P.slope z)*(P.Cap z-y) at hm
        rw [hY]
        nlinarith
      · have hg := P.G_le_Y z y ⟨P.zs_mem.1.trans hz.1.le,hz.2.le⟩
        have hm := mul_pos hs.1 (sub_pos.mpr hy)
        change 0<P.slope z*(y-P.Cap z) at hm
        rw [hY]
        linarith
    · have hg := P.G_support (P.slope z) u y hs.1.le hs.2.le hu
      have ho := P.obj_slope_strict_max hc z u hz.1 hz.2.le hu huz
      dsimp only [obj] at hg ho
      rw [hY]
      linarith

lemma H_contactLine_contact (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta) :
    P.H (P.contactInput hqp hc hab)=
      contactLine P.H P.a P.beta (P.contactInput hqp hc hab) (P.contactInput hqp hc hab) := by
  have ht := P.contact_tangent hqp hc hab
  unfold contactLine
  linarith

lemma H_le_contactLine (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (y : ℝ) (hyb : y < P.beta) :
    P.H y≤contactLine P.H P.a P.beta (P.contactInput hqp hc hab) y := by
  by_cases he : y=P.contactInput hqp hc hab
  · rw [he,P.H_contactLine_contact hqp hc hab]
  · exact (P.strict_H_contactLine hqp hc hab y hyb he).le

end C149.GeneralQubitScalar.Params
