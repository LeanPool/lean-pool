/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitContactGeometry

/-! Late-branch supergradients support every preceding literal-H branch. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)
lemma G_support (lambda z x : ℝ) (hl0 : 0 ≤ lambda) (hla : lambda ≤ P.a)
    (hz : z ∈ Set.Icc P.d 1) : P.G z x≤lambda*x+P.obj lambda z := by
  rcases le_total x (P.Cap z) with h | h
  · have hg := P.G_le_line z x hz
    have he := P.Y_eq z
    have hm := mul_nonneg (sub_nonneg.mpr hla) (sub_nonneg.mpr h)
    dsimp only [obj]
    nlinarith
  · have hg := P.G_le_Y z x hz
    have hm := mul_nonneg hl0 (sub_nonneg.mpr h)
    dsimp only [obj]
    nlinarith
lemma obj_slope_max (hc : 0 < P.c) (z u : ℝ) (hz : P.zs < z)
    (hz1 : z ≤ 1) (hu : u ∈ Set.Icc P.d 1) :
    P.obj (P.slope z) u≤P.obj (P.slope z) z := by
  by_cases he : u=z
  · rw [he]
  · exact (P.obj_slope_strict_max hc z u hz hz1 hu he).le
lemma H_tangent_restricted_capacity (hc : 0 < P.c) (z x : ℝ) (hz : P.zs < z)
    (hz1 : z < 1) (hx : x ≤ P.Cap 1) :
    P.H x≤P.H (P.Cap z)+P.slope z*(x-P.Cap z) := by
  have hs := P.slope_bounds hc z hz
  have hzI : z∈Set.Icc P.zs 1 := ⟨hz.le,hz1.le⟩
  have hHY : P.H (P.Cap z)=P.Y z := by rw [P.H_curved_at_capacity z hzI,P.Y_eq]
  rw [hHY]
  apply P.H_le
  · have hprod := mul_le_mul_of_nonneg_left (min_le_left x P.beta) P.a_pos.le
    have hobj := P.obj_slope_max hc z 1 hz hz1.le ⟨P.d_le_one,le_rfl⟩
    have hmono := mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hx)
    dsimp only [obj] at hobj
    rw [P.Y_one] at hobj
    nlinarith
  · intro u hu
    have hg := P.G_support (P.slope z) u x hs.1.le hs.2.le hu
    have ho := P.obj_slope_max hc z u hz hz1.le hu
    dsimp only [obj] at hg ho
    nlinarith
lemma H_tangent_restricted (hc : 0 < P.c) (y x : ℝ)
    (hy : y ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) (hx : x ≤ P.Cap 1) :
    P.H x≤P.H y+deriv P.H y*(x-y) := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle y hy
  rw [←he,P.deriv_H_capacity z hz.1 hz.2]
  exact P.H_tangent_restricted_capacity hc z x hz.1 hz.2 hx

end C149.GeneralQubitScalar.Params
