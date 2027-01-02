/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Shield.Return

/-! # Spin and its inverse -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

/-- The internal map `L ⟶ᵢ fixed ℤ` sending `i` to `-t.k i`. -/
@[internal] abbrev negative : z.L ⟶ᵢ fixed ℤ := ★[k := t.k](fun i => -k i)
/-- The spin `z.spin t.f t.label t.negative`, with the negated exponents. -/
abbrev back := z.spin t.f t.label t.negative

/-- The endomorphism `z.brY s t.p .sep .sep t.spin` of `t.sep s`. -/
abbrev gw (s) : (t.sep s).End := z.brY s t.p .sep .sep t.spin
/-- The endomorphism `z.brY s t.p .sep .sep t.back` of `t.sep s`. -/
abbrev hw (s) : (t.sep s).End := z.brY s t.p .sep .sep t.back

@[legal] lemma legal_hw : Legal t.hw := by unfold hw; legal

variable [Pages z]

-- Cf. Torque.Probe.Correct
open scoped Classical in
lemma flies_spin (s k) :
    z.FliesB s t.p .sep .sep (z.spin t.f t.label k) := by
  apply z.flies_sep _ le_rfl _ le_rfl
  · rw [z.okLocal_atPrime]
    have h := t.tensor
    standardize with h
    intro σ v i j
    beta_reduce
    rw [Matrix.diagonal_apply]
    split
    · rw [map_zpow₀, norm_zpow, (h _).2, one_zpow]
    · simp
  · exact le_rfl

section
variable {s : Slot} (hs : z.Live s)
include hs

open scoped Classical in
lemma hw_gw : (t.hw s).comp (t.gw s) = Hom.id _ := by
  unfold hw gw Plates.brY spin back
  rw [← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies_spin ..),
    ← z.fly_one hs t.has z.valid_sep]
  congr 1
  have h := t.tensor
  have fin := z.finite
  standardize with h fin
  let := @Fintype.ofFinite _ fin
  funext v σ
  simp only [Pi.mul_apply, Pi.one_apply, Matrix.diagonal_mul_diagonal, zpow_neg]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split
  · apply inv_mul_cancel₀
    refine zpow_ne_zero _ (fun e => ?_)
    apply one_ne_zero (α := ℝ)
    rw [← (h _).2 σ v, e, map_zero, norm_zero]
  · rfl

open scoped Classical in
lemma hw_bij : (t.hw s).Bijective :=
  Hom.Bijective.of_comp_outer (g := t.gw s)
    (by rw [t.hw_gw hs]; exact (1 : (t.sep s).Aut).bijective)

open scoped Classical in
lemma gw_bij : (t.gw s).Bijective :=
  Hom.Bijective.of_comp_inner (f := t.hw s)
    (by rw [t.hw_gw hs]; exact (1 : (t.sep s).Aut).bijective)

open scoped Classical in
lemma hw_proj (c) : (t.hw s).comp (t.proj s .sep c) = (t.proj s .sep c).comp (t.hw s) := by
  unfold proj lane vv Plates.verY hw Plates.brY back
  rw [← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies ..),
    ← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies ..) (t.flies_spin ..)]
  congr 1
  have fin := z.finite
  standardize with fin
  let := @Fintype.ofFinite _ fin
  funext v σ
  ext i j
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
  beta_reduce
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.diagonal_apply]
  split
  · rename_i h; subst j; exact mul_comm ..
  · simp

end

open scoped Classical in
/-- Walk twisted before clearing. -/
abbrev tilt (s) := (t.R s).comp ((t.hw s).comp (t.change s))
open scoped Classical in
omit [Pages z] in
@[legal] lemma legal_tilt : Legal t.tilt := by unfold tilt; legal

open scoped Classical in
lemma trim_tilt (i) :
    (t.trim i).comp (t.tilt t.s) = (t.tilt (t.cut i)).comp (t.trim i) := by
  have res := t.cut_le i
  unfold trim tilt R hw Plates.brY change Plates.changeY back
  rw [← Hom.comp_assoc, z.resY_fly t.live res t.has z.valid_sep z.valid_canon (t.flies_R le_rfl),
    Hom.comp_assoc, ← Hom.comp_assoc (z.resY ..),
    z.resY_fly t.live res t.has z.valid_sep z.valid_sep (t.flies_spin ..), Hom.comp_assoc,
    z.resY_fly t.live res t.has z.valid_canon z.valid_sep (t.flies_change ..)]
  simp only [Hom.comp_assoc]

variable {s : Slot} (h : s ≤ t.s)
include h

open scoped Classical in
lemma tilt_proj (c) :
    (t.tilt s).comp (t.proj s .canon c) = (t.proj s .canon c).comp (t.tilt s) := by
  rw [tilt, Hom.comp_assoc, Hom.comp_assoc, t.change_lane h,
    ← Hom.comp_assoc (t.hw _), t.hw_proj (t.live.mono h), Hom.comp_assoc,
    ← Hom.comp_assoc, t.R_lane h, Hom.comp_assoc]

open scoped Classical in
lemma tilt_proj_rank (c) :
    ((t.proj s .canon c).comp (t.walk s)).rank ≤
      ((t.proj s .canon c).comp (t.tilt s)).rank := by
  rw [← t.R_change h, tilt, ← Hom.comp_assoc, ← Hom.comp_assoc (t.proj ..) (t.R s),
      ← t.R_lane h]
  simp only [Hom.rank, Hom.range, Hom.image_comp]
  let M := t.proj s .sep c
  let V := M.image (t.change s).range
  let U := M.image ((t.hw s).image (t.change s).range)
  have e : U.dim = V.dim := by
    rw [← (t.hw_bij (t.live.mono h)).1.dim_image V]
    unfold U V M
    rw [← Hom.image_comp, ← Hom.image_comp, t.hw_proj (t.live.mono h)]
  have k : U ⊓ (t.R s).ker ≤ V ⊓ (t.R s).ker := by
    refine le_inf ?_ inf_le_right
    rw [Obj.Sub.le_iff]
    intro x hx
    obtain ⟨u,r⟩ := Obj.Sub.mem_inf.mp hx
    refine Hom.mem_image.mpr ⟨x,t.late_range h (t.R_ker h r),?_⟩
    obtain ⟨y,_,rfl⟩ := Hom.mem_image.mp u
    rw [← Hom.comp_apply, t.proj_idem (t.live.mono h) z.valid_sep]
  change ((t.R s).image V).dim ≤ ((t.R s).image U).dim
  linarith only [e, Obj.Sub.dim_mono k, (t.R s).dim_inf_ker_add_image U,
    (t.R s).dim_inf_ker_add_image V]

end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
