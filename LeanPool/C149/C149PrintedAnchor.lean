/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRepeatedAllocationClassical
public import LeanPool.C149.C149GeneralAllocationShape
public import LeanPool.C149.C149GeneralQubitConcavity
public import LeanPool.C149.C149GeneralQubitSmoothness
public import LeanPool.C149.C149GeneralRepeatedEarlyUpper
public import LeanPool.C149.C149GeneralQubitProfileLower

/-!
The printed anchor parameter conditions, profile comparison and allocation geometry.
-/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open C149.GeneralAllocationScalar C149.GeneralAllocationRankUpper
open C149.GeneralAllocationShape C149.GeneralAllocationQuantization
variable (P : C149.GeneralQubitScalar.Params)

/-- Exactly the strict printed parameter regime and the six printed anchor
inequalities. No optimizer, support, concavity or derivative regularity is a field. -/
structure PrintedAnchor (ya : ℝ) : Prop where
  spectrum : P.q < P.p
  noise : 0 < P.c
  exponents : P.alpha < P.beta
  lower : P.Cap P.zs < ya
  upper : ya < P.contactInput spectrum noise exponents
  midpoint : (P.beta+ya)/2 < P.Cap 1
  slope_pos : 0 < deriv P.H ya
  slope_margin : deriv P.H ya < sourceMargin P.p P.q P.c
  gap : 0 < C149DRE43AnchorRounding.roundingGap P.H P.a P.beta ya

lemma H_ge_product (y : ℝ) (hy : y ≤ P.beta) : P.a*y ≤ P.H y := by
  simpa only [H,min_eq_left hy] using (le_max_left (P.a*min y P.beta)
    (C149.DRE44.QubitPhysicalProfileLower.angleMaximum P.p P.q P.c P.alpha P.beta y))

lemma profile_eq_H (y : ℝ) (hy : 0 ≤ y) :
    C149.GeneralRateProfile.profile (C149.DRE44OnePlane.tau P.p P.q)
      P.c P.alpha P.beta y=P.H y :=
  C149.GeneralQubitProfileLower.profile_eq_literalH P.p P.q P.c P.alpha P.beta y
    P.hp P.hq P.hqp P.hpq P.hc P.hc1 P.ha P.hab hy

lemma printedAnchor_geometry {ya : ℝ} (h : P.PrintedAnchor ya) :
    AnchorGeometry P.H P.S P.a P.beta ya (P.Cap 1) (sourceMargin P.p P.q P.c)
      (deriv P.H ya) := by
  have hya0 : 0 ≤ ya := (P.Cap_pos P.zs P.zs_mem.1).le.trans h.lower.le
  have hya : ya ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1) :=
    ⟨h.lower,h.upper.trans (P.contactInput_mem h.spectrum h.noise h.exponents).2⟩
  refine ⟨P.a_pos.le,hya0,h.upper.trans (P.contactInput_lt_beta h.spectrum h.noise h.exponents),
    ⟨h.slope_pos.le,h.slope_margin.le⟩,?_,?_,h.gap,P.S_deriv_H h.noise ya hya,?_,P.S_zero⟩
  · apply (P.concaveOn_H_left h.noise).subset
    · intro y hy
      exact ⟨hya0.trans hy.1,hy.2.trans h.midpoint.le⟩
    · exact convex_Icc _ _
  · intro y hy
    exact P.H_tangent_restricted h.noise ya y hya (hy.2.trans h.midpoint.le)
  · intro y hyy hys
    have hy : y ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1) := ⟨h.lower.trans_le hyy,hys⟩
    obtain ⟨z,hz,he⟩ := P.exists_late_angle y hy
    have hs := P.slope_bounds h.noise z hz.1
    have hd : 0 ≤ deriv P.H y := by rw [←he,P.deriv_H_capacity z hz.1 hz.2]; exact hs.1.le
    exact ⟨deriv P.H y,hd,((P.deriv_H_strictAnti h.noise).antitoneOn hya hy hyy).trans
      h.slope_margin.le,P.S_deriv_H h.noise y hy⟩

lemma actual_fractionShape (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta) :
    FractionShape P.H P.a P.beta (P.contactInput hqp hc hab) := by
  exact fractionShape_of_concave P.H P.a P.beta (P.Cap 1) (P.contactInput hqp hc hab)
    (deriv P.H (P.contactInput hqp hc hab)) (P.contactInput_pos hqp hc hab)
    (P.contactInput_mem hqp hc hab).2 (P.Cap_one_lt_beta hab) (P.concaveOn_H_left hc)
    (P.differentiableAt_H_late _ (P.contactInput_mem hqp hc hab)).hasDerivAt
    (P.contact_tangent hqp hc hab) (fun y _ hy => P.H_ge_product y hy)
    (fun y hy hyb => P.H_product y ⟨hy,hyb⟩)

end C149.GeneralQubitScalar.Params
