/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FixedAnchorSupport

/-! C149/C003-B DRE44: concavity of the literal fixed-control H on [1,3/2].
The joint Jensen proof interpolates attained angles in the closed angle interval.
It does not assume a branch formula, contact slope, optimizer location, physical
profile equality, or concavity outside the specified input interval. -/

@[expose] public section


noncomputable section

namespace C149.DRE44.LiteralAnchorConcavity
open C149.DRE44.FixedAnchorSupport C149DRE43AnchorScalar
open C149.DRE44.QubitFaithfulExactLower C149.DRE44.QubitPhysicalProfileLower

private def rad (z : ℝ) : ℝ := Real.sqrt (z*(z-(16/25:ℝ)))
private def m (z : ℝ) : ℝ := (z+rad z)/2
private def w (z : ℝ) : ℝ := 3*z/(3+z)
private def G (z x : ℝ) : ℝ := w z+(3/4:ℝ)*min (x-z) (m z)

private theorem interpolate_mem {l u v1 v2 s t : ℝ}
    (hv1 : v1 ∈ Set.Icc l u) (hv2 : v2 ∈ Set.Icc l u)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s*v1+t*v2 ∈ Set.Icc l u := by
  have hh := (convex_Icc l u) hv1 hv2 hs ht hst
  simpa only [smul_eq_mul] using hh

private theorem rad_square (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    (rad z)^2=z*(z-(16/25:ℝ)) := by
  apply Real.sq_sqrt
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hz)

/-- Closed-interval radical Jensen, with all signs checked before squaring.
In particular no division by the radical occurs at z=16/25. -/
private theorem rad_jensen (z1 z2 s t : ℝ)
    (hz1 : z1 ∈ Set.Icc (16 / 25 : ℝ) 1) (hz2 : z2 ∈ Set.Icc (16 / 25 : ℝ) 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s*rad z1+t*rad z2 ≤ rad (s*z1+t*z2) := by
  let v := s*z1+t*z2
  let Q := z1*(z2-(16/25:ℝ))+z2*(z1-(16/25:ℝ))
  have hv := interpolate_mem hz1 hz2 hs ht hst
  have hr1 := rad_square z1 hz1.1
  have hr2 := rad_square z2 hz2.1
  have hrv := rad_square v hv.1
  have hr10 : 0 ≤ rad z1 := Real.sqrt_nonneg _
  have hr20 : 0 ≤ rad z2 := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := by
    exact add_nonneg
      (mul_nonneg (by linarith [hz1.1]) (sub_nonneg.mpr hz2.1))
      (mul_nonneg (by linarith [hz2.1]) (sub_nonneg.mpr hz1.1))
  have hQid : Q^2-(2*rad z1*rad z2)^2=(16/25:ℝ)^2*(z1-z2)^2 := by
    calc
      _ = (16/25:ℝ)^2*(z1-z2)^2+
          4*(z1*(z1-(16/25:ℝ))*z2*(z2-(16/25:ℝ))-(rad z1)^2*(rad z2)^2) := by
        dsimp [Q]
        ring
      _ = _ := by rw [hr1,hr2]; ring
  have hQ : 2*rad z1*rad z2 ≤ Q := by
    apply (sq_le_sq₀ (by positivity) hQ0).mp
    nlinarith only [hQid,sq_nonneg (z1-z2)]
  have hts : t=1-s := by linarith only [hst]
  have hid : (rad v)^2-(s*rad z1+t*rad z2)^2=
      s*t*(Q-2*rad z1*rad z2) := by
    calc
      _ = s^2*(z1*(z1-(16/25:ℝ))-(rad z1)^2)+
          t^2*(z2*(z2-(16/25:ℝ))-(rad z2)^2)+
          s*t*(Q-2*rad z1*rad z2) := by
        rw [hrv]
        dsimp [v,Q]
        rw [hts]
        ring
      _ = _ := by rw [hr1,hr2]; ring
  have hrhs : 0 ≤ s*t*(Q-2*rad z1*rad z2) :=
    mul_nonneg (mul_nonneg hs ht) (sub_nonneg.mpr hQ)
  have hsquare : (s*rad z1+t*rad z2)^2 ≤ (rad v)^2 := by
    linarith only [hid,hrhs]
  exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsquare

private theorem m_jensen (z1 z2 s t : ℝ)
    (hz1 : z1 ∈ Set.Icc (16 / 25 : ℝ) 1) (hz2 : z2 ∈ Set.Icc (16 / 25 : ℝ) 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s*m z1+t*m z2 ≤ m (s*z1+t*z2) := by
  have hh := rad_jensen z1 z2 s t hz1 hz2 hs ht hst
  dsimp [m]
  linarith only [hh]

/-- Exact positive rational Jensen remainder on the closed angle interval. -/
private theorem w_jensen (z1 z2 s t : ℝ)
    (hz1 : z1 ∈ Set.Icc (16 / 25 : ℝ) 1) (hz2 : z2 ∈ Set.Icc (16 / 25 : ℝ) 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s*w z1+t*w z2 ≤ w (s*z1+t*z2) := by
  have hv := interpolate_mem hz1 hz2 hs ht hst
  have hd1 : 0<3+z1 := by linarith [hz1.1]
  have hd2 : 0<3+z2 := by linarith [hz2.1]
  have hdv : 0<3+(s*z1+t*z2) := by linarith [hv.1]
  have hts : t=1-s := by linarith only [hst]
  have hid : w (s*z1+t*z2)-s*w z1-t*w z2=
      9*s*t*(z1-z2)^2/((3+z1)*(3+z2)*(3+(s*z1+t*z2))) := by
    dsimp [w]
    field_simp [ne_of_gt hd1,ne_of_gt hd2,ne_of_gt hdv]
    rw [hts]
    ring
  have hrem : 0 ≤ 9*s*t*(z1-z2)^2/((3+z1)*(3+z2)*(3+(s*z1+t*z2))) := by
    positivity
  linarith only [hid,hrem]

/-- Joint Jensen for the simplified actual fixed-angle value. -/
private theorem G_joint_jensen (x1 x2 z1 z2 s t : ℝ)
    (hz1 : z1 ∈ Set.Icc (16 / 25 : ℝ) 1) (hz2 : z2 ∈ Set.Icc (16 / 25 : ℝ) 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s*G z1 x1+t*G z2 x2 ≤ G (s*z1+t*z2) (s*x1+t*x2) := by
  let u := s*min (x1-z1) (m z1)+t*min (x2-z2) (m z2)
  have hu1 : u ≤ (s*x1+t*x2)-(s*z1+t*z2) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (x1-z1) (m z1)) hs
    have h2 := mul_le_mul_of_nonneg_left (min_le_left (x2-z2) (m z2)) ht
    dsimp [u]
    linarith only [h1,h2]
  have hu2 : u ≤ m (s*z1+t*z2) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (x1-z1) (m z1)) hs
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (x2-z2) (m z2)) ht
    exact (add_le_add h1 h2).trans (m_jensen z1 z2 s t hz1 hz2 hs ht hst)
  have hum := mul_le_mul_of_nonneg_left (le_min hu1 hu2) (by norm_num : (0:ℝ) ≤ 3/4)
  have hw := w_jensen z1 z2 s t hz1 hz2 hs ht hst
  dsimp [G,u] at *
  linarith only [hum,hw]

/-- On the requested rectangle every x is at least every allowed z. -/
private theorem fixedZ_eq_G (z x : ℝ)
    (hz : z ∈ Set.Icc (16 / 25 : ℝ) 1) (hx : x ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x=G z x := by
  have hzx : z ≤ x := hz.2.trans hx.1
  have hm : C149.OnePlaneScalar.mPlus (4/5) (1/5) z=m z := by
    norm_num [C149.OnePlaneScalar.mPlus,m,rad]
  have hB : C149.DRE43LocalPhysicalObjective.bValue (1/2) z=3/(3+z) := by
    have hd : 3+z≠0 := by linarith [hz.1]
    dsimp [C149.DRE43LocalPhysicalObjective.bValue]
    norm_num
    field_simp [hd]
  unfold fixedZValue
  rw [hB,hm]
  norm_num only [one_mul,sub_self,sub_zero,show (2:ℝ)-1=1 by norm_num,
    show (1:ℝ)-(1/2)^2=3/4 by norm_num]
  rw [min_eq_right hzx,max_eq_left (sub_nonneg.mpr hzx)]
  dsimp [G,w]
  ring

private theorem fixedZ_le_angleMaximum (z x : ℝ)
    (hz : z ∈ Set.Icc (16 / 25 : ℝ) 1) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x ≤ angleMaximum (4/5) (1/5) (1/2) 1 2 x := by
  have hb : BddAbove ((fun z => fixedZValue (4/5) (1/5) (1/2) 1 2 z x) ''
      Set.Icc (4*(4/5:ℝ)*(1/5)) 1) := by
    refine ⟨anchorValue+anchorSlope*(x-1),?_⟩
    rintro y ⟨v,hv,rfl⟩
    norm_num at hv
    exact fixedZ_global_support v x hv
  have hz' : z ∈ Set.Icc (4*(4/5:ℝ)*(1/5)) 1 := by norm_num; exact hz
  exact le_csSup hb ⟨z,hz',rfl⟩

/-- The actual allowed z=1 angle absorbs the separate product branch locally. -/
private theorem H_eq_angleMaximum (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    H x=angleMaximum (4/5) (1/5) (1/2) 1 2 x := by
  have hz : (1:ℝ) ∈ Set.Icc (16/25:ℝ) 1 := by norm_num
  have hr : rad 1=(3/5:ℝ) := by
    change Real.sqrt (1*(1-(16/25:ℝ)))=3/5
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have hval : G 1 x=(3/4:ℝ)*x := by
    have hm : m 1=(4/5:ℝ) := by dsimp [m]; rw [hr]; norm_num
    have hxm : x-1 ≤ m 1 := by rw [hm]; linarith [hx.2]
    rw [G,min_eq_left hxm]
    norm_num [w]
    ring
  have hh := fixedZ_le_angleMaximum 1 x hz
  rw [fixedZ_eq_G 1 x hz hx,hval] at hh
  unfold H
  rw [min_eq_left (by linarith [hx.2] : x ≤ (2:ℝ)),max_eq_right hh]

/-- Concavity of literal DRE39 (39.1) H at the accepted fixed controls on exactly
[1,3/2]. The proof interpolates actual attained angles, rather than assuming a
closed form or using the invalid rule that an arbitrary sup of concave functions
is concave. -/
theorem literal_H_concave_anchor_midpoint :
    ConcaveOn ℝ (Set.Icc (1:ℝ) (3/2)) H := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x1 hx1 x2 hx2 s t hs ht hst
  obtain ⟨z1,hz1,he1⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 x1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z2,hz2,he2⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 x2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hz1 hz2
  have hxv := interpolate_mem hx1 hx2 hs ht hst
  have hzv := interpolate_mem hz1 hz2 hs ht hst
  have hj := G_joint_jensen x1 x2 z1 z2 s t hz1 hz2 hs ht hst
  have hupper := fixedZ_le_angleMaximum (s*z1+t*z2) (s*x1+t*x2) hzv
  rw [fixedZ_eq_G _ _ hzv hxv] at hupper
  rw [fixedZ_eq_G _ _ hz1 hx1,←H_eq_angleMaximum x1 hx1] at he1
  rw [fixedZ_eq_G _ _ hz2 hx2,←H_eq_angleMaximum x2 hx2] at he2
  change s*H x1+t*H x2 ≤ H (s*x1+t*x2)
  rw [H_eq_angleMaximum _ hxv,←he1,←he2]
  exact hj.trans hupper

/-- Direct discharge of the accepted concavity/tangent rounding interface.
This is a literal scalar rank exclusion; physical equality and the all-input
allocation theorem remain separate. -/
theorem literal_under_anchor_exclusion {N j : ℕ} (xi : ℝ)
    (hN : 0 < N) (hj : 1 ≤ j) (hjN : j ≤ N)
    (hxi : 1 ≤ xi) (hxib : xi < 2)
    (hunder : C149DRE43AnchorRounding.activeInput N j 2 xi < 1) :
    let k := C149DRE43AnchorRounding.roundedRank N 2 1 xi
    2 ≤ k ∧ k ≤ N ∧ j<k ∧
      C149DRE43AnchorRounding.activeInput N k 2 xi ∈ Set.Icc (1:ℝ) (3/2) ∧
      0 ≤ C149DRE43AnchorRounding.activeInput N k 2 xi ∧
      C149DRE43AnchorRounding.roundingGap H (3/4) 2 1/(N:ℝ) ≤
        C149DRE43AnchorRounding.rankValue H N k (3/4) 2 xi-
          C149DRE43AnchorRounding.anchorUpper H N j (3/4) 2 1 anchorSlope xi ∧
      0<C149DRE43AnchorRounding.roundingGap H (3/4) 2 1/(N:ℝ) := by
  have hc : ConcaveOn ℝ (Set.Icc (1:ℝ) ((2+1)/2)) H := by
    convert literal_H_concave_anchor_midpoint using 1; norm_num
  have hg : 0<C149DRE43AnchorRounding.roundingGap H (3/4) 2 1 := by
    linarith [literal_rounding_gap]
  have hh := C149DRE43AnchorRounding.under_anchor_exclusion_of_concave
    H (3/4) 2 1 anchorSlope xi hN hj hjN (by norm_num) (by norm_num) hxi hxib hc
    (by
      intro y hy
      apply literal_tangent_on_anchor_midpoint y
      convert hy using 1
      norm_num) hg hunder
  norm_num at hh
  exact hh

end C149.DRE44.LiteralAnchorConcavity
