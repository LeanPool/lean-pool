/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46ScalarSquare
public import LeanPool.C149.C149DRE43AnchorScalar
public import LeanPool.C149.C149.ScalarSupportMax

/-! Wider exact scalar ANGLE support for the later qubit curve.
This module proves scalar support; physical rank bounds are separate.
The tangent is used only at v>d, never at the radical endpoint v=d. -/

@[expose] public section


noncomputable section
namespace C149.QubitLateScalar
open C149.DRE46Scalar

/-- Exact SQ identity; z=d is permitted, v=d is not. -/
theorem source_SQ (v z : ℝ) (hv : d < v)
    (hz : z ∈ Set.Icc d 1) :
    S (C149.DRE46Scalar.slope v) v-S (C149.DRE46Scalar.slope v) z =
      (z-v)^2*(9/((3+v)^2*(3+z))+
        (a-C149.DRE46Scalar.slope v)*d^2/(8*(R v)^2*(tangent v z+R z))) := by
  have hRv := R_pos v hv
  have hv0 : 0<v := by dsimp [d] at hv; linarith
  have hz0 : 0<z := by have := hz.1; dsimp [d] at *; linarith
  have hdv : (3:ℝ)+v ≠ 0 := by positivity
  have hdz : (3:ℝ)+z ≠ 0 := by positivity
  have hmp : 0 < C149.DRE46Scalar.mp v := by
    unfold C149.DRE46Scalar.mp
    have : 0<2*v-d := by dsimp [d] at *; linarith
    positivity
  have hD : 1+C149.DRE46Scalar.mp v ≠ 0 := by positivity
  have stat : C149.DRE46Scalar.slope v =
      9 / (3 + v)^2 + (a - C149.DRE46Scalar.slope v) * C149.DRE46Scalar.mp v := by
    unfold C149.DRE46Scalar.slope
    field_simp [hD]
    ring
  have hw : B v*v-B z*z+9/(3+v)^2*(z-v)=
      9*(z-v)^2/((3+v)^2*(3+z)) := by
    unfold B
    field_simp [hdv,hdz]
    ring
  have hm : mcap v-mcap z+C149.DRE46Scalar.mp v*(z-v)=(tangent v z-R z)/2 := by
    change (v+R v)/2-(z+R z)/2 +
      (1/2+(2*v-d)/(4*R v))*(z-v) =
      (R v+(2*v-d)*(z-v)/(2*R v)-R z)/2
    field_simp [ne_of_gt hRv]
    ring
  have hexp : S (C149.DRE46Scalar.slope v) v-S (C149.DRE46Scalar.slope v) z=
      (B v*v-B z*z+9/(3+v)^2*(z-v))+
      (a-C149.DRE46Scalar.slope v)*(mcap v-mcap z+C149.DRE46Scalar.mp v*(z-v)) := by
    unfold S
    linear_combination (z-v)*stat
  have hsum : tangent v z+R z ≠ 0 := ne_of_gt
    (add_pos_of_pos_of_nonneg (tangent_pos v z hv hz.1) (Real.sqrt_nonneg _))
  rw [hexp,hw,hm,tangent_radical_gap v z hv hz.1]
  field_simp [hdv,hdz,ne_of_gt hRv,hsum]
  ring

/-- Interior signs hold across the whole angle interval, without an
assumption on the desired maximum or comparison with the product branch. -/
theorem interior_slope_signs (v : ℝ) (hv : d < v) :
    0<C149.DRE46Scalar.slope v ∧ 0<a-C149.DRE46Scalar.slope v ∧ C149.DRE46Scalar.slope v<a := by
  have hv0 : 0<v := by dsimp [d] at hv; linarith
  have hRv := R_pos v hv
  have hmp : 0<C149.DRE46Scalar.mp v := by
    unfold C149.DRE46Scalar.mp
    have : 0<2*v-d := by dsimp [d] at *; linarith
    positivity
  have hD : 0<1+C149.DRE46Scalar.mp v := by positivity
  have hden : 0<(3+v)^2 := by positivity
  have hn : 0<a-9/(3+v)^2 := by
    have hh : (9:ℝ)/(3+v)^2<a := by
      apply (div_lt_iff₀ hden).2
      dsimp [a,d] at *
      nlinarith
    linarith
  have heq : a-C149.DRE46Scalar.slope v=(a-9/(3+v)^2)/(1+C149.DRE46Scalar.mp v) := by
    unfold C149.DRE46Scalar.slope
    field_simp [ne_of_gt hD]
    ring
  have ha : 0<a-C149.DRE46Scalar.slope v := by rw [heq]; exact div_pos hn hD
  have hs : 0<C149.DRE46Scalar.slope v := by
    unfold C149.DRE46Scalar.slope
    apply div_pos _ hD
    have : 0<a := by norm_num [a]
    positivity
  exact ⟨hs,ha,by linarith⟩

/-- SQ gives a global maximum on the compact ANGLE interval. It does not
claim the same maximum for the unrestricted product/angle envelope Phi. -/
theorem S_slope_max (v : ℝ) (hv : d < v) :
    ∀ z ∈ Set.Icc d 1, S (C149.DRE46Scalar.slope v) z≤S (C149.DRE46Scalar.slope v) v := by
  intro z hz
  have he := source_SQ v z hv hz
  have hRv := R_pos v hv
  have hLv := tangent_pos v z hv hz.1
  have hRz : 0≤R z := Real.sqrt_nonneg _
  have hv0 : 0<v := by dsimp [d] at hv; linarith
  have hz0 : 0<z := by have := hz.1; dsimp [d] at *; linarith
  have hsign := (interior_slope_signs v hv).2.1.le
  have hp : 0≤(z-v)^2*(9/((3+v)^2*(3+z))+
      (a-C149.DRE46Scalar.slope v)*d^2/(8*(R v)^2*(tangent v z+R z))) := by positivity
  linarith

theorem angleMax_slope_value (v : ℝ) (hv : d < v) (hv1 : v ≤ 1) :
    angleMax (C149.DRE46Scalar.slope v)=S (C149.DRE46Scalar.slope v) v := by
  exact le_antisymm (angleMax_le _ _ (S_slope_max v hv))
    (le_angleMax _ _ ⟨hv.le,hv1⟩)

/-- Definition-level fixed-control correspondence with the generic support. -/
theorem fixed_supportObjective (lam z : ℝ) :
    C149.ScalarSupportMax.supportObjective (4/5) (1/5) (1/2) 1 2 lam z =
      S lam z := by
  rw [C149.ScalarSupportMax.supportObjective_eq_source_formula]
  unfold C149.ScalarSupportMax.bValue C149.ScalarSupportMax.aValue
    C149.OnePlaneScalar.mPlus S B mcap
  by_cases hz : (3:ℝ)+z=0
  · have hzv : z=-3 := by linarith
    subst z
    norm_num [d,a]
  · norm_num [d,a]
    field_simp [hz]
    simp

/-- The source angle maximum and the generic scalar support have exactly
the same value at the fixed controls. -/
theorem fixed_supportMax_eq_angleMax (lam : ℝ) :
    C149.ScalarSupportMax.supportMax (4/5) (1/5) (1/2) 1 2 lam
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) =
      angleMax lam := by
  let w := C149.ScalarSupportMax.maximizer (4/5) (1/5) (1/2) 1 2 lam
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw := C149.ScalarSupportMax.maximizer_mem_interval
      (4/5) (1/5) (1/2) 1 2 lam
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hwI : w ∈ Set.Icc d 1 := by norm_num [d,w] at *; exact hw
  apply le_antisymm
  · change C149.ScalarSupportMax.supportObjective _ _ _ _ _ _ w≤_
    rw [fixed_supportObjective]
    exact le_angleMax lam w hwI
  · apply angleMax_le
    intro z hz
    rw [←fixed_supportObjective lam z]
    apply C149.ScalarSupportMax.objective_le_supportMax
    norm_num [d] at hz ⊢
    exact hz

theorem supportMax_slope_value (v : ℝ) (hv : d < v) (hv1 : v ≤ 1) :
    C149.ScalarSupportMax.supportMax (4/5) (1/5) (1/2) 1 2 (C149.DRE46Scalar.slope v)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) =
      S (C149.DRE46Scalar.slope v) v := by
  rw [fixed_supportMax_eq_angleMax,angleMax_slope_value v hv hv1]

/-- The total angle capacity is strictly increasing on its source interval. -/
theorem C_strictMono : StrictMonoOn C (Set.Ici d) := by
  intro u hu v hv huv
  change d≤u at hu
  change d≤v at hv
  have hu0 : 0≤u := by dsimp [d] at *; linarith
  have hv0 : 0≤v := by linarith
  have hpoly : u*(u-d)≤v*(v-d) := by
    have hh : 0≤(v-u)*(v+u-d) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hR : R u≤R v := Real.sqrt_le_sqrt hpoly
  change u+(u+R u)/2<v+(v+R v)/2
  linarith

/-- Ordering the two exact supporting tangents orders their slopes. -/
theorem slope_antitone (u v : ℝ) (hu : d < u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    C149.DRE46Scalar.slope v≤C149.DRE46Scalar.slope u := by
  rcases huv.eq_or_lt with h | h
  · rw [h]
  have hv : d<v := lt_trans hu h
  have hsu := S_slope_max u hu v ⟨hv.le,hv1⟩
  have hsv := S_slope_max v hv u ⟨hu.le,by linarith⟩
  have hC : 0<C v-C u := sub_pos.mpr (C_strictMono hu.le hv.le h)
  have hprod : 0≤(C149.DRE46Scalar.slope u-C149.DRE46Scalar.slope v)*(C v-C u) := by
    unfold S at hsu hsv
    unfold C
    nlinarith
  by_contra hh
  have hneg : C149.DRE46Scalar.slope u-C149.DRE46Scalar.slope v<0 := by linarith
  have := mul_neg_of_neg_of_pos hneg hC
  linarith

/-- Exact matching of the later-family tangent at the source anchor. -/
theorem slope_z1_eq_anchorSlope :
    C149.DRE46Scalar.slope z1=C149DRE43AnchorScalar.anchorSlope := by
  let r : ℝ := Real.sqrt 41
  have hr : 0<r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r^2=41 := Real.sq_sqrt (by norm_num)
  have hz : z1=C149DRE43AnchorScalar.anchorZ := rfl
  have hR : R z1=(3*r-13)/100 := by
    exact C149DRE43AnchorScalar.sqrt_anchor_angle
  have hRv : 0<R z1 := R_pos z1 (by
    have := z1_bounds.1; dsimp [d]; linarith)
  have hmp : 0<C149.DRE46Scalar.mp z1 := by
    unfold C149.DRE46Scalar.mp
    have : 0<2*z1-d := by have := z1_bounds.1; dsimp [d] at *; linarith
    positivity
  have hD : 0<1+C149.DRE46Scalar.mp z1 := by positivity
  have hfac : (1+C149.DRE46Scalar.mp z1)*((3*r-13)/(4*r))=1 := by
    unfold C149.DRE46Scalar.mp
    rw [hR]
    dsimp [z1,d]
    change (1+(1/2+(2*((71-r)/100)-16/25)/(4*((3*r-13)/100))))*
      ((3*r-13)/(4*r))=1
    have hn : 3*r-13≠0 := by linarith [hRv]
    have hn' : r*3-13≠0 := by linarith [hRv]
    field_simp [ne_of_gt hr,hn,hn']
    field_simp [hn,hn']
    ring
  rw [←C149DRE43AnchorScalar.anchorSlopeFormula_eq]
  unfold C149DRE43AnchorScalar.anchorSlopeFormula
  rw [←hz]
  change C149.DRE46Scalar.slope z1 =
    a+(9/(3+z1)^2-a)*((3*r-13)/(4*r))
  apply (div_eq_iff (ne_of_gt hD)).2
  change 9/(3+z1)^2+a*C149.DRE46Scalar.mp z1 = _
  calc
    _ = a*(1+C149.DRE46Scalar.mp z1)+(9/(3+z1)^2-a)*
        ((1+C149.DRE46Scalar.mp z1)*((3*r-13)/(4*r))) := by rw [hfac]; ring
    _ = _ := by ring

/-- The later slopes retain the exact source completion margin. -/
theorem late_slope_signs (v : ℝ) (hv : z1 ≤ v) (hv1 : v ≤ 1) :
    0<C149.DRE46Scalar.slope v ∧
    C149.DRE46Scalar.slope v≤C149DRE43AnchorScalar.anchorSlope ∧
    C149.DRE46Scalar.slope v<a-C149DRE43AnchorScalar.completionDelta ∧
    0≤a-C149.DRE46Scalar.slope v := by
  have hzd : d<z1 := by have := z1_bounds.1; dsimp [d]; linarith
  have hvd : d<v := lt_of_lt_of_le hzd hv
  have hs := interior_slope_signs v hvd
  have hord := slope_antitone z1 v hzd hv hv1
  rw [slope_z1_eq_anchorSlope] at hord
  have hmargin := C149DRE43AnchorScalar.multiplier_margin
  refine ⟨hs.1,hord,?_,hs.2.1.le⟩
  dsimp [a] at *
  linarith

/-- Source output at the same angle, before physical-profile joins. -/
def Y (z : ℝ) : ℝ := B z*z+a*mcap z

theorem S_eq_output_sub_capacity (lam z : ℝ) :
    S lam z=Y z-lam*C z := by unfold S Y C; ring

theorem fixed_capacity (z : ℝ) :
    C149.ScalarSupportMax.capacity (4/5) (1/5) 1 2 z=C z := by
  unfold C149.ScalarSupportMax.capacity C149.OnePlaneScalar.mPlus C mcap
  norm_num [d]

theorem fixed_outputValue (z : ℝ) :
    C149.ScalarSupportMax.outputValue (4/5) (1/5) (1/2) 1 2 z=Y z := by
  have h := fixed_supportObjective 0 z
  simpa [C149.ScalarSupportMax.supportObjective,S,Y] using h

theorem C_eq_fixedC (z : ℝ) : C z=C149DRE43AnchorScalar.fixedC z := by
  unfold C mcap C149DRE43AnchorScalar.fixedC
  dsimp [d]
  ring

theorem C_at_anchor : C z1=1 := by
  rw [C_eq_fixedC]
  exact C149DRE43AnchorScalar.capacity_at_anchor

theorem C_at_one : C 1=(9/5:ℝ) := by
  rw [C_eq_fixedC]
  exact C149DRE43AnchorScalar.capacity_at_one

theorem Y_at_one : Y 1=(27/20:ℝ) := by
  norm_num [Y,B,mcap,d,a]

theorem slope_at_one : C149.DRE46Scalar.slope 1=(327/496:ℝ) := by
  norm_num [C149.DRE46Scalar.slope,C149.DRE46Scalar.mp,R,d,a]

theorem angle_support_at_one :
    angleMax (C149.DRE46Scalar.slope 1)=(81/496:ℝ) := by
  rw [angleMax_slope_value 1 (by norm_num [d]) (by norm_num),
    S_eq_output_sub_capacity,Y_at_one,C_at_one,slope_at_one]
  norm_num

/-- The angle support remains distinct from the unrestricted rank envelope.
At the last regular angle the product term already strictly exceeds it. -/
theorem angle_support_lt_Phi_at_one :
    angleMax (C149.DRE46Scalar.slope 1)<Phi (C149.DRE46Scalar.slope 1) := by
  have h := two_h_le_Phi (C149.DRE46Scalar.slope 1)
  rw [angle_support_at_one]
  rw [slope_at_one] at h ⊢
  dsimp [a] at h
  linarith

theorem continuous_C : Continuous C := by
  unfold C mcap
  fun_prop

/-- Every later input through 9/5 has an actual source angle; no inverse or
surjectivity hypothesis is assumed. -/
theorem exists_late_angle (xi : ℝ) (hxi : xi ∈ Set.Icc (1 : ℝ) (9 / 5)) :
    ∃ v∈Set.Icc z1 1, C v=xi := by
  have hz1 : z1≤1 := by linarith [z1_bounds.2]
  have h := intermediate_value_Icc hz1 continuous_C.continuousOn
  have hxi' : xi∈Set.Icc (C z1) (C 1) := by
    rw [C_at_anchor,C_at_one]
    exact hxi
  exact h hxi'

/-- Rank zero can be compared separately against the angle output. -/
theorem product_at_capacity_le_Y (v : ℝ) (hv : v ∈ Set.Icc d 1) :
    a*C v≤Y v := by
  have hv0 : 0≤v := by have := hv.1; dsimp [d] at *; linarith
  have hb := a_le_B v hv
  have he : Y v-a*C v=(B v-a)*v := by unfold Y C; ring
  have hp := mul_nonneg (sub_nonneg.mpr hb) hv0
  linarith

/-- The scalar support bound closes exactly at the source capacity. -/
theorem support_at_capacity (v : ℝ) (hv : d < v) (hv1 : v ≤ 1) :
    C149.DRE46Scalar.slope v*C v+
      C149.ScalarSupportMax.supportMax (4/5) (1/5) (1/2) 1 2
        (C149.DRE46Scalar.slope v)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)=Y v := by
  rw [supportMax_slope_value v hv hv1,S_eq_output_sub_capacity]
  ring

/-- The zero-multiplier angle support is the terminal output. -/
theorem angleMax_zero : angleMax 0=(27/20:ℝ) := by
  have hm : ∀ z∈Set.Icc d 1, S 0 z≤S 0 1 := by
    intro z hz
    have hz0 : 0≤z := by have := hz.1; dsimp [d] at *; linarith
    have hden : 0<3+z := by linarith
    have hB : B z*z≤B 1*1 := by
      unfold B
      norm_num
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).2
      nlinarith [hz.2]
    have hmcap : mcap z ≤ mcap 1 := by
      have hpoly : z*(z-d)≤1*(1-d) := by
        have hp := mul_nonneg (show 0≤1-z by linarith [hz.2])
          (show 0≤1+z-d by have := hz.1; linarith)
        nlinarith
      have hR := Real.sqrt_le_sqrt hpoly
      unfold mcap
      exact div_le_div_of_nonneg_right (add_le_add hz.2 hR) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hmcap (show 0≤a by norm_num [a])
    simp only [S,sub_zero]
    linarith
  have he : S 0 1=(27/20:ℝ) := by
    rw [S_eq_output_sub_capacity,Y_at_one]
    ring
  apply le_antisymm
  · rw [←he]
    exact angleMax_le _ _ hm
  · rw [←he]
    exact le_angleMax 0 1 ⟨by norm_num [d],le_rfl⟩

theorem supportMax_zero :
    C149.ScalarSupportMax.supportMax (4/5) (1/5) (1/2) 1 2 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) =
      (27/20:ℝ) := by rw [fixed_supportMax_eq_angleMax,angleMax_zero]

theorem Phi_zero : Phi 0=(3/2:ℝ) := by
  unfold Phi
  rw [angleMax_zero]
  norm_num [a]


end C149.QubitLateScalar
