/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40EarlyBScalarLower
public import LeanPool.C149.C149LiteralHPhysicalLower

/-! C149/C003-B DRE39 (39.1), (39.4): the fixed-control affine H branch
on [16/25,24/25], and its actual Fin2 physical lower bound. This is a
scalar/lower checkpoint, not a profile equality or an all-input theorem. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE40LambdaA.ScalarLower
open C149.DRE44.FixedAnchorSupport
open C149.DRE44.QubitFaithfulExactLower C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.PhysicalProfileSupremum

private theorem fixedZ_form (z x : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x =
      (3/(3+z))*min x z + (3/4:ℝ)*
        min (max (x-z) 0) ((z+Real.sqrt (z*(z-(16/25:ℝ))))/2) := by
  have hd : 3+z ≠ 0 := by linarith
  unfold fixedZValue C149.DRE43LocalPhysicalObjective.bValue
    C149.OnePlaneScalar.mPlus
  field_simp
  ring_nf

private theorem L_le_mu (z : ℝ) (hz : z ∈ Set.Icc (16 / 25 : ℝ) 1) :
    3*z/(3+z)-(3/4:ℝ)*z ≤ (108/2275:ℝ) := by
  have hd : 0 < 3+z := by linarith [hz.1]
  have h1 : 0 ≤ z-(16/25:ℝ) := by linarith [hz.1]
  have h2 : 0 ≤ z-(27/91:ℝ) := by linarith [hz.1]
  have heq : (108/2275:ℝ)-(3*z/(3+z)-(3/4:ℝ)*z) =
      3*(z-16/25)*(z-27/91)/(4*(3+z)) := by
    field_simp
    ring
  rw [← sub_nonneg, heq]
  positivity

private theorem fixedZ_le_affine (z x : ℝ)
    (hz : z ∈ Set.Icc (16 / 25 : ℝ) 1) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x ≤
      (3/4:ℝ)*x+108/2275 := by
  let u := min x z
  let v := min (max (x-z) 0) ((z+Real.sqrt (z*(z-(16/25:ℝ))))/2)
  have hm : 0 ≤ (z+Real.sqrt (z*(z-(16/25:ℝ))))/2 := by
    have hs := Real.sqrt_nonneg (z*(z-(16/25:ℝ)))
    linarith [hz.1]
  have hsum : u+v ≤ x := by
    by_cases h : x ≤ z
    · have hu : u=x := min_eq_left h
      have hv : v=0 := by
        dsimp [v]
        rw [max_eq_right (sub_nonpos.mpr h),min_eq_left hm]
      simp [hu,hv]
    · have hzx : z ≤ x := le_of_not_ge h
      have hu : u=z := min_eq_right hzx
      have hv : v ≤ x-z := by
        dsimp [v]
        rw [max_eq_left (sub_nonneg.mpr hzx)]
        exact min_le_left _ _
      linarith
  have hu : u ≤ z := min_le_right _ _
  have hden : 0<3+z := by linarith [hz.1]
  have hB : (3/4:ℝ) ≤ 3/(3+z) := by
    apply (le_div_iff₀ hden).mpr
    linarith [hz.2]
  have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (3/4:ℝ) by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hB)
  have hL := L_le_mu z hz
  have h3 : (3/(3+z)-(3/4:ℝ))*z = 3*z/(3+z)-(3/4:ℝ)*z := by ring
  rw [fixedZ_form z x hz.1]
  change 3/(3+z)*u+(3/4:ℝ)*v ≤ _
  nlinarith only [h1,h2,hL,h3]

/-- The literal native scalar profile follows its fixed a=3/4 affine branch
on the complete closed interval, including both boundary inputs. -/
theorem literalH_lambda_a (x : ℝ)
    (hx0 : (16 / 25 : ℝ) ≤ x) (hx1 : x ≤ (24 / 25 : ℝ)) :
    H x=(3/4:ℝ)*x+108/2275 := by
  have hang : angleMaximum (4/5) (1/5) (1/2) 1 2 x ≤
      (3/4:ℝ)*x+108/2275 := by
    obtain ⟨z,hz,he⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 x
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hz
    rw [←he]
    exact fixedZ_le_affine z x hz
  have hprod : (3/4:ℝ)*min x 2 ≤ (3/4:ℝ)*x+108/2275 := by
    have hh := min_le_left x (2:ℝ)
    nlinarith
  have hupper : H x ≤ (3/4:ℝ)*x+108/2275 := by
    unfold H
    exact max_le hprod hang
  have hstar : fixedZValue (4/5) (1/5) (1/2) 1 2 (16/25) x =
      (3/4:ℝ)*x+108/2275 := by
    rw [fixedZ_form (16/25) x (le_refl _)]
    have hs : Real.sqrt ((16/25:ℝ)*((16/25:ℝ)-(16/25:ℝ)))=0 := by norm_num
    rw [hs]
    have hmin : min x (16/25:ℝ)=(16/25:ℝ) := min_eq_right hx0
    have hmax : max (x-(16/25:ℝ)) 0=x-(16/25:ℝ) :=
      max_eq_left (sub_nonneg.mpr hx0)
    simp only [hmin,hmax]
    norm_num
    have hmin2 : min (x-(16/25:ℝ)) (8/25)=x-(16/25:ℝ) :=
      min_eq_left (by linarith : x-(16/25:ℝ) ≤ (8/25:ℝ))
    rw [hmin2]
    norm_num
    ring
  have hangle_lower : (3/4:ℝ)*x+108/2275 ≤
      angleMaximum (4/5) (1/5) (1/2) 1 2 x := by
    have hb : BddAbove ((fun z => fixedZValue (4/5) (1/5) (1/2) 1 2 z x) ''
        Set.Icc (4*(4/5:ℝ)*(1/5)) 1) := by
      refine ⟨(3/4:ℝ)*x+108/2275,?_⟩
      rintro y ⟨z,hz,rfl⟩
      norm_num at hz
      exact fixedZ_le_affine z x hz
    have hmem : fixedZValue (4/5) (1/5) (1/2) 1 2 (16/25) x ∈
        ((fun z => fixedZValue (4/5) (1/5) (1/2) 1 2 z x) ''
          Set.Icc (4*(4/5:ℝ)*(1/5)) 1) := ⟨16/25,by norm_num,rfl⟩
    rw [←hstar]
    exact le_csSup hb hmem
  apply le_antisymm hupper
  unfold H
  exact hangle_lower.trans (le_max_right _ _)

/-- Actual Fin2 exact/budget physical lower bound for the same affine branch.
The matching upper and helper-coordinate equality remain separate. -/
theorem qubit_physical_lambda_a_liminf
    (x0 : ℝ) (hx0 : (16 / 25 : ℝ) ≤ x0) (hx1 : x0 ≤ (24 / 25 : ℝ))
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 x0)) :
    (((3/4:ℝ)*x0+108/2275):EReal) ≤ Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
  have h := C149.DRE44.LiteralHPhysicalLower.literalH_physical_profile_liminf
    (4/5) (1/5) (1/2) 1 2 x0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) sigma0 sigma1 hkappa hK hnoise x hx mode
  have he : max ((1-(1/2:ℝ)^2)*min x0 2)
      (angleMaximum (4/5) (1/5) (1/2) 1 2 x0)=(3/4:ℝ)*x0+108/2275 := by
    convert literalH_lambda_a x0 hx0 hx1 using 1; norm_num [H]
  rwa [he] at h

end C149.DRE40LambdaA.ScalarLower
