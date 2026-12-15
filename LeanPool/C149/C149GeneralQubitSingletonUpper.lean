/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitRateLP
public import LeanPool.C149.C149GeneralQubitGenerators
public import LeanPool.C149.C149QubitPhysicalProfileLower

/-!
The two-cut output formula and upper bounds for one active direction in each label.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.GeneralQubitSingletonUpper
open C003B.BlockGap C149.GeneralQubitFrameGeometry C149.GeneralQubitGenerators
open C149.DRE43Completion C149.DRE43ThresholdSupport C149.GeneralActiveRates
open C149.DRE44.QubitFaithfulExactLower C149.DRE44.QubitPhysicalProfileLower
open C149.DRE41.FixedOutputUmegaki C149.DRE44.OnePlaneNativeY
open C149.GeneralQubitRateLP C149.DRE44OnePlane

theorem bValue_bounds (c z : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0≤1-c^2 ∧ 1-c^2≤ C149.DRE43LocalPhysicalObjective.bValue c z := by
  have ha : 0<1-c^2 := by nlinarith
  have hd : 0<1-c^2+c^2*z := by nlinarith [mul_nonneg (sq_nonneg c) hz0]
  refine ⟨ha.le,?_⟩
  unfold C149.DRE43LocalPhysicalObjective.bValue
  apply (le_div_iff₀ hd).mpr
  have hden : 1-c^2+c^2*z≤1 := by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hz1)]
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hden)]

theorem fixedZValue_mono (p q c alpha beta z : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hz0 : 0 ≤ z) (x y : ℝ) (hxy : x ≤ y) :
    fixedZValue p q c alpha beta z x≤ fixedZValue p q c alpha beta z y := by
  have ha : 0≤1-c^2 := by nlinarith
  have hb : 0≤ C149.DRE43LocalPhysicalObjective.bValue c z := by
    unfold C149.DRE43LocalPhysicalObjective.bValue
    exact div_nonneg ha (by nlinarith [mul_nonneg (sq_nonneg c) hz0])
  unfold fixedZValue
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min_right _ hxy) hb)
    (mul_le_mul_of_nonneg_left
      (min_le_min_right _ (max_le_max_right _ (sub_le_sub_right hxy _))) ha)

theorem mass_nonneg {H J : Type*} [Fintype H] [Fintype J] (C : Matrix H H ℂ) (hC : C.PosSemidef)
    (U : Matrix H J ℂ) : 0≤ mass C U := by
  rw [mass_eq_compressed_trace]
  exact rTr_nonneg (hC.conjTranspose_mul_mul_same U)

theorem mass_mono {H J : Type*} [Fintype H] [Fintype J] (C D : Matrix H H ℂ)
    (h : (D - C).PosSemidef) (U : Matrix H J ℂ) : mass C U≤ mass D U := by
  have hh := mass_nonneg (D-C) h U
  simp only [mass,Matrix.sub_mul,rTr_sub] at hh ⊢
  linarith

/-- The exact two-cut expression for the actual source eigenframe tuple,
when its positive rates have one direction in each label. -/
theorem singleton_output_eq
    (tau C0 : Matrix (Fin 2) (Fin 2) ℂ) (c alpha beta : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (F0 F1 : Matrix.unitaryGroup (Fin 2) ℂ) (g0 g1 : Fin 2 → ℝ)
    (i j : Fin 2) (hi : 0 < g0 i) (hj : 0 < g1 j)
    (hs0 : ∀ a, a ≠ i → g0 a = 0) (hs1 : ∀ a, a ≠ j → g1 a = 0)
    (hc0 : g0 i ≤ beta) (hc1' : g1 j ≤ alpha) :
    physicalRateOutput C0 (tau-C0) c beta F0 F1 g0 g1=
      min (g0 i) (g1 j)*comparisonMass C0 (tau-C0) c (columnFrame F0 i) (columnFrame F1 j)+
      (g0 i-min (g0 i) (g1 j))*(1-c^2)*mass C0 (columnFrame F0 i)+
      (g1 j-min (g0 i) (g1 j))*(1-c^2)*mass (tau-C0) (columnFrame F1 j) := by
  let U := columnFrame F0 i
  let V := columnFrame F1 j
  have hU := columnFrame_isometry F0 i
  have hV := columnFrame_isometry F1 j
  have hn : nativeY tau C0 c U V (fun _ => g0 i) (fun _ => g1 j) alpha beta=
      physicalRateOutput C0 (tau-C0) c beta F0 F1 g0 g1 := by
    unfold nativeY
    apply physicalRateOutput_eq_of_generators C0 (tau-C0) c beta hc hc1
    · exact (rateMatrix_eigenframe _ _).trans (by
        simpa only [min_eq_left hc0] using (rateMatrix_eq_singleton F0 g0 i hs0).symm)
    · exact (rateMatrix_eigenframe _ _).trans (by
        simpa only [min_eq_left hc1'] using (rateMatrix_eq_singleton F1 g1 j hs1).symm)
  have hy := nativeY_constant_rates tau C0 c hc hc1 U V hU hV
    (g0 i) (g1 j) alpha beta hi hj ha hab
  rw [hn,min_eq_left hc0,min_eq_left hc1'] at hy
  have he : (0 : Matrix (Fin 2) (Fin 0) ℂ)ᴴ*(0 : Matrix (Fin 2) (Fin 0) ℂ)=1 := by
    ext a; exact Fin.elim0 a
  have hboth : frameMass C0 (tau-C0) c U V=comparisonMass C0 (tau-C0) c U V :=
    physical_mass_eq C0 (tau-C0) c hc hc1 U V hU hV
  have hleft : frameMass C0 (tau-C0) c U (0 : Matrix (Fin 2) (Fin 0) ℂ)=
      (1-c^2)*mass C0 U := by
    rw [frameMass,physical_mass_eq C0 (tau-C0) c hc hc1 U 0 hU he]
    exact comparisonMass_empty_right C0 (tau-C0) c hc hc1 U 0
  have hright : frameMass C0 (tau-C0) c (0 : Matrix (Fin 2) (Fin 0) ℂ) V=
      (1-c^2)*mass (tau-C0) V := by
    rw [frameMass,physical_mass_eq C0 (tau-C0) c hc hc1 0 V he hV]
    exact comparisonMass_empty_left C0 (tau-C0) c hc hc1 0 V
  rw [hboth,hleft,hright] at hy
  simpa only [mul_assoc,U,V] using hy

/-- The actual arbitrary comparison tuple, after singleton extraction, lies
below literal G_z at its actual input cost. No saturation premise is imposed. -/
theorem singleton_output_le_fixedZ
    (p q c alpha beta xi : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (C0 : Matrix (Fin 2) (Fin 2) ℂ)
    (F0 F1 : Matrix.unitaryGroup (Fin 2) ℂ) (g0 g1 : Fin 2 → ℝ)
    (hF : C149.GeneralRateProfile.Feasible (tau p q) alpha beta xi C0 F0 F1 g0 g1)
    (i j : Fin 2) (hi : 0 < g0 i) (hj : 0 < g1 j)
    (hs0 : ∀ a, a ≠ i → g0 a = 0) (hs1 : ∀ a, a ≠ j → g1 a = 0) :
    ∃ z : ℝ, 4*p*q≤ z ∧ z≤1 ∧
      physicalRateOutput C0 (tau p q-C0) c beta F0 F1 g0 g1≤
        fixedZValue p q c alpha beta z xi := by
  let U := columnFrame F0 i
  let V := columnFrame F1 j
  have hU := columnFrame_isometry F0 i
  have hV := columnFrame_isometry F1 j
  have hcross : Uᴴ*tau p q*V=0 := by
    have hactive := rate_cross_zero F0 F1 g0 g1 (tau p q) hF.compatible 0 0 le_rfl le_rfl
    let ii : rateCut g0 0 := ⟨i,by simpa [rateCut] using hi⟩
    let jj : rateCut g1 0 := ⟨j,by simpa [rateCut] using hj⟩
    ext a b
    have hh := congrArg (fun M => M ii jj) hactive
    simpa [U,V,columnFrame,cutFrame,Matrix.mul_apply,Matrix.conjTranspose_apply] using hh
  let k := mass (tau p q) U
  let l := mass (tau p q) V
  let z := k+l
  obtain ⟨hk,hl,hzlo,hzhi,hkl,hover,hmax⟩ :=
    singleton_source_geometry p q hp hq hpq U V hU hV hcross
  have hz0 : 0≤ z := (add_pos hk hl).le
  let m0 := mass C0 U
  let m1 := mass (tau p q-C0) V
  have hm0 : 0≤ m0 := mass_nonneg C0 hF.c0_pos U
  have hm1 : 0≤ m1 := mass_nonneg _ hF.c1_pos V
  have hm0k : m0≤ k := mass_mono C0 (tau p q) hF.c1_pos U
  have hm1l : m1≤ l := mass_mono (tau p q-C0) (tau p q)
    (by simpa using hF.c0_pos) V
  have hsum : m0+m1≤ z := add_le_add hm0k hm1l
  have hcap : m0≤ C149.OnePlaneScalar.mPlus p q z :=
    hm0k.trans ((le_max_left k l).trans_eq hmax)
  have hinput : g0 i*m0+g1 j*m1≤ xi := by
    have hr0 := rateMatrix_eq_singleton F0 g0 i hs0
    have hr1 := rateMatrix_eq_singleton F1 g1 j hs1
    have hb := hF.budget
    rw [hr0,hr1] at hb
    change C149.DRE41.InputLog.inputCoefficient C0 U (fun _ => g0 i)+
      C149.DRE41.InputLog.inputCoefficient (tau p q-C0) V (fun _ => g1 j)≤ xi at hb
    rwa [inputCoefficient_const,inputCoefficient_const] at hb
  obtain ⟨hapos,hab'⟩ := bValue_bounds c z hc hc1 hz0 hzhi
  have hy := two_cut_le_capped_value (1-c^2) (C149.DRE43LocalPhysicalObjective.bValue c z)
    alpha beta z (C149.OnePlaneScalar.mPlus p q z) m0 m1 (g0 i) (g1 j)
    hapos hab' ha.le hab hm0 hm1 hsum hcap hi.le hj.le (hF.gamma0_cap i) (hF.gamma1_cap j)
  have hout := singleton_output_eq (tau p q) C0 c alpha beta hc hc1 ha hab
    F0 F1 g0 g1 i j hi hj hs0 hs1 (hF.gamma0_cap i) (hF.gamma1_cap j)
  rw [comparisonMass_singletons C0 _ c z hc hc1 hz0 U V hU hV hover] at hout
  refine ⟨z,hzlo,hzhi,?_⟩
  apply le_trans (b:=fixedZValue p q c alpha beta z (g0 i*m0+g1 j*m1))
  · rw [hout]
    dsimp only [fixedZValue]
    convert hy using 1; ring
  · exact fixedZValue_mono p q c alpha beta z hc hc1 hz0 _ _ hinput

end C149.GeneralQubitSingletonUpper
