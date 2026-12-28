/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Followup

/-! # Incoming optical flow during the next forward interval -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac C19Core.CoarseGraining Complex
open scoped BigOperators
noncomputable section

private def p : VectorLayer ℤ := lineLaunch true true 1
private def q : VectorLayer ℤ := lineLaunch true false 1
private def sec : VectorLayer ℤ := lineStep dt p q
private def tri : VectorLayer ℤ := lineStep dt q sec
private def fourth : VectorLayer ℤ := lineStep dt sec tri

private def lineFlow (a b c : VectorLayer ℤ) (j : Fin 3) (i : ℤ) :=
  opticalFlow 12 (fun z => (a z).2 j) (fun z => (b z).2 j) (fun z => (c z).2 j) 0 i

private def inboundAt (a b c : VectorLayer ℤ) (j : Fin 3) :=
  max 0 (-lineFlow a b c j (-1)) + max 0 (-lineFlow a b c j 1)

private def lineIncoming (a b c : VectorLayer ℤ) :=
  inboundAt a b c 0 + inboundAt a b c 1

private theorem early_zero : lineIncoming p q sec < 165 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]

private theorem early_one : lineIncoming q sec tri < 400 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]

private theorem dr : ((tri (-1)).2 0).re - ((tri 0).2 0).re < -1 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]

private theorem vl : ((fourth (-1)).2 0).re - ((sec (-1)).2 0).re < -4 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]

private theorem vc : ((fourth 0).2 0).re - ((sec 0).2 0).re < 1 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]

private theorem di : |((tri (-1)).2 0).im - ((tri 0).2 0).im| < 1 / 4 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]

private theorem vil : |((fourth (-1)).2 0).im - ((sec (-1)).2 0).im| < 1 / 8 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]

private theorem vic : |((fourth 0).2 0).im - ((sec 0).2 0).im| < 1 / 8 := by
  norm_num [lineIncoming, inboundAt, lineFlow, fourth, tri, sec, p, q, lineStep, siteStep,
    siteForce, lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint, localForce,
    onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, c3Zero, opticalFlow, quadraturePair, max_def]


private theorem late_incoming : 6 < lineIncoming sec tri fourth := by
  let d := (tri (-1)).2 0 - (tri 0).2 0
  let v := ((fourth 0).2 0 - (sec 0).2 0) + ((fourth (-1)).2 0 - (sec (-1)).2 0)
  have dreal : d.re < -1 := by simpa only [d, Complex.sub_re] using dr
  have vreal : v.re < -3 := by
    simp only [v, Complex.add_re, Complex.sub_re]
    linarith [vl, vc]
  have dim : |d.im| ≤ 1 / 4 := by
    simpa only [d, Complex.sub_im] using di.le
  have vim : |v.im| ≤ 1 / 4 := by
    simp only [v, Complex.add_im, Complex.sub_im]
    exact (abs_add_le _ _).trans (by linarith [vil, vic])
  have reprod : 3 < d.re * v.re := by
    nlinarith only [dreal, vreal, mul_nonneg (show 0 ≤ -d.re - 1 by linarith)
      (show 0 ≤ -v.re - 3 by linarith)]
  have improd : -(1 / 16 : ℝ) ≤ d.im * v.im := by
    have a := mul_le_mul dim vim (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← abs_mul] at a
    exact (abs_le.mp (by norm_num at a ⊢; exact a)).1
  have signal : 6 < -lineFlow sec tri fourth 0 (-1) := by
    change 6 < -(-(12 / 4 : ℝ) * quadraturePair d v)
    simp only [quadraturePair, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, neg_mul, neg_neg]
    linarith
  have left := le_max_right 0 (-lineFlow sec tri fourth 0 (-1))
  have a := le_max_left 0 (-lineFlow sec tri fourth 0 1)
  have b := le_max_left 0 (-lineFlow sec tri fourth 1 (-1))
  have c := le_max_left 0 (-lineFlow sec tri fourth 1 1)
  unfold lineIncoming inboundAt
  linarith

private def reference (n : ℕ) := layers (lineStep dt) p q n

private theorem actual_incoming (n : ℕ) (hn : n ≤ 2) :
    let L := history 9 true 1 n
    incoming 0 0 L.1 L.2 (step dt L.1 L.2) =
      lineIncoming (reference n).1 (reference n).2 (reference (n + 1)).2 := by
  let L := history 9 true 1 n
  let R := reference n
  let Q := reference (n + 1)
  have a := launch_no_wrap (N := 9) n 1 (by omega) true 1
  have b := launch_no_wrap (N := 9) (n + 1) 1 (by omega) true 1
  have ea (z : ℤ) (zl : -1 ≤ z) (zh : z ≤ 1) :
      L.1.chi (z : ZMod 9) = (R.1 z).2 :=
    congrArg Prod.snd (a.1 z (by omega) (by omega))
  have eb (z : ℤ) (zl : -1 ≤ z) (zh : z ≤ 1) :
      L.2.chi (z : ZMod 9) = (R.2 z).2 :=
    congrArg Prod.snd (a.2 z (by omega) (by omega))
  have ec (z : ℤ) (zl : -1 ≤ z) (zh : z ≤ 1) :
      (step dt L.1 L.2).chi (z : ZMod 9) = (Q.2 z).2 :=
    congrArg Prod.snd (b.2 z (by omega) (by omega))
  have f (j : Fin 3) (z : ℤ) (zl : -1 ≤ z) (zh : z ≤ 1) :
      opticalFlow 12 (fun z => L.1.chi z j) (fun z => L.2.chi z j)
        (fun z => (step dt L.1 L.2).chi z j) 0 (z : ZMod 9) =
      lineFlow R.1 R.2 Q.2 j z := by
    have ea0 := ea 0 (by decide) (by decide)
    have eb0 := eb 0 (by decide) (by decide)
    have ec0 := ec 0 (by decide) (by decide)
    simp only [Int.cast_zero] at ea0 eb0 ec0
    simp only [lineFlow, opticalFlow, ea0, eb0, ec0, ea z zl zh, eb z zl zh, ec z zl zh]
  change incoming 0 0 L.1 L.2 (step dt L.1 L.2) = lineIncoming R.1 R.2 Q.2
  have f0l := f 0 (-1) (by decide) (by decide)
  have f0r := f 0 1 (by decide) (by decide)
  have f1l := f 1 (-1) (by decide) (by decide)
  have f1r := f 1 1 (by decide) (by decide)
  simp only [Int.cast_neg, Int.cast_one] at f0l f0r f1l f1r
  have j0 (h : 2 ≤ 3) : (Fin.castLE h (0 : Fin 2) : Fin 3) = 0 := rfl
  have j1 (h : 2 ≤ 3) : (Fin.castLE h (1 : Fin 2) : Fin 3) = 1 := rfl
  simp only [incoming, Fin.sum_univ_two, zero_sub, zero_add, lineIncoming, inboundAt, j0, j1]
  rw [f0l, f0r, f1l, f1r]

private theorem cap_contrast {a b c : ℝ} (h₁ : a < 165) (h₂ : b < 400) (h₃ : 6 < c) :
    (a + b) / 100 < c := by
  linarith

/-- During the second forward displacement, the incoming transverse optical
spring reading across the original slab plane still exceeds one percent of
the preceding two intervals combined. -/
theorem followup_not_cleared_at_one_percent :
    let I := fun n =>
      let L := history 9 true 1 n
      incoming 0 0 L.1 L.2 (step dt L.1 L.2)
    (I 0 + I 1) / 100 < I 2 := by
  let I := fun n =>
    let L := history 9 true 1 n
    incoming 0 0 L.1 L.2 (step dt L.1 L.2)
  change (I 0 + I 1) / 100 < I 2
  have zero : I 0 = lineIncoming p q sec := by
    change incoming 0 0 _ _ _ = _
    rw [actual_incoming 0 (by decide)]
    simp only [reference, layers, sec]
  have one : I 1 = lineIncoming q sec tri := by
    change incoming 0 0 _ _ _ = _
    rw [actual_incoming 1 (by decide)]
    simp only [reference, layers, sec, tri]
  have two : I 2 = lineIncoming sec tri fourth := by
    change incoming 0 0 _ _ _ = _
    rw [actual_incoming 2 (by decide)]
    simp only [reference, layers, sec, tri, fourth]
  rw [zero, one, two]
  exact cap_contrast early_zero early_one late_incoming

end
end RadiationPressure.Wide
