/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualSevenVarianceRows
public import LeanPool.C173.C173NativeSpringActualSevenRowRemainder
public import LeanPool.C173.C173NativeSpringSevenForceVariance
public import LeanPool.C173.C173NativeSpringForceSquareHaar
public import LeanPool.C173.C173NativeSpringPlainBulkPairing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Entire Half Variance Pairing -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

/-- Exact pairing of half the variance of the *entire* translated
physical quartic action with the two-bridge witness. The original
ref κ stays fixed while the actual native dark measure and stiffness
use k. All endpoint, low-degree and parity terms have already been
eliminated through the finite native row proof. No differentiation or
other B5 log terms are assumed here. -/
theorem native_spring_entire_translated_A_half_variance_pairing
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hK : (pairStiffness G α k).PosDef)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (C173.StaticEq30.pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hShifted : shifted.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
      (0 : Call34.BrightPath H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let A (w : Ω) (z : StatePath Site H) := physicalActionA (pairStiffness G α k) T H
      (extendPath H.coe_nonneg (z + Call34.brightLift (Y w)))
    let ν := physicalSpringTimeSquare H
    Integrable (fun w => W w * ((1/2 : ℝ) * Var[A w;μ])) P ∧
    (∫ w, W w * ((1/2 : ℝ) * Var[A w;μ]) ∂P) =
      (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
        (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
        C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν) := by
  let Γ := C173.StaticEq30.pairSimpleGraph G
  let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
    (0 : Call34.BrightPath H)
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let A (w : Ω) (z : StatePath Site H) := physicalActionA (pairStiffness G α k) T H
    (extendPath H.coe_nonneg (z + Call34.brightLift (Y w)))
  let S (w : Ω) := nativeSpringSevenActionComponents G α k T (Y w)
  let I := Fin 7 × Fin 7
  let i₀ : I := (4, 4)
  let C (w : Ω) (i : I) := cov[S w i.1, S w i.2;μ]
  let ν := physicalSpringTimeSquare H
  let R (t : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg t
  let B (w : Ω) := ∫ z : ℝ × ℝ, (Y w (R z.1)) ^ 2 * (Y w (R z.2)) ^ 2*
    C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν
  let Q := (288 * T ^ 2)/(16 : ℝ) ^ 4
  let scale := (1/2 : ℝ)/(8 * T) ^ 2
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have rows (w : Ω) := native_spring_native_dark_translated_A_variance_rows
    G hK hα hk hT shifted hShifted hH (Y w)
  have diag (w : Ω) : C w i₀ = Q * B w := by
    have h := native_spring_seven_force_row_variance G hK hα hk hT shifted hShifted hH (Y w)
    have hreal := native_spring_force_square_plain_kernel_readback (Y w) α k
    change cov[S w 4, S w 4;μ] = _
    rw [covariance_self ((rows w).1 4).aemeasurable, h, hreal]
    dsimp only [Q, B, ν, R]
    ring
  have hPlain := actual_original_two_time_plain_kernel_integrable (k := k) Γ h16 hα hκ hT
    path hind hH a b c p q r hab hbc hsep hpq hqr
  have hB : Integrable (fun w => W w * B w) P := hPlain.1
  have hDiag (w : Ω) : W w * C w i₀ = Q * (W w * B w) := by rw [diag]; ring
  have hZero (i : I) (hi : i ≠ i₀) :
      Integrable (fun w => W w * C w i) P ∧ (∫ w, W w * C w i ∂P) = 0 := by
    cases i with
    | mk j l =>
      exact native_spring_actual_seven_row_covariance_off_survivor G hα hκ hk hT hK
        path shifted hind hShifted hH a b c p q r hab hbc hsep hpq hqr j l hi
  have hEach (i : I) : Integrable (fun w => W w * C w i) P := by
    by_cases hi : i = i₀
    · rw [hi]
      simp_rw [hDiag]
      exact hB.const_mul Q
    · exact (hZero i hi).1
  have ex (w : Ω) : W w * ((1/2 : ℝ) * Var[A w;μ]) =
      scale*∑ i : I, W w * C w i := by
    have e : Var[A w;μ] = (∑ i : Fin 7, ∑ j : Fin 7, cov[S w i, S w j;μ])/(8 * T) ^ 2 :=
      (rows w).2
    have hp : (∑ i : I, W w * C w i) = ∑ j : Fin 7, ∑ l : Fin 7, W w * cov[S w j, S w l;μ] :=
      Fintype.sum_prod_type (fun i : Fin 7 × Fin 7 => W w * cov[S w i.1, S w i.2;μ])
    rw [e, hp]
    calc
      _ = scale * (W w*∑ i : Fin 7, ∑ j : Fin 7, cov[S w i, S w j;μ]) := by
        simp only [scale, div_eq_mul_inv]
        ring
      _ = _ := by simp only [Finset.mul_sum]
  have hSum : Integrable (fun w => ∑ i : I, W w * C w i) P :=
    integrable_finsetSum _ (fun i _ => hEach i)
  have only_eq : (∫ w, ∑ i : I, W w * C w i ∂P) = Q * (∫ w, W w * B w ∂P) := by
    rw [integral_finsetSum _ (fun i _ => hEach i)]
    calc
      _ = ∫ w, W w * C w i₀ ∂P :=
        Finset.sum_eq_single i₀ (fun i _ hi => (hZero i hi).2)
          (fun h => (h (Finset.mem_univ _)).elim)
      _ = _ := by simp_rw [hDiag]; exact integral_const_mul _ _
  change Integrable (fun w => W w * ((1/2 : ℝ) * Var[A w;μ])) P ∧ _
  refine ⟨(hSum.const_mul scale).congr (Eventually.of_forall fun w => (ex w).symm), ?_⟩
  have hI : (∫ w, W w * ((1/2 : ℝ) * Var[A w;μ]) ∂P) =
      ∫ w, scale * (∑ i : I, W w * C w i) ∂P := integral_congr_ae (Eventually.of_forall ex)
  change (∫ w, W w * ((1/2 : ℝ) * Var[A w;μ]) ∂P) = _
  rw [hI, integral_const_mul, only_eq]
  calc
    _ = (9/(4 * (16 : ℝ) ^ 4)) * (∫ w, W w * B w ∂P) := by
      dsimp only [scale, Q]
      field_simp [hT.ne']
      ring
    _ = _ := hPlain.2

end C173.SpringBridge
