/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringTrapDarkClockTable
public import LeanPool.C173.C173NativeSpringActualClockTermPairZero
public import LeanPool.C173.C173NativeSpringActualSevenVarianceRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual Trap Quartic Covariance Pair -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call47
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private theorem mixed_trap_clock_list_sum {A : Type*} (f : A → ℝ) (l : List A) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    change f x + (l.map f).sum = ∑ i : Fin (l.length + 1), f ((x::l).get i)
    rw [Fin.sum_univ_succ]
    simpa only [List.get_cons_zero, List.get_cons_succ'] using congrArg (f x+·) ih

/-- The true centered dark covariance of actual trap and original
quartic slopes is killed by W. In the localized mixed log this is
the nontrivial component after original Gibbs curvature and the
single-clock cross action; no assertion about the raw mixed root
word, or an uncentered product, is made here. -/
theorem native_spring_actual_trap_quartic_covariance_pair_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hK : (pairStiffness G α k).PosDef)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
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
    let L (d : NativeGraphParams) (w : Ω) (z : StatePath Site H) :=
      nativeGraphActionSlope (pairSimpleGraph G) H.coe_nonneg (z + Call34.brightLift (Y w))
        (harmonicGraphMatrix (pairSimpleGraph G) α k) T (α, k, 0) d
    Integrable (fun w => W w * cov[L (1, 0, 0) w, L (0, 0, 1) w;μ]) P ∧
    (∫ w, W w * cov[L (1, 0, 0) w, L (0, 0, 1) w;μ] ∂P) = 0 := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α k
  let D := P'.map (Call34.darkProject ∘ shifted.stateSegment H)
  let μ := Call34.shiftedDarkKernel D (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT shifted hShifted hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α k 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let L (d : NativeGraphParams) (w : Ω) (z : StatePath Site H) :=
    nativeGraphActionSlope Γ H.coe_nonneg (z + Call34.brightLift (Y w)) K T (α, k, 0) d
  let Lt := nativeSpringTrapDarkClockTerms T
  let La (i : Fin 7) := nativeSpringRowClockTerms α T i
  let F (w : Ω) (i : Fin Lt.length) := nativeSpringClockTermValue G α k (Y w) (Lt.get i)
  let E (w : Ω) (i : Fin 7) (j : Fin (La i).length) :=
    nativeSpringClockTermValue G α k (Y w) ((La i).get j)
  let At (w : Ω) (z : StatePath Site H) := ∑ i : Fin Lt.length, F w i z
  let Aq (w : Ω) (z : StatePath Site H) :=
    ∑ i : Fin 7, ∑ j : Fin (La i).length, E w i j z
  let e := -(8 * T)⁻¹
  have eK : (pairStiffness G α k : Site → Site → ℝ) = K :=
    pairStiffness_eq_harmonicGraphMatrix G α k
  have hZ₀ := native_spring_dark_support_and_translation (shifted.stateSegment H)
    (shifted.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))
  have hZ : ∀ᵐ z ∂μ, ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0 := by
    change ∀ᵐ z ∂Call34.shiftedDarkKernel D (0 : Call34.BrightPath H),
      ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0
    rw [hZ₀.1]
    exact hZ₀.2
  have trap (w : Ω) : ∃ c : ℝ, L (1, 0, 0) w =ᵐ[μ] fun z => At w z + c := by
    let m (t : ℝ) := nativeSpringExtendedBright (Y w) t
    let t₀ := 16 * (H : ℝ)/2-(16 * m 0 ^ 2 + 16 * m H ^ 2)/(4 * T)-
      (∫ t in 0..(H : ℝ), (16 * α * m t ^ 2))/(2 * T)
    refine ⟨t₀, ?_⟩
    filter_upwards [hZ] with z hz
    have h := native_spring_trap_slope_split G α k T z (Y w) hz
    change L (1, 0, 0) w z =
      nativeProfileTrapAction K T z-(16 * m 0 ^ 2 + 16 * m H ^ 2)/(4 * T)-
        (∫ t in 0..(H : ℝ), (16 * α * m t ^ 2))/(2 * T) at h
    have h' : nativeProfileTrapAction K T z = 16 * (H : ℝ)/2 + At w z := by
      rw [← eK, native_spring_actual_trap_dark_clock_table G α k T (Y w) z]
      unfold At
      rw [mixed_trap_clock_list_sum]
    rw [h, h']
    dsimp only [t₀]
    ring
  have quartic (w : Ω) :
      L (0, 0, 1) w =ᵐ[μ] fun z => e * (Aq w z + nativeSpringActionDeterministic α T (Y w)) := by
    filter_upwards [hZ] with z hz
    have h := nativeProfile_quartic_slope_eq_neg_action G α k hT (z + Call34.brightLift (Y w))
    change L (0, 0, 1) w z = -physicalActionA K T H
      (extendPath H.coe_nonneg (z + Call34.brightLift (Y w))) at h
    have eq (i : Fin 7) :
        nativeSpringSevenActionComponents G α k T (Y w) i z =
          ∑ j : Fin (La i).length, E w i j z :=
      (native_spring_seven_component_eq_row_clock_terms G α k T (Y w) i z).trans
        (mixed_trap_clock_list_sum (fun v => nativeSpringClockTermValue G α k (Y w) v z) (La i))
    rw [h, ← eK]
    have eA := native_spring_translated_action_seven_sum G α k hT z (Y w) hz
    simp only [eq] at eA
    have hn : 8 * T ≠ 0 := by positivity
    calc
      _ = e * (8 * T * physicalActionA (pairStiffness G α k) T H
          (extendPath H.coe_nonneg (z + Call34.brightLift (Y w)))) := by
        dsimp only [e]
        rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      _ = _ := by
        rw [eA]
        exact congrArg (e*·) (add_comm _ _)
  have F_lp (w : Ω) (i : Fin Lt.length) : MemLp (F w i) 2 μ :=
    (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT shifted
      hShifted hH (Y w) (Lt.get i) (Lt.get i)).1
  have E_lp (w : Ω) (i : Fin 7) (j : Fin (La i).length) : MemLp (E w i j) 2 μ :=
    (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT shifted
      hShifted hH (Y w) ((La i).get j) ((La i).get j)).1
  have br (w : Ω) (i : Fin 7) : MemLp (fun z => ∑ j : Fin (La i).length, E w i j z) 2 μ :=
    memLp_finsetSum _ (fun j _ => E_lp w i j)
  have fI (w : Ω) : Integrable (At w) μ :=
    (memLp_finsetSum Finset.univ (fun i _ => F_lp w i)).integrable (by norm_num)
  have eI (w : Ω) : Integrable (Aq w) μ :=
    (memLp_finsetSum Finset.univ (fun i _ => br w i)).integrable (by norm_num)
  let Pterm (w : Ω) (t : Fin Lt.length) (i : Fin 7) (j : Fin (La i).length) :=
    W w * cov[F w t, E w i j;μ]
  have eqP (w : Ω) : W w * cov[L (1, 0, 0) w, L (0, 0, 1) w;μ] =
      e*∑ t : Fin Lt.length, ∑ i : Fin 7, ∑ j : Fin (La i).length, Pterm w t i j := by
    obtain ⟨c, hc⟩ := trap w
    have hq := quartic w
    have eA : (∫ z, L (1, 0, 0) w z ∂μ) = ∫ z, At w z + c ∂μ := integral_congr_ae hc
    have eQ : (∫ z, L (0, 0, 1) w z ∂μ) =
        ∫ z, e * (Aq w z + nativeSpringActionDeterministic α T (Y w)) ∂μ := integral_congr_ae hq
    have eq : cov[L (1, 0, 0) w, L (0, 0, 1) w;μ] =
        cov[fun z => At w z + c,
          fun z => e * (Aq w z + nativeSpringActionDeterministic α T (Y w));μ] := by
      unfold covariance
      rw [eA, eQ]
      apply integral_congr_ae
      filter_upwards [hc, hq] with z hz hz'
      rw [hz, hz']
    rw [eq, covariance_const_mul_right, covariance_add_const_left (fI w),
      covariance_add_const_right (eI w)]
    have m :
        cov[At w, Aq w;μ] =
          ∑ t : Fin Lt.length, ∑ i : Fin 7,
            cov[F w t, fun z => ∑ j : Fin (La i).length, E w i j z;μ] :=
      covariance_fun_sum_fun_sum (F_lp w) (br w)
    rw [m]
    have one (t : Fin Lt.length) (i : Fin 7) :
        cov[F w t, fun z => ∑ j : Fin (La i).length, E w i j z;μ] =
          ∑ j : Fin (La i).length, cov[F w t, E w i j;μ] :=
      covariance_fun_sum_right (E_lp w i) (F_lp w t)
    simp_rw [one]
    calc
      _ = e * (W w*∑ t : Fin Lt.length, ∑ i : Fin 7, ∑ j : Fin (La i).length,
        cov[F w t, E w i j;μ]) := by ring
      _ = _ := by simp only [Pterm, Finset.mul_sum]
  have each (t : Fin Lt.length) (i : Fin 7) (j : Fin (La i).length) :
      Integrable (fun w => Pterm w t i j) P ∧ (∫ w, Pterm w t i j ∂P) = 0 :=
    native_spring_actual_clock_term_pair_zero G hα hκ hk hT hK path shifted
      hind hShifted hH a b c p q r hab hbc hsep hpq hqr (Lt.get t) ((La i).get j)
      (Or.inl (Or.inl (native_spring_trap_dark_clock_terms_degree_zero T (Lt.get t)
        (List.get_mem Lt t))))
  have h₁ (t : Fin Lt.length) (i : Fin 7) :
      Integrable (fun w => ∑ j : Fin (La i).length, Pterm w t i j) P :=
    integrable_finsetSum _ (fun j _ => (each t i j).1)
  have h₂ (t : Fin Lt.length) :
      Integrable (fun w => ∑ i : Fin 7, ∑ j : Fin (La i).length, Pterm w t i j) P :=
    integrable_finsetSum _ (fun i _ => h₁ t i)
  have h₃ : Integrable (fun w => ∑ t : Fin Lt.length, ∑ i : Fin 7, ∑ j : Fin (La i).length,
      Pterm w t i j) P := integrable_finsetSum _ (fun t _ => h₂ t)
  change Integrable (fun w => W w * cov[L (1, 0, 0) w, L (0, 0, 1) w;μ]) P ∧
    (∫ w, W w * cov[L (1, 0, 0) w, L (0, 0, 1) w;μ] ∂P) = 0
  simp_rw [eqP]
  refine ⟨h₃.const_mul e, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => h₂ t), mul_eq_zero]
  right
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [integral_finsetSum _ (fun i _ => h₁ t i)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => (each t i j).1)]
  exact Finset.sum_eq_zero (fun j _ => (each t i j).2)

end C173.SpringBridge
