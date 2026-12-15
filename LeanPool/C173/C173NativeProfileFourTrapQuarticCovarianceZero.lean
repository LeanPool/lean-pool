/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringTrapDarkClockTable
public import LeanPool.C173.C173NativeProfileFourClockCovarianceZero
public import LeanPool.C173.C173NativeSpringActualSevenVarianceRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Four-probe nullity of the native mixed physical action covariance -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call47 C173.Hierarchy
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private theorem four_mixed_trap_clock_list_sum {A : Type*} (f : A → ℝ) (l : List A) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    change f x + (l.map f).sum = ∑ i : Fin (l.length + 1), f ((x::l).get i)
    rw [Fin.sum_univ_succ]
    simpa only [List.get_cons_zero, List.get_cons_succ'] using congrArg (f x+·) ih

/-- The two original mixed physical action slopes, translated by the true
bright state, have dark covariance on at most two original measured clock
slots. The materialized covariances of every one of the 3-by-seven row groups
are annihilated by the four independent OU bridge probes. -/
theorem nativeProfile_four_probe_actual_trap_quartic_covariance_zero
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hK : (pairStiffness G α k).PosDef)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hShifted : shifted.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j) :
    let ν := homogeneousObservedLaw (H := H) path
    let W := nativeProfileFourBridgeProbe α a b c
    let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
      (0 : Call34.BrightPath H)
    let L (d : NativeGraphParams) (y : Call34.BrightPath H) (z : StatePath Site H) :=
      nativeGraphActionSlope (pairSimpleGraph G) H.coe_nonneg (z + Call34.brightLift y)
        (harmonicGraphMatrix (pairSimpleGraph G) α k) T (α, k, 0) d
    NativeProbeZero ν W (fun y ↦ cov[L (1, 0, 0) y, L (0, 0, 1) y;μ]) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α k
  let D := P'.map (Call34.darkProject ∘ shifted.stateSegment H)
  let μ := Call34.shiftedDarkKernel D (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT shifted hShifted hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α k 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let ν := homogeneousObservedLaw (H := H) path
  let W := nativeProfileFourBridgeProbe α a b c
  let L (d : NativeGraphParams) (w : Call34.BrightPath H) (z : StatePath Site H) :=
    nativeGraphActionSlope Γ H.coe_nonneg (z + Call34.brightLift w) K T (α, k, 0) d
  let Lt := nativeSpringTrapDarkClockTerms T
  let La (i : Fin 7) := nativeSpringRowClockTerms α T i
  let F (w : Call34.BrightPath H) (i : Fin Lt.length) := nativeSpringClockTermValue G α k w
    (Lt.get i)
  let E (w : Call34.BrightPath H) (i : Fin 7) (j : Fin (La i).length) :=
    nativeSpringClockTermValue G α k w ((La i).get j)
  let At (w : Call34.BrightPath H) (z : StatePath Site H) := ∑ i : Fin Lt.length, F w i z
  let Aq (w : Call34.BrightPath H) (z : StatePath Site H) :=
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
  have trap (w : Call34.BrightPath H) : ∃ c : ℝ, L (1, 0, 0) w =ᵐ[μ] fun z => At w z + c := by
    let m (t : ℝ) := nativeSpringExtendedBright w t
    let t₀ := 16 * (H : ℝ)/2-(16 * m 0 ^ 2 + 16 * m H ^ 2)/(4 * T)-
      (∫ t in 0..(H : ℝ), (16 * α * m t ^ 2))/(2 * T)
    refine ⟨t₀, ?_⟩
    filter_upwards [hZ] with z hz
    have h := native_spring_trap_slope_split G α k T z w hz
    change L (1, 0, 0) w z =
      nativeProfileTrapAction K T z-(16 * m 0 ^ 2 + 16 * m H ^ 2)/(4 * T)-
        (∫ t in 0..(H : ℝ), (16 * α * m t ^ 2))/(2 * T) at h
    have h' : nativeProfileTrapAction K T z = 16 * (H : ℝ)/2 + At w z := by
      rw [← eK, native_spring_actual_trap_dark_clock_table G α k T w z]
      unfold At
      rw [four_mixed_trap_clock_list_sum]
    rw [h, h']
    dsimp only [t₀]
    ring
  have quartic (w : Call34.BrightPath H) :
      L (0, 0, 1) w =ᵐ[μ] fun z => e * (Aq w z + nativeSpringActionDeterministic α T w) := by
    filter_upwards [hZ] with z hz
    have h := nativeProfile_quartic_slope_eq_neg_action G α k hT (z + Call34.brightLift w)
    change L (0, 0, 1) w z = -physicalActionA K T H
      (extendPath H.coe_nonneg (z + Call34.brightLift w)) at h
    have eq (i : Fin 7) :
        nativeSpringSevenActionComponents G α k T w i z =
          ∑ j : Fin (La i).length, E w i j z :=
      (native_spring_seven_component_eq_row_clock_terms G α k T w i z).trans
        (four_mixed_trap_clock_list_sum (fun v => nativeSpringClockTermValue G α k w v z) (La i))
    rw [h, ← eK]
    have eA := native_spring_translated_action_seven_sum G α k hT z w hz
    simp only [eq] at eA
    have hn : 8 * T ≠ 0 := by positivity
    calc
      _ = e * (8 * T * physicalActionA (pairStiffness G α k) T H
          (extendPath H.coe_nonneg (z + Call34.brightLift w))) := by
        dsimp only [e]
        rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      _ = _ := by
        rw [eA]
        exact congrArg (e*·) (add_comm _ _)
  have F_lp (w : Call34.BrightPath H) (i : Fin Lt.length) : MemLp (F w i) 2 μ :=
    (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT shifted
      hShifted hH w (Lt.get i) (Lt.get i)).1
  have E_lp (w : Call34.BrightPath H) (i : Fin 7) (j : Fin (La i).length) : MemLp (E w i j) 2 μ :=
    (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT shifted
      hShifted hH w ((La i).get j) ((La i).get j)).1
  have br (w : Call34.BrightPath H) (i : Fin 7) : MemLp (fun z => ∑ j : Fin (La i).length, E
    w i j z) 2 μ :=
    memLp_finsetSum _ (fun j _ => E_lp w i j)
  have fI (w : Call34.BrightPath H) : Integrable (At w) μ :=
    (memLp_finsetSum Finset.univ (fun i _ => F_lp w i)).integrable (by norm_num)
  have eI (w : Call34.BrightPath H) : Integrable (Aq w) μ :=
    (memLp_finsetSum Finset.univ (fun i _ => br w i)).integrable (by norm_num)
  have eqCov (w : Call34.BrightPath H) : cov[L (1, 0, 0) w, L (0, 0, 1) w;μ] =
      e*∑ t : Fin Lt.length, ∑ i : Fin 7, ∑ j : Fin (La i).length, cov[F w t, E w i j;μ] := by
    obtain ⟨c, hc⟩ := trap w
    have hq := quartic w
    have eA : (∫ z, L (1, 0, 0) w z ∂μ) = ∫ z, At w z + c ∂μ := integral_congr_ae hc
    have eQ : (∫ z, L (0, 0, 1) w z ∂μ) =
        ∫ z, e * (Aq w z + nativeSpringActionDeterministic α T w) ∂μ := integral_congr_ae hq
    have eq : cov[L (1, 0, 0) w, L (0, 0, 1) w;μ] =
        cov[fun z => At w z + c,
          fun z => e * (Aq w z + nativeSpringActionDeterministic α T w);μ] := by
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
  have hz (t : Fin Lt.length) (i : Fin 7) (j : Fin (La i).length) :
      NativeProbeZero ν W (fun y ↦ cov[F y t, E y i j;μ]) :=
    nativeProfile_four_probe_actual_clock_covariance_zero G hα hκ hk hT hK path shifted hind
      hShifted hH
      a b c hab hbc hsep (Lt.get t) ((La i).get j)
  have hz' : NativeProbeZero ν W (fun y ↦
      ∑ t : Fin Lt.length, ∑ i : Fin 7, ∑ j : Fin (La i).length, cov[F y t, E y i j;μ]) :=
    NativeProbeZero.finset_sum _ _ (fun t _ ↦ NativeProbeZero.finset_sum _ _
      (fun i _ ↦ NativeProbeZero.finset_sum _ _ (fun j _ ↦ hz t i j)))
  exact (hz'.const_mul e).ae_congr (Eventually.of_forall fun y ↦ (eqCov y).symm)

end C173.SpringBridge
