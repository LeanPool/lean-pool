/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSevenClockIdentity
public import LeanPool.C173.C173NativeSpringClockTermCovarianceSiteSum
public import LeanPool.C173.C173NativeSpringDarkSupport
import Mathlib.Tactic.Positivity

/-! # C173 Native Spring Actual Seven Variance Rows -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

private theorem row_variance_list_map_sum {A : Type*} (f : A → ℝ) (l : List A) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    change f x + (l.map f).sum = ∑ i : Fin (l.length + 1), f ((x::l).get i)
    rw [Fin.sum_univ_succ]
    simpa only [List.get_cons_zero, List.get_cons_succ'] using congrArg (f x+·) ih

/-- Exact variance of the entire original quartic A under the native
fixed dark law after bright translation, expressed as the genuine
sum of 49 row covariances with the literal physical (8T)^2 unit.
All seven rows are L² on the actual law, with no supplied moments. -/
theorem native_spring_native_dark_translated_A_variance_rows
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ}
    (hK : (pairStiffness G α k).PosDef) (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let A (z : StatePath Site H) := physicalActionA (pairStiffness G α k) T H
      (extendPath H.coe_nonneg (z + Call34.brightLift y))
    let S := nativeSpringSevenActionComponents G α k T y
    (∀ i : Fin 7, MemLp (S i) 2 μ) ∧
      Var[A;μ] = (∑ i : Fin 7, ∑ j : Fin 7, cov[S i, S j;μ])/(8 * T) ^ 2 := by
  let D := P.map (Call34.darkProject ∘ path.stateSegment H)
  let μ := Call34.shiftedDarkKernel D (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α k 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let A (z : StatePath Site H) := physicalActionA (pairStiffness G α k) T H
    (extendPath H.coe_nonneg (z + Call34.brightLift y))
  let S := nativeSpringSevenActionComponents G α k T y
  let B (z : StatePath Site H) := ∑ i : Fin 7, S i z
  have hD := native_spring_dark_support_and_translation (path.stateSegment H)
    (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))
  have hz : ∀ᵐ z ∂μ, ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0 := by
    change ∀ᵐ z ∂Call34.shiftedDarkKernel D (0 : Call34.BrightPath H),
      ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0
    rw [hD.1]
    exact hD.2
  have row (i : Fin 7) : MemLp (S i) 2 μ := by
    let L := nativeSpringRowClockTerms α T i
    let F (j : Fin L.length) := nativeSpringClockTermValue G α k y (L.get j)
    have each (j : Fin L.length) : MemLp (F j) 2 μ :=
      (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT path hind hH y
        (L.get j) (L.get j)).1
    have E : S i = fun z => ∑ j : Fin L.length, F j z := by
      funext z
      exact (native_spring_seven_component_eq_row_clock_terms G α k T y i z).trans
        (row_variance_list_map_sum (fun v => nativeSpringClockTermValue G α k y v z) L)
    rw [E]
    exact memLp_finsetSum _ (fun j _ => each j)
  have hB : MemLp B 2 μ := memLp_finsetSum _ (fun i _ => row i)
  let C := nativeSpringActionDeterministic α T y
  have hA : (8 * T) • A =ᵐ[μ] fun z => B z + C := by
    filter_upwards [hz] with z hz
    change 8 * T * A z = B z + C
    have e := native_spring_translated_action_seven_sum G α k hT z y hz
    change 8 * T * A z = C + B z at e
    exact e.trans (add_comm _ _)
  have E := variance_congr hA
  rw [variance_smul, variance_add_const hB.aestronglyMeasurable] at E
  change (8 * T) ^ 2 * Var[A;μ] = Var[fun z => ∑ i : Fin 7, S i z;μ] at E
  rw [variance_fun_sum row] at E
  change (∀ i : Fin 7, MemLp (S i) 2 μ) ∧
    Var[A;μ] = (∑ i : Fin 7, ∑ j : Fin 7, cov[S i, S j;μ])/(8 * T) ^ 2
  refine ⟨row, (eq_div_iff ?_).2 ?_⟩
  · positivity
  · exact (mul_comm _ _).trans E

end C173.SpringBridge
