/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringCommonSecondLog
public import LeanPool.C173.C173NativeSpringRegularClock
public import LeanPool.C173.C173Call43ConditionalLabelsCandidate
public import LeanPool.C173.C173NativeProfileE1VertexFubini
public import LeanPool.C173.C173NativeProfileE1ActionIntegral
public import LeanPool.C173.C173NativeProfileE1MomentAlgebra
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Sextic Remainder -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call47 C173.Call38 C173.Call40 C173.Call43 C173.Call44
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

/-- Actual native sixth moment in the canonical translated dark kernel,
at the same native stationary time and unweighted observed coordinate. -/
theorem native_spring_sextic_vertex_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (i : Site) (t : Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let m := y t / 16
    let v := nativeProfileDarkVariance α κ T
    (∫ x, (x t i) ^ 6 ∂μ) = m ^ 6 + 15 * v * m ^ 4 + 45 * v ^ 2 * m ^ 2 + 15 * v ^ 3 := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let m := y t/16
  let v := nativeProfileDarkVariance α κ T
  have hK : (pairStiffness G α κ).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ
  have hw := native_pair_conditional_occurrence G hK hα hκ hT path hind hH y
    (fun _ : Unit => 0) (fun _ => i) (fun _ => t) [(), (), (), (), (), ()]
  have he (x : StatePath Site H) : pairLabels G α κ (fun _ : Unit => 0) (fun _ => i)
      (fun _ => t) x () = x t i := by
    change ((pairStiffness G α κ) ^ ((0 : Fin 2).val) *ᵥ x t) i = _
    simp
  change (∫ x, Call29.occurrenceProduct
      (pairLabels G α κ (fun _ : Unit => 0) (fun _ => i) (fun _ => t) x) [(), (), (), (),
        (), ()] ∂μ)
    = Call17.wickFuel (fun _ : Unit => α ^ ((0 : Fin 2).val) * m)
      (fun _ _ => darkCovEntry G α κ T t t 0 0 i i) 6 [(), (), (), (), (), ()] at hw
  have cv : darkCovEntry G α κ T t t 0 0 i i = v := nativeProfileDarkDiagonal00 G α κ T t i
  simp only [Call29.occurrenceProduct, he, mul_one, cv, Fin.val_zero, pow_zero, one_mul] at hw
  have e (x : StatePath Site H) : (x t i) ^ 6 =
      x t i * (x t i * (x t i * (x t i * (x t i * x t i)))) := by ring
  change (∫ x, (x t i) ^ 6 ∂μ) = _
  simp_rw [e]
  rw [hw]
  simp only [Call17.wickFuel, Call17.chooseOne, List.map_nil, List.map_cons, List.sum_nil,
    List.sum_cons, add_zero, mul_one]
  ring

/-- The actual quadratic path action (B) has a posterior mean in
the span of three true one-clock powers and the constant time mass.
This is the exact single-slot remainder of the native second log
coefficient; no two-time kernel is hidden in it. -/
theorem native_spring_sextic_action_one_slot
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let v := nativeProfileDarkVariance α κ T
    let τ := ∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂vertexTimeMeasure H .sextic
    (∫ x, physicalActionB T H (extendPath H.coe_nonneg x) ∂μ) =
      (4/T) * (nativeProfileReadoutPower y 6/16 ^ 6+
        (15 * v/16 ^ 4) * nativeProfileReadoutPower y 4+
        (45 * v ^ 2/16 ^ 2) * nativeProfileReadoutPower y 2 + 15 * v ^ 3 * τ) := by
  let K := pairStiffness G α κ
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let ν := vertexTimeMeasure H .sextic
  let v := nativeProfileDarkVariance α κ T
  let τ := ∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂ν
  let _ : IsFiniteMeasure ν := vertex_time_finite H .sextic
  have hK : K.PosDef := by
    change (pairStiffness G α κ).PosDef
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ
  let f (n : ℕ) (t : Horizon (H : ℝ)) := (y t) ^ n
  have fI (n : ℕ) : Integrable (f n) ν :=
    (y.continuous.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (nativeProfile_vertexContribution_integral K hK hT path hind hH y .sextic).2
  have h0 : (∫ x, physicalActionB T H (extendPath H.coe_nonneg x) ∂μ) =
      (1/(4 * T))*∑ i : Site, ∫ t, ∫ x, (x t i) ^ 6 ∂μ ∂ν := by
    simp_rw [physical_quadratic_action_vertex K T]
    simpa only [vertexWeight, vertexValue, one_div] using h
  have e (i : Site) (t : Horizon (H : ℝ)) :
      (∫ x, (x t i) ^ 6 ∂μ) =
        (1/16 ^ 6) * f 6 t + (15 * v/16 ^ 4) * f 4 t + (45 * v ^ 2/16 ^ 2) * f 2 t + 15 * v
          ^ 3 := by
    rw [native_spring_sextic_vertex_mean G hα hκ hT path hind hH y i t]
    dsimp only [f, v]
    simp only [div_pow]
    ring
  have hf (i : Site) : (∫ t, ∫ x, (x t i) ^ 6 ∂μ ∂ν) =
      nativeProfileReadoutPower y 6/16 ^ 6 + (15 * v/16 ^ 4) * nativeProfileReadoutPower y 4+
        (45 * v ^ 2/16 ^ 2) * nativeProfileReadoutPower y 2 + 15 * v ^ 3 * τ := by
    simp_rw [e i]
    let a (t : Horizon (H : ℝ)) := (1/16 ^ 6) * f 6 t
    let b (t : Horizon (H : ℝ)) := (15 * v/16 ^ 4) * f 4 t
    let c (t : Horizon (H : ℝ)) := (45 * v ^ 2/16 ^ 2) * f 2 t
    let d (_ : Horizon (H : ℝ)) := 15 * v ^ 3
    have hA : Integrable a ν := (fI 6).const_mul _
    have hB : Integrable b ν := (fI 4).const_mul _
    have hC : Integrable c ν := (fI 2).const_mul _
    have hD : Integrable d ν := integrable_const _
    change (∫ t, (a + b + c + d) t ∂ν) = _
    have ADD₁ : (∫ t, (a + b + c + d) t ∂ν) = (∫ t, (a + b + c) t ∂ν)+∫ t, d t ∂ν :=
      integral_add ((hA.add hB).add hC) hD
    have ADD₂ : (∫ t, (a + b + c) t ∂ν) = (∫ t, (a + b) t ∂ν)+∫ t, c t ∂ν :=
      integral_add (hA.add hB) hC
    have ADD₃ : (∫ t, (a + b) t ∂ν) = (∫ t, a t ∂ν)+∫ t, b t ∂ν := integral_add hA hB
    rw [ADD₁, ADD₂, ADD₃]
    have E (n : ℕ) : (∫ t, f n t ∂ν) = nativeProfileReadoutPower y n := rfl
    simp only [a, b, c, d, integral_const_mul, E, τ, integral_const, smul_eq_mul, mul_one,
      div_eq_mul_inv, one_mul]
    ring
  change (∫ x, physicalActionB T H (extendPath H.coe_nonneg x) ∂μ) = _
  rw [h0]
  simp_rw [hf]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end C173.SpringBridge
