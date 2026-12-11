/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1VertexFubini
import Mathlib.Tactic.Ring

/-! # Original trap-score transformed quadratic vertex -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
namespace C173.Call47
open Call38 Call40 Call44 Pathwise
open StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

/-- The conditional transformed quadratic of the original trap score is
`αm²+15T/16` on every physical path fibre and clock placement. -/
theorem nativeProfile_E2_force_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (i : Site) (t : Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    (∫ x, x t i * (pairStiffness G α k *ᵥ x t) i ∂μ) = α*(y t/16)^2+(15/16)*T := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let L := Call43.pairLabels G α k (id : Fin 2 → Fin 2) (fun _ ↦ i) (fun _ ↦ t)
  let m := y t / 16
  let C (a b : Fin 2) := darkCovEntry G α k T t.val t.val a b i i
  have hK : (pairStiffness G α k).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hk
  have h0 (x : StatePath Site H) : L x 0 = x t i := by
    change (((pairStiffness G α k)^((0 : Fin 2).val)) *ᵥ x t) i = _
    simp
  have h1 (x : StatePath Site H) : L x 1 = (pairStiffness G α k *ᵥ x t) i := by
    change (((pairStiffness G α k)^((1 : Fin 2).val)) *ᵥ x t) i = _
    simp
  have hC : C 0 1 = (15/16)*T := nativeProfileDarkDiagonal01 G hα hk t.val i
  have h := Call43.native_pair_conditional_occurrence G hK hα hk hT path hind hH y
    (id : Fin 2 → Fin 2) (fun _ ↦ i) (fun _ ↦ t) [0,1]
  change (∫ x, Call29.occurrenceProduct (L x) [0,1] ∂μ) =
    Call17.wickFuel (fun a : Fin 2 ↦ α^a.val*m) C 2 [0,1] at h
  simp only [Call29.occurrenceProduct,mul_one,h0,h1] at h
  change (∫ x, x t i * (pairStiffness G α k *ᵥ x t) i ∂μ) = α*m^2+(15/16)*T
  rw [h]
  simp [Call17.wickFuel,Call17.chooseOne,hC]
  ring

end C173.Call47
