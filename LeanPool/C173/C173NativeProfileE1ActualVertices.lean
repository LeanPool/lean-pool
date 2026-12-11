/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1MomentAlgebra
public import LeanPool.C173.C173Call43ConditionalLabelsCandidate
public import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.Ring

/-! # Native conditional single-site insertions in the first quartic score -/
@[expose] public section
noncomputable section

open Matrix MeasureTheory
open scoped NNReal
namespace C173.Call47
open Call38 Pathwise
open StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private theorem label_zero (G : PairGraph) (α k : ℝ) {H : ℝ}
    (i : Site) (t : Horizon H) (x : StatePath Site H) :
    Call43.pairLabels G α k (id : Fin 2 → Fin 2) (fun _ ↦ i) (fun _ ↦ t) x 0 =
      x t i := by
  change (((pairStiffness G α k)^((0 : Fin 2).val)) *ᵥ x t) i = _
  simp

private theorem label_one (G : PairGraph) (α k : ℝ) {H : ℝ}
    (i : Site) (t : Horizon H) (x : StatePath Site H) :
    Call43.pairLabels G α k (id : Fin 2 → Fin 2) (fun _ ↦ i) (fun _ ↦ t) x 1 =
      (pairStiffness G α k *ᵥ x t) i := by
  change (((pairStiffness G α k)^((1 : Fin 2).val)) *ᵥ x t) i = _
  simp

/-- The original square, quartic and transformed force insertions have
the exact Wick means at every actual conditioned readout and time.
Repeated site labels are distinct Wick occurrences. -/
theorem nativeProfile_E1_vertex_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (i : Site) (t : Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let m := y t / 16
    let v := nativeProfileDarkVariance α k T
    let w := (15/16)*T
    (∫ x, (x t i)^2 ∂μ) = m^2+v ∧
    (∫ x, (x t i)^4 ∂μ) = m^4+6*v*m^2+3*v^2 ∧
    (∫ x, (x t i)^3*(pairStiffness G α k *ᵥ x t) i ∂μ) =
      α*m^4+3*(α*v+w)*m^2+3*v*w := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let m := y t / 16
  let v := nativeProfileDarkVariance α k T
  let w := (15/16)*T
  let C (a b : Fin 2) := darkCovEntry G α k T t.val t.val a b i i
  have hK : (pairStiffness G α k).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hk
  have h00 : C 0 0 = v := nativeProfileDarkDiagonal00 G α k T t.val i
  have h01 : C 0 1 = w := nativeProfileDarkDiagonal01 G hα hk t.val i
  have hWick (xs : List (Fin 2)) :=
    Call43.native_pair_conditional_occurrence G hK hα hk hT path hind hH y
      (id : Fin 2 → Fin 2) (fun _ ↦ i) (fun _ ↦ t) xs
  change (∫ x, (x t i)^2 ∂μ) = m^2+v ∧
    (∫ x, (x t i)^4 ∂μ) = m^4+6*v*m^2+3*v^2 ∧
    (∫ x, (x t i)^3*(pairStiffness G α k *ᵥ x t) i ∂μ) =
      α*m^4+3*(α*v+w)*m^2+3*v*w
  refine ⟨?_,?_,?_⟩
  · have h := hWick [0,0]
    change (∫ x, Call29.occurrenceProduct
      (Call43.pairLabels G α k id (fun _ ↦ i) (fun _ ↦ t) x) [0,0] ∂μ) =
      Call17.wickFuel (fun a : Fin 2 ↦ α^a.val*m) C 2 [0,0] at h
    simp only [Call29.occurrenceProduct, label_zero,mul_one, ← pow_two] at h
    rw [h]
    simp [Call17.wickFuel, Call17.chooseOne,h00]
    ring
  · have h := hWick [0,0,0,0]
    change (∫ x, Call29.occurrenceProduct
      (Call43.pairLabels G α k id (fun _ ↦ i) (fun _ ↦ t) x) [0,0,0,0] ∂μ) =
      Call17.wickFuel (fun a : Fin 2 ↦ α^a.val*m) C 4 [0,0,0,0] at h
    simp only [Call29.occurrenceProduct, label_zero,mul_one] at h
    rw [show (fun x : StatePath Site H ↦ (x t i)^4) =
      (fun x ↦ x t i*(x t i*(x t i*x t i))) from funext fun _ ↦ by ring, h]
    simp [Call17.wickFuel, Call17.chooseOne,h00]
    ring
  · have h := hWick [0,0,0,1]
    change (∫ x, Call29.occurrenceProduct
      (Call43.pairLabels G α k id (fun _ ↦ i) (fun _ ↦ t) x) [0,0,0,1] ∂μ) =
      Call17.wickFuel (fun a : Fin 2 ↦ α^a.val*m) C 4 [0,0,0,1] at h
    simp only [Call29.occurrenceProduct, label_zero,label_one,mul_one] at h
    rw [show (fun x : StatePath Site H ↦ (x t i)^3*(pairStiffness G α k *ᵥ x t) i) =
      (fun x ↦ x t i*(x t i*(x t i*(pairStiffness G α k *ᵥ x t) i))) from funext fun _ ↦ by ring, h]
    simp [Call17.wickFuel, Call17.chooseOne,h00,h01]
    ring

end C173.Call47
