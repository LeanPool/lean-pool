/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call43ConditionalLabelsCandidate
public import LeanPool.C173.C173NativeSpringDarkTrace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Dark Connected -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

/-- The connected four-leg pairing before summing sites. The measure is
the actual original dark marginal (the physical shifted kernel at the
zero observed path); the disconnected self-pair cancels exactly. -/
theorem native_spring_dark_four_leg_connected
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b : Fin 2) (i j : Site) (s t : Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let L := pairLabels G α κ (![0, a, 0, b] : Fin 4 → Fin 2)
      (![i, i, j, j] : Fin 4 → Site) (![s, s, t, t] : Fin 4 → Horizon (H : ℝ))
    let C := darkCovEntry G α κ T s t
    (∫ x, (L x 0 * L x 1) * (L x 2 * L x 3) ∂μ) -
      (∫ x, L x 0 * L x 1 ∂μ) * (∫ x, L x 2 * L x 3 ∂μ) =
      C 0 0 i j * C a b i j + C 0 b i j * C a 0 i j := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
  let A : Fin 4 → Fin 2 := ![0, a, 0, b]
  let I : Fin 4 → Site := ![i, i, j, j]
  let D : Fin 4 → Horizon (H : ℝ) := ![s, s, t, t]
  let L := pairLabels G α κ A I D
  let C := darkCovEntry G α κ T s t
  let c (p q : Fin 4) := darkCovEntry G α κ T (D p) (D q) (A p) (A q) (I p) (I q)
  have h (l : List (Fin 4)) :
      (∫ x, C173.Call29.occurrenceProduct (L x) l ∂μ) =
        C173.Call17.wickFuel (fun _ => 0) c l.length l := by
    have hh := native_pair_conditional_occurrence G hK hα hκ hT path hind hH
      (0 : Call34.BrightPath H) A I D l
    have hm : (fun p : Fin 4 => α ^ (A p).val * ((0 : Call34.BrightPath H) (D p)/16)) =
      fun _ => 0 := by
      funext p
      simp
    change _ = C173.Call17.wickFuel _ c l.length l at hh
    rw [hm] at hh
    exact hh
  have h₄ : (∫ x, (L x 0 * L x 1) * (L x 2 * L x 3) ∂μ) =
      c 0 1 * c 2 3 + c 0 2 * c 1 3 + c 0 3 * c 1 2 := by
    have hh := h [0, 1, 2, 3]
    simp only [C173.Call29.occurrenceProduct, C173.Call17.wickFuel, C173.Call17.chooseOne,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.map_nil, List.map_cons, List.sum_nil,
      List.sum_cons, zero_mul, zero_add, add_zero, mul_one, mul_assoc] at hh ⊢
    simpa only [add_assoc] using hh
  have h₁ : (∫ x, L x 0 * L x 1 ∂μ) = c 0 1 := by
    simpa only [C173.Call29.occurrenceProduct, C173.Call17.wickFuel, C173.Call17.chooseOne,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.map_nil, List.map_cons, List.sum_nil,
      List.sum_cons, zero_mul, zero_add, add_zero, mul_one] using h [0, 1]
  have h₂ : (∫ x, L x 2 * L x 3 ∂μ) = c 2 3 := by
    simpa only [C173.Call29.occurrenceProduct, C173.Call17.wickFuel, C173.Call17.chooseOne,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.map_nil, List.map_cons, List.sum_nil,
      List.sum_cons, zero_mul, zero_add, add_zero, mul_one] using h [2, 3]
  change (∫ x, (L x 0 * L x 1) * (L x 2 * L x 3) ∂μ) -
      (∫ x, L x 0 * L x 1 ∂μ) * (∫ x, L x 2 * L x 3 ∂μ) = _
  rw [h₄, h₁, h₂]
  change c 0 1 * c 2 3 + C 0 0 i j * C a b i j + C 0 b i j * C a 0 i j-c 0 1 * c 2 3 = _
  ring

end C173.SpringBridge
