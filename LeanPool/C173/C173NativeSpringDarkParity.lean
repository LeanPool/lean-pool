/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkConnected
import Lean.Elab.Tactic.Omega

/-! # C173 Native Spring Dark Parity -/

public section
noncomputable section
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

private theorem zero_mean_wick_odd {I : Type} (C : I → I → ℝ) (n : ℕ) (l : List I)
    (ho : l.length % 2 = 1) :
    C173.Call17.wickFuel (fun _ => 0) C n l = 0 := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => cases ho
    | cons a as => rfl
  | succ n ih =>
    cases l with
    | nil => cases ho
    | cons a as =>
      simp only [C173.Call17.wickFuel, zero_mul, zero_add]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hl := C173.Call17.chooseOne_length as p hp
      have hpO : p.2.length % 2 = 1 := by
        simp only [List.length_cons] at ho
        omega
      rw [ih p.2 hpO, mul_zero]

/-- Odd occurrence moments vanish on the actual original dark path
law, at arbitrary true dates and with either physical stiffness flag.
Thus the odd/even covariance in the translated action vanishes
before any original time integrals are taken. -/
theorem native_spring_dark_odd_occurrences
    {Ω : Type*} {L : Type} [MeasurableSpace Ω] [Finite L]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (t : L → Horizon (H : ℝ)) (l : List L)
    (ho : l.length % 2 = 1) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    (∫ x, Call29.occurrenceProduct (pairLabels G α κ a i t x) l ∂μ) = 0 := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have E := native_pair_conditional_occurrence G hK hα hκ hT path hind hH
    (0 : Call34.BrightPath H) a i t l
  have hm : (fun p : L => α ^ (a p).val * ((0 : Call34.BrightPath H) (t p)/16)) = fun _ => 0 := by
    funext p
    simp
  dsimp only at E
  rw [hm] at E
  exact E.trans (zero_mean_wick_odd _ _ _ ho)

end C173.SpringBridge
