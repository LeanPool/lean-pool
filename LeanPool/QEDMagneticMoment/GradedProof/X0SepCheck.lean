/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.X0SepCheckFirst
public import LeanPool.QEDMagneticMoment.GradedProof.X0SepCheckSecond

/-!
# (X₀): the kernel check for the separated contractions with closed loops

Helper level for the Phase 5 Stage 2 goal (X₀)
`QED.Graded.jointEnergyFirstIntegrable_connectedPart_five` (decision D-57), part A of
`TwoLoopClosedGoal`. For each of the fifteen normal-form fermion pairings with a closed loop and
an attached external fermion (`stdList0` without the open line, and `stdList1`), every attached
connected contraction whose two loops share no line passes `SepClosedCrit` (one kernel
evaluation per pairing, `decide +kernel`; peak memory about 5.4 GB including the imports). So
these contractions satisfy (T₉′) (`jointEnergyFirstIntegrable_std_sep`).
-/

@[expose] public section

namespace QED.GradedProof.X0

open QED.Graded
open QED.WickModel (Params Contraction ExternalsAttached VerticesConnected loopCount)
open QED.TwoLoop.Enumeration (gauges stdList stdList0 stdList1 stdList2 stdList3
  verticesConnected_iff mem_withSigma)

variable {F : Type} [Fintype F] [DecidableEq F]

theorem stdList_inl : ∀ σ ∈ stdList2 ++ stdList3, σ (.inl 0) = .inl 0 := by decide +kernel

theorem sepCheck_std : SepCheck stdList := by
  intro σ hσ h0
  simp only [stdList, List.mem_append] at hσ
  rcases hσ with ((hσ | hσ) | hσ) | hσ
  · exact sepCheck₀ σ hσ h0
  · exact sepCheck₁ σ hσ h0
  · exact absurd (stdList_inl σ (List.mem_append_left _ hσ)) h0
  · exact absurd (stdList_inl σ (List.mem_append_right _ hσ)) h0

/-- **(X₀) for the normal-form separated contractions with a closed loop.** -/
theorem jointEnergyFirstIntegrable_std_sep (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) (rep : F → F) (hε : 0 < P.ε) (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (C : Contraction 1 1 (gauges 5)) (hstd : C.val.1 ∈ stdList) (hA : ExternalsAttached C)
    (hV : VerticesConnected C) (hcyc : ¬ ∀ x, Equiv.Perm.SameCycle C.val.1 x (.inl 0))
    (hF : SepLines C) (pOut pIn kIn : Fin 1 → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C)
      (integrand P Φ D C 0 pOut pIn kIn αOut βIn μ) :=
  jointEnergyFirstIntegrable_of_sepClosedCrit P Φ D rep hrep hPV₁ hPV₂ hε gauges5 C
    (loopCount_gauges_five hA hV) hF
    (sepCheck_std C.val.1 hstd (hA.1 0 0) hcyc C (mem_withSigma C) (hA.2 0 0)
      ((verticesConnected_iff C).mp hV) hF) pOut pIn kIn αOut βIn μ

end QED.GradedProof.X0

end
