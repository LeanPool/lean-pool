/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckVertex
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckFermionFirst
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckFermionSecond
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckFermionThird
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckFermionFourth
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckPhotonFirst
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckPhotonSecond
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckPhotonThird
public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheckPhotonFourth

/-! # Closed-loop contractions of total order five -/

@[expose] public section

namespace QED.GradedProof.X0

open QED.WickModel (Params Contraction ExternalsAttached VerticesConnected loopCount FermionLine
  PhotonLine Line)
open QED.TwoLoop.Enumeration (withSigmaK mem_withSigmaK IsInvolK lineData reachE
  verticesConnected_iff le_sum_order filter_order_eq_five_one filter_order_eq_five_two
  filter_order_eq_five_three filter_order_eq_five_four filter_order_eq_five_five
  kindsGgC invs_ggC_invol invs_ggC_complete kindsGCg invs_gCg_invol invs_gCg_complete kindsCgg
  invs_Cgg_invol invs_Cgg_complete kindsGggf invs_gggf_invol invs_gggf_complete kindsGgfg
  invs_ggfg_invol invs_ggfg_complete kindsGfgg invs_gfgg_invol invs_gfgg_complete kindsFggg
  invs_fggg_invol invs_fggg_complete kindsGggp invs_gggp_invol invs_gggp_complete kindsGgpg
  invs_ggpg_invol invs_ggpg_complete kindsGpgg invs_gpgg_invol invs_gpgg_complete kindsPggg
  invs_pggg_invol invs_pggg_complete involutionsGgC involutionsGCg involutionsCgg involutionsGggf
    involutionsGgfg involutionsGfgg
  involutionsFggg involutionsGggp involutionsGgpg involutionsGpgg involutionsPggg)

/-- **Every one-loop contraction of order `5` with a closed fermion loop passes
`ClosedCrit`.** -/
theorem closedCrit_of_order_five {N : ℕ} (κ : Fin N → Wick.VertexKind) (C : Contraction 1 1 κ)
    (h5 : ∑ t, (κ t).order = 5) (hA : ExternalsAttached C) (hV : VerticesConnected C)
    (hL : loopCount C = 1) (hcyc : ¬ ∀ x, Equiv.Perm.SameCycle C.val.1 x (.inl 0)) :
    ClosedCrit C := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at h5
    · exact h
  have h3 := QED.TwoLoop.LoopBoundTwo.two_mul_loopCount_add_eq hA hV hN
  rw [hL] at h3
  have hle := le_sum_order κ
  have hmem : κ ∈ (Finset.univ : Finset (Fin N → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 5) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩
  obtain rfl | rfl | rfl | rfl | rfl : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
  · rw [filter_order_eq_five_one] at hmem
    simp at hmem
  · rw [filter_order_eq_five_two] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
  · rw [filter_order_eq_five_three] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedCrit_of_check invs_ggC_complete closedCheck_ggC C hA hcyc hV
    · exact closedCrit_of_check invs_gCg_complete closedCheck_gCg C hA hcyc hV
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact closedCrit_of_check invs_Cgg_complete closedCheck_Cgg C hA hcyc hV
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
  · rw [filter_order_eq_five_four] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedCrit_of_check invs_gggf_complete closedCheck_gggf C hA hcyc hV
    · exact closedCrit_of_check invs_gggp_complete closedCheck_gggp C hA hcyc hV
    · exact closedCrit_of_check invs_ggfg_complete closedCheck_ggfg C hA hcyc hV
    · exact closedCrit_of_check invs_ggpg_complete closedCheck_ggpg C hA hcyc hV
    · exact closedCrit_of_check invs_gfgg_complete closedCheck_gfgg C hA hcyc hV
    · exact closedCrit_of_check invs_gpgg_complete closedCheck_gpgg C hA hcyc hV
    · exact closedCrit_of_check invs_fggg_complete closedCheck_fggg C hA hcyc hV
    · exact closedCrit_of_check invs_pggg_complete closedCheck_pggg C hA hcyc hV
  · rw [filter_order_eq_five_five] at hmem
    rw [Finset.mem_singleton.mp hmem] at h3
    exact absurd h3 (by decide)

/-- **`OneLoopGoal` under the block hypotheses of (X₀).** -/
theorem oneLoopGoal (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : QED.Graded.Counterterms F) (rep : F → F) (hε : 0 < P.ε)
    (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hD : ∀ f, D.d₁ f 0 = D.d₁ (rep f) 0 ∧ D.d₂ f 0 = D.d₂ (rep f) 0 ∧
      D.dm f 0 = D.dm (rep f) 0) :
    OneLoopGoal P Φ D := by
  intro N κ C h5 hA hV hL pOut pIn kIn _ αOut βIn μ
  by_cases hcyc : ∀ x, Equiv.Perm.SameCycle C.val.1 x (.inl 0)
  · exact jointEnergyFirstIntegrable_openCt_five P Φ D hε κ C h5 hA hV hL hcyc pOut pIn kIn αOut
      βIn μ
  obtain ⟨h1, h2, h3, h4, h5'⟩ := closedCrit_of_order_five κ C h5 hA hV hL hcyc
  have hC : ClosedShape C (zOf C) :=
    ⟨isZ_zOf_apply C, fun t ht => not_not.mp ht, h1⟩
  exact jointEnergyFirstIntegrable_closedOne P Φ D rep hrep hPV₁ hPV₂ hD hε C hC hL h2 h3 h4 h5'
    pOut pIn kIn αOut βIn μ

end QED.GradedProof.X0

end
