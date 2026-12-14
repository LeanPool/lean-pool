/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.FullWalk
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.RestorationBounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Cost
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import Mathlib.Tactic.Linarith

/-! The two-sided estimate on the ordinary minimum from y:top and y:key (pl:4869). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Apply the restoration inequality to an ordinary minimizing full walk, represented as an
undisturbed option at the central cut. -/
theorem splice_minimum_drop (μ : PtNorm 1) (t : ℝ) {L d : ℕ} (hL : 1 ≤ L)
    (pr pf : LayerProblem) (J : Cls) (ω ωf : RSample) {i : ℕ} (hi : i < pr.m)
    (A : FullWalk L pr.m) {m Q gain errUp errDown ξ : ℝ}
    (hQ : 0 ≤ Q) (hξ : 0 ≤ ξ) (huQ : errUp ≤ Q) (hdQ : errDown ≤ Q)
    (hopt : IsLexOptimal μ t L pr J ω A) (hM : levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (hupper : ∃ U : FullWalk L pr.m,
      fullValue μ t L pr J (primaryField ω) U ≤ ((m - gain + errUp : ℝ) : EReal))
    (hkey : ∀ W : OptionWalk L d pr.m i ⟨none, false, false⟩,
      optionValue μ t L d pr J (primaryField ω) (auxField ω) W ≤
        ((m - gain + Q : ℝ) : EReal) →
      ∃ (l : Cls) (n : ℝ) (R : FullWalk L pf.m),
        levelMin μ t L pf l (primaryField ωf) = (n : EReal) ∧
        fullValue μ t L pf l (primaryField ωf) R + (m : EReal) +
          (((if l = J then 0 else ξ / 2) * Q - errDown : ℝ) : EReal) ≤
          levelMin μ t L pf l (primaryField ωf) +
          optionValue μ t L d pr J (primaryField ω) (auxField ω) W + (gain : EReal)) :
    |(levelMin μ t L pr J (primaryField ω)).toReal - (m - gain)| ≤ Q := by
  let M := levelMin μ t L pr J (primaryField ω)
  have hMb : M ≠ ⊥ := equal_levelMin_ne_bot_of_lexOptimal hopt
  have hM' : M = (M.toReal : EReal) := (EReal.coe_toReal hM hMb).symm
  obtain ⟨U, hU⟩ := hupper
  have hmin : M ≤ fullValue μ t L pr J (primaryField ω) U := by
    change levelMin μ t L pr J (primaryField ω) ≤ _
    rw [equal_levelMin_eq_iInf_fullValue _ _ _ _ _ _ hMb]
    exact iInf_le _ U
  have hup := hmin.trans hU
  rw [hM', EReal.coe_le_coe_iff] at hup
  obtain ⟨W, hW, _, _⟩ := splice_exists_ordinary_option (d := d) hL μ t pr J
    (primaryField ω) (auxField ω) hi A
  have hval : optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (M.toReal : EReal) :=
    hW.trans (hopt.1.trans hM')
  obtain ⟨l, n, R, hN, hR⟩ := hkey W (by rw [hval, EReal.coe_le_coe_iff]; linarith only [hup, huQ])
  have hd := (splice_restore_class_slack hL μ t pf J l (primaryField ωf) R hQ hξ hval hN hR).1
  exact splice_drop_of_costs hup hd huQ hdQ

end FPPCurvature
