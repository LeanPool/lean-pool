/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Comparison
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton

/-! Deterministic comparisons for the strip with one joining column (pl:3198–3200). -/

@[expose] public section

open MeasureTheory CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal

namespace FPPCurvature

/-- The joined cost for a given intermediate height. The second configuration starts at column zero.
-/
noncomputable def matchJoinedAt (n N : ℕ) (q : ℝ) (z : Config 1 × Config 1) (y : ℤ) : ℝ :=
  (stripTime 0 n z.1 (vtx 0 0) (vtx n y)).toReal - q * y + (corLinearExit 0 N q y z.2).toReal

/-- The pair of configurations obtained by reading a single environment from two columns. -/
def matchStripPair (n : ℕ) (ω : Config 1) : Config 1 × Config 1 :=
  (ω, translate (vtx n 0) ω)

theorem match_stripTime_translate (n N : ℕ) (ω : Config 1) (y j : ℤ) :
    stripTime 0 N (matchStripPair n ω).2 (vtx 0 y) (vtx N j) =
      stripTime n ((n + N : ℕ) : ℤ) ω (vtx n y) (vtx (n + N : ℕ) j) := by
  change stripTime 0 N (translate (vtx n 0) ω) _ _ = _
  rw [stripTime_translate]
  congr 1 <;> simp [vtx, add_comm, Pi.zero_def]

private theorem match_stripTime_ne_top {n : ℕ} (hn : 2 ≤ n) (ω : Config 1) (y j : ℤ) :
    stripTime 0 n ω (vtx 0 y) (vtx n j) ≠ ⊤ := by
  have hn' : (0 : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hn
  exact (stripTime_lt_top hn' ω ⟨le_rfl, Int.natCast_nonneg _⟩
    ⟨Int.natCast_nonneg _, le_rfl⟩).ne

private theorem match_coe_stripTime {n : ℕ} (hn : 2 ≤ n) (ω : Config 1) (y j : ℤ) :
    (stripTime 0 n ω (vtx 0 y) (vtx n j) : EReal) =
      ((stripTime 0 n ω (vtx 0 y) (vtx n j)).toReal : EReal) := by
  exact (EReal.coe_ennreal_toReal (match_stripTime_ne_top hn ω y j)).symm

private theorem match_stripTime_le_sum (n N : ℕ) (ω : Config 1) (y j : ℤ) :
    stripTime 0 (n + N : ℕ) ω (vtx 0 0) (vtx (n + N : ℕ) j) ≤
      stripTime 0 n ω (vtx 0 0) (vtx n y) +
        stripTime 0 N (matchStripPair n ω).2 (vtx 0 y) (vtx N j) := by
  rw [match_stripTime_translate]
  refine ENNReal.le_iInf₂_add_iInf₂ fun p hp r hr => ?_
  have h₁ : IsStripWalk 0 (n + N : ℕ) p :=
    fun d hd => stripEdgeSet_mono le_rfl (by omega) (hp d hd)
  have h₂ : IsStripWalk 0 (n + N : ℕ) r :=
    fun d hd => stripEdgeSet_mono (Int.natCast_nonneg _) le_rfl (hr d hd)
  simpa only [walkCost_append, ENNReal.coe_add] using
    stripTime_le_walkCost 0 (n + N : ℕ) ω (p.append r) (h₁.append h₂)

/-- Every height in the coupled joined strip costs at least the unrestricted tilted exit. -/
theorem match_exit_le_joinedAt {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) (q : ℝ) (ω : Config 1)
    (hbot : corLinearExit 0 (n + N : ℕ) q 0 ω ≠ ⊥) (y : ℤ)
    (hNt : corLinearExit 0 N q y (matchStripPair n ω).2 ≠ ⊤) :
    (corLinearExit 0 (n + N : ℕ) q 0 ω).toReal ≤ matchJoinedAt n N q (matchStripPair n ω) y := by
  let Z := matchStripPair n ω
  let a := (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal - q * y
  have hE : corLinearExit 0 (n + N : ℕ) q 0 ω ≤ (a : EReal) + corLinearExit 0 N q y Z.2 := by
    rw [join_corLinearExit_eq_iInf N q Z.2 y, add_comm (a : EReal)]
    let e : EReal ≃o EReal :=
      { toFun := fun x => x + (a : EReal)
        invFun := fun x => x - (a : EReal)
        left_inv := fun _ => EReal.add_sub_cancel_right
        right_inv := fun _ => EReal.sub_add_cancel
        map_rel_iff' := (EReal.addLECancellable_coe a).add_le_add_iff_right }
    change _ ≤ e (⨅ j : ℤ, _)
    rw [e.map_iInf]
    refine le_iInf fun j => ?_
    rw [join_corLinearExit_eq_iInf (n + N : ℕ) q ω 0]
    refine (iInf_le _ j).trans ?_
    dsimp only [e]
    rw [Int.cast_zero]
    change (stripTime 0 (n + N : ℕ) ω (vtx 0 0) (vtx (n + N : ℕ) j) : EReal) +
        ((-(q * ((j : ℝ) - 0)) : ℝ) : EReal) ≤
      (stripTime 0 N Z.2 (vtx 0 y) (vtx N j) : EReal) +
        ((-(q * ((j : ℝ) - y)) : ℝ) : EReal) + (a : EReal)
    have hnN : 2 ≤ n + N := by omega
    rw [match_coe_stripTime hnN, match_coe_stripTime hN]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero]
    have hh := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨match_stripTime_ne_top hn ω 0 y, match_stripTime_ne_top hN Z.2 y j⟩)
      (match_stripTime_le_sum n N ω y j)
    rw [ENNReal.toReal_add (match_stripTime_ne_top hn ω 0 y) (match_stripTime_ne_top hN Z.2 y j)]
      at hh
    dsimp only [a, Z] at *
    linarith only [hh]
  have hb : corLinearExit 0 N q y Z.2 ≠ ⊥ := by
    intro he
    rw [he, EReal.add_bot] at hE
    exact hbot (le_bot_iff.mp hE)
  have hh := EReal.toReal_le_toReal hE hbot (EReal.add_lt_top (EReal.coe_ne_top _) hNt).ne
  rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hNt hb, EReal.toReal_coe] at hh
  exact hh

/-- A walk attaining the full exit gives an upper comparison from its two pieces
whenever the strip-to-free errors for the two chords are bounded. -/
theorem match_joinedAt_le_of_walk {n N : ℕ} (hN : 2 ≤ N)
    (q a : ℝ) (ω : Config 1) (y j : ℤ)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx (n + N : ℕ) j)) (i : ℕ)
    (hi : π.getVert i = vtx n y)
    (hb : corLinearExit 0 N q y (matchStripPair n ω).2 ≠ ⊥)
    (h₁ : (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ≤
      (passageTime ω (vtx 0 0) (vtx n y) : ℝ) + a)
    (h₂ : (stripTime n (n + N : ℕ) ω (vtx n y) (vtx (n + N : ℕ) j)).toReal ≤
      (passageTime ω (vtx n y) (vtx (n + N : ℕ) j) : ℝ) + a) :
    matchJoinedAt n N q (matchStripPair n ω) y ≤ (walkCost ω π : ℝ) - q * j + 2 * a := by
  let Z := matchStripPair n ω
  have hE : corLinearExit 0 N q y Z.2 ≤
      (((stripTime 0 N Z.2 (vtx 0 y) (vtx N j)).toReal - q * ((j : ℝ) - y) : ℝ) : EReal) := by
    rw [join_corLinearExit_eq_iInf]
    refine (iInf_le _ j).trans_eq ?_
    rw [match_coe_stripTime hN]
    push_cast
    rfl
  have h := EReal.toReal_le_toReal hE hb (EReal.coe_ne_top _)
  rw [EReal.toReal_coe, match_stripTime_translate] at h
  have hp := passageTime_le_walkCost ω (π.take i)
  have hr := passageTime_le_walkCost ω (π.drop i)
  have hp' : (passageTime ω (vtx 0 0) (vtx n y) : ℝ) ≤ (walkCost ω (π.take i) : ℝ) := by
    conv_lhs => rw [← hi]
    exact_mod_cast hp
  have hr' : (passageTime ω (vtx n y) (vtx (n + N : ℕ) j) : ℝ) ≤
      (walkCost ω (π.drop i) : ℝ) := by
    conv_lhs => rw [← hi]
    exact_mod_cast hr
  have hc := congrArg (fun w : ℝ≥0 => (w : ℝ)) (walkCost_take_add_drop ω π i)
  simp only [NNReal.coe_add] at hc
  change _ ≤ (stripTime n (n + N : ℕ) ω (vtx n y) (vtx (n + N : ℕ) j)).toReal -
    q * ((j : ℝ) - y) at h
  unfold matchJoinedAt
  change (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal - q * y +
    (corLinearExit 0 N q y Z.2).toReal ≤ _
  linarith only [h, h₁, h₂, hp', hr', hc]

end FPPCurvature
