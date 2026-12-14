/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A cut event records the existence of a minimizing decomposition with the specified
entrance cell and an eligible step. A single witness on the good event supplies all
the pairs needed for the count. -/

public noncomputable section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal BigOperators

private def cutEntrance (t w : ℝ) (hw : 0 < w) {N k : ℕ}
    (W : IntCutWalks N k) (j : Fin k) : ℝ :=
  intSpace t w hw ((j.val : ℤ) * N) (W.height j.castSucc)

private def cutExit (t w : ℝ) (hw : 0 < w) {N k : ℕ}
    (W : IntCutWalks N k) (j : Fin k) : ℝ :=
  intSpace t w hw ((j.val : ℤ) * N + N) (W.height j.succ)

private def cutLinear (μ : PtNorm 1) (t b : ℝ) {N k : ℕ}
    (W : IntCutWalks N k) (j : Fin k) : ℝ :=
  scLinear μ t b (vtx ((j.val : ℤ) * N + N) (W.height j.succ) -
    vtx ((j.val : ℤ) * N) (W.height j.castSucc))

private def cutTarget (t : ℝ) (N k : ℕ) : Vertex 1 :=
  vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))

/-- The selected strip and entrance cell can be used to replace an eligible piece
in a minimizing decomposition. -/
def intVarianceCutEvent (μ : PtNorm 1) (t b q w M : ℝ) (hw : 0 < w)
    (N k : ℕ) (j : Fin k) (i : ℤ) : Set (Config 1) :=
  {ω | ∃ W : IntCutWalks N k,
    (W.height 0 = 0 ∧ W.height (Fin.last k) = round (((k * N : ℕ) : ℝ) * t) ∧
      ⌊cutEntrance t w hw W j⌋ = i ∧
      |cutExit t w hw W j - cutEntrance t w hw W j| ≤ M) ∧
    (∑ l : Fin k, walkCost ω (W.piece l)) = passageTime ω 0 (cutTarget t N k) ∧
    -(M * q) ≤ (walkCost ω (W.piece j) : ℝ) - cutLinear μ t b W j}

private instance (N k : ℕ) : Countable (IntCutWalks N k) :=
  Function.Injective.countable (f :=
    fun W => (⟨W.height, W.piece⟩ : Σ h : Fin (k + 1) → ℤ,
      ∀ j : Fin k, (latticeGraph 1).Walk (vtx ((j.val : ℤ) * N) (h j.castSucc))
        (vtx ((j.val : ℤ) * N + N) (h j.succ))))
    (by rintro ⟨h, p⟩ ⟨h', p'⟩ he; cases he; rfl)

theorem intVarianceCutEvent_measurable (μ : PtNorm 1) (t b q w M : ℝ) (hw : 0 < w)
    (N k : ℕ) (j : Fin k) (i : ℤ) :
    MeasurableSet (intVarianceCutEvent μ t b q w M hw N k j i) := by
  classical
  rw [show intVarianceCutEvent μ t b q w M hw N k j i = ⋃ W : IntCutWalks N k,
    ({ω : Config 1 | W.height 0 = 0 ∧ W.height (Fin.last k) = round (((k * N : ℕ) : ℝ) * t) ∧
        ⌊cutEntrance t w hw W j⌋ = i ∧
        |cutExit t w hw W j - cutEntrance t w hw W j| ≤ M} ∩
      ({ω | (∑ l : Fin k, walkCost ω (W.piece l)) = passageTime ω 0 (cutTarget t N k)} ∩
       {ω | -(M * q) ≤ (walkCost ω (W.piece j) : ℝ) - cutLinear μ t b W j})) by
    ext ω
    simp only [intVarianceCutEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff]]
  refine MeasurableSet.iUnion fun W => (MeasurableSet.const _).inter
    ((measurableSet_eq_fun (Finset.measurable_sum _ fun l _ => measurable_walkCost (W.piece l))
      (measurable_passageTime 0 _)).inter ?_)
  exact measurableSet_le measurable_const ((measurable_walkCost_real (W.piece j)).sub_const _)

theorem intVariance_walkCost_mono {ω ξ : Config 1} (h : ξ ≤ ω)
    {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) : walkCost ξ γ ≤ walkCost ω γ := by
  induction γ with
  | nil => exact le_rfl
  | cons _ _ ih =>
    rw [walkCost_cons, walkCost_cons]
    exact add_le_add (h _) ih

theorem intVariance_passageTime_mono {ω ξ : Config 1} (h : ξ ≤ ω) (z : Vertex 1) :
    passageTime ξ 0 z ≤ passageTime ω 0 z := by
  have : Nonempty ((latticeGraph 1).Walk 0 z) := nonempty_walk 0 z
  exact le_ciInf fun γ => (passageTime_le_walkCost ξ γ).trans (intVariance_walkCost_mono h γ)

theorem intVariance_cut_drop (μ : PtNorm 1) (t b q w M R : ℝ) (hw : 0 < w)
    (N k : ℕ) (j : Fin k) (i : ℤ) {ω ξ : Config 1} (hξω : ξ ≤ ω)
    (hω : ω ∈ intVarianceCutEvent μ t b q w M hw N k j i)
    (hξ : ξ ∈ intLocalTest μ t b q w M R hw ((j.val : ℤ) * N) ((j.val : ℤ) * N + N) i) :
    (passageTime ξ 0 (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))) : ℝ) + 2 * q ≤
      (passageTime ω 0 (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))) : ℝ) := by
  rcases hω with ⟨W, ⟨h0, hk, hi, hstep⟩, hcost, hel⟩
  let z (l : ℕ) := vtx ((l : ℤ) * N) (W.height ⟨min l k, by omega⟩)
  have hz (l : Fin (k + 1)) : z l = vtx ((l.val : ℤ) * N) (W.height l) := by
    have hl : l.val ≤ k := by omega
    simp [z, min_eq_left hl]
  have hzl (l : Fin k) : z l = vtx ((l.val : ℤ) * N) (W.height l.castSucc) := hz l.castSucc
  have hzr (l : Fin k) : z (l.val + 1) = vtx ((l.val : ℤ) * N + N) (W.height l.succ) := by
    simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hz l.succ
  have hz0 : z 0 = 0 := by
    change z 0 = vtx 0 0
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, h0] using hz (0 : Fin (k + 1))
  have hzk : z k = cutTarget t N k := by
    simpa only [Fin.val_last, hk, cutTarget, Nat.cast_mul] using hz (Fin.last k)
  have hcell : cutEntrance t w hw W j ∈ Icc (i : ℝ) (i + 1) :=
    ⟨hi ▸ Int.floor_le _, (hi ▸ Int.lt_floor_add_one (cutEntrance t w hw W j)).le⟩
  obtain ⟨γ, _, _, hγ⟩ := hξ (W.height j.castSucc) (W.height j.succ) hcell hstep
  have hsmall : (passageTime ξ (z j) (z (j.val + 1)) : ℝ) + 2 * q ≤ walkCost ω (W.piece j) := by
    have hc : (passageTime ξ (z j) (z (j.val + 1)) : ℝ) ≤ walkCost ξ γ := by
      rw [hzl, hzr]
      exact NNReal.coe_le_coe.mpr (passageTime_le_walkCost ξ γ)
    change (walkCost ξ γ : ℝ) ≤ cutLinear μ t b W j - (M + 2) * q at hγ
    linarith only [hc, hγ, hel]
  have hother (l : Fin k) : (passageTime ξ (z l) (z (l.val + 1)) : ℝ) ≤ walkCost ω (W.piece l) := by
    rw [hzl, hzr]
    exact NNReal.coe_le_coe.mpr ((passageTime_le_walkCost ξ _).trans
      (intVariance_walkCost_mono hξω (W.piece l)))
  have hsum := scLargeUpper_passage_le_sum z ξ k
  rw [hz0, hzk] at hsum
  change (passageTime ξ 0 (cutTarget t N k) : ℝ) + 2 * q ≤ passageTime ω 0 (cutTarget t N k)
  rw [← hcost, NNReal.coe_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ.erase j) (fun l _ => hother l)
  have hm : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hm] at hsum
  rw [← Finset.sum_erase_add _ _ hm]
  linarith only [hsum, hs, hsmall]

theorem intVariance_cut_indicator_count (μ : PtNorm 1) (t b q w M A : ℝ) (hw : 0 < w)
    (N k : ℕ) (I : Finset ℤ)
    (hI : ∀ i : ℤ, |(i : ℝ)| ≤ A * (k : ℝ) ^ (1 / 5 : ℝ) + 1 → i ∈ I)
    {ω : Config 1} (hω : ω ∈ intGoodCuts μ t b q w M A hw N k) :
    (k : ℝ) / 2 ≤ ∑ a ∈ (Finset.univ : Finset (Fin k)) ×ˢ I,
      (intVarianceCutEvent μ t b q w M hw N k a.1 a.2).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  rcases hω with ⟨W, h0, hk, hc, hbound, hcard⟩
  let S := (Finset.univ : Finset (Fin k)) ×ˢ I
  let H (a : Fin k × ℤ) := intVarianceCutEvent μ t b q w M hw N k a.1 a.2
  let f (j : Fin k) := (j, ⌊cutEntrance t w hw W j⌋)
  have hem : (intEligibleCuts μ t b q w M hw W ω).card ≤ (S.filter fun a => ω ∈ H a).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      change j ∈ intEligibleCuts μ t b q w M hw W ω at hj
      simp only [intEligibleCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hb : |cutEntrance t w hw W j| ≤ A * (k : ℝ) ^ (1 / 5 : ℝ) := hbound j.castSucc
      have hfloor (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 :=
        abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one x, neg_abs_le x],
          by linarith only [Int.floor_le x, le_abs_self x]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hI _ ?_⟩, ?_⟩
      · exact (hfloor _).trans (add_le_add_left hb _)
      · exact ⟨W, ⟨h0, hk, rfl, hj.1⟩, hc, hj.2⟩
    · intro j _ l _ he
      exact congrArg Prod.fst he
  change _ ≤ ∑ a ∈ S, (H a).indicator (fun _ => (1 : ℝ)) ω
  rw [show (∑ a ∈ S, (H a).indicator (fun _ => (1 : ℝ)) ω) =
      ((S.filter fun a => ω ∈ H a).card : ℝ) by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : ω ∈ H a <;> simp [ha]]
  have hn : k ≤ 2 * (S.filter fun a => ω ∈ H a).card := hcard.trans (Nat.mul_le_mul_left 2 hem)
  have hr : (k : ℝ) ≤ 2 * ((S.filter fun a => ω ∈ H a).card : ℝ) := by exact_mod_cast hn
  linarith only [hr]

end FPPLattice
