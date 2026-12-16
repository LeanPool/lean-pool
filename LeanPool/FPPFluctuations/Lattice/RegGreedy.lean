/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Fields
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Paths
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Probability
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Greedy crossings of consecutive strips have independent and identically distributed
reduced costs and displacements. Their concatenation provides the two pathwise bounds used
in regularity.tex, lines 192 and 331–334. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open SimpleGraph CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

-- A finite lower bound on every larger flat minimum is needed when passing
-- from the extended-real path comparison to its real-valued version.
private theorem regGreedy_ae_flat_bot_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b : ℝ) (ht : |t| ≤ 2)
    (hb : ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u) :
    ∀ᵐ ω ∂P, ∀ a : ℤ, 2 ≤ a → ⊥ < regFlat μ t b 0 a 0 ω := by
  rw [ae_all_iff]
  intro a
  by_cases ha : 2 ≤ a
  · have hwidth : 2 ≤ |a - 0| := by
      rwa [sub_zero, abs_of_nonneg (by omega : 0 ≤ a)]
    obtain ⟨_, _, _, _, hζ⟩ :=
      regFlat_attained_integrable_of_atom_lt_half F hexp hatom P hP μ hμ t b ht hb 0 a 0 hwidth
    exact hζ.mono fun _ h _ => h.1
  · exact Filter.Eventually.of_forall fun _ h => (ha h).elim

private theorem regGreedy_ae_walk_comparisons (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (t b : ℝ) (n : ℤ) (hn : 2 ≤ n)
    (Y : ℕ → Config 1 → ℤ) (hY : ∀ ω, Y 0 ω = 0)
    (hflat : ∀ᵐ ω ∂P, ∀ a : ℤ, 2 ≤ a → ⊥ < regFlat μ t b 0 a 0 ω) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k →
      let S := ∑ j ∈ Finset.range k,
        (regStripCost μ t b (n * j) (n * (j + 1)) (Y j ω) (Y (j + 1) ω) ω).toReal
      (regFlat μ t b 0 (n * k) 0 ω).toReal ≤ S ∧
        (passageTime ω 0 (vtx (n * k) (Y k ω)) : ℝ) -
          regLinear μ t b 0 (vtx (n * k) (Y k ω)) ≤ S := by
  filter_upwards [ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hzero P hP,
    hflat] with ω hgeo hbot
  intro k hk
  let a (j : ℕ) := n * (j : ℤ)
  have ha (j : ℕ) : a j + 2 ≤ a (j + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega
  have hwalk (j : ℕ) :
      ∃ p : (latticeGraph 1).Walk (vtx (a j) (Y j ω)) (vtx (a (j + 1)) (Y (j + 1) ω)),
        IsStripWalk (a j) (a (j + 1)) p ∧ (walkCost ω p : ℝ≥0∞) =
          stripTime (a j) (a (j + 1)) ω (vtx (a j) (Y j ω)) (vtx (a (j + 1)) (Y (j + 1) ω)) := by
    have hj : a j ≤ a (j + 1) := by have := ha j; omega
    obtain ⟨p, hp, _, he⟩ := hgeo _ _ (ha j) (vtx (a j) (Y j ω)) (vtx (a (j + 1)) (Y (j + 1) ω))
      ⟨le_rfl, hj⟩ ⟨hj, le_rfl⟩
    exact ⟨p, hp, he⟩
  have hw : 2 ≤ a k := by
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hmul := mul_le_mul_of_nonneg_left hk' (by omega : 0 ≤ n)
    rw [mul_one] at hmul
    exact hn.trans hmul
  have ha0 : a 0 = 0 := by simp [a]
  have hbot' : ⊥ < regFlat μ t b (a 0) (a k) (Y 0 ω) ω := by
    rw [ha0, hY]
    exact hbot (a k) hw
  simpa only [ha0, hY ω, show vtx 0 0 = 0 from rfl, a, Nat.cast_add, Nat.cast_one] using
    regGreedy_walk_comparisons μ t b a (fun j => Y j ω) ha ω hwalk k hbot'

private theorem regGreedy_joint_law (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (n : ℤ) (hn : 2 ≤ n)
    (ζ : (stripEdgeSet 0 n → ℝ≥0) → ℤ) (hζ : Measurable ζ)
    (hopt : ∀ᵐ ω ∂P, ⊥ < regFlat μ t b 0 n 0 ω ∧ regFlat μ t b 0 n 0 ω < ⊤ ∧
      regFlat μ t b 0 n 0 ω = regStripCost μ t b 0 n 0 (ζ (stripRestrict 0 n ω)) ω) :
    ∃ Y : ℕ → Config 1 → ℤ,
      (∀ j, Measurable (Y j)) ∧ (∀ ω, Y 0 ω = 0) ∧
      let inc := fun (j : ℕ) (ω : Config 1) =>
        ((regStripCost μ t b (n * j) (n * (j + 1)) (Y j ω) (Y (j + 1) ω) ω).toReal,
          Y (j + 1) ω - Y j ω)
      iIndepFun inc P ∧ ∀ j, IdentDistrib (inc j)
        (fun ω => ((regFlat μ t b 0 n 0 ω).toReal, ζ (stripRestrict 0 n ω))) P P := by
  let a (j : ℕ) := n * (j : ℤ)
  have hn0 : 0 ≤ n := by omega
  have hnext (j : ℕ) : a (j + 1) = n + a j := by
    simp only [a, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
  let fields (j : ℕ) := stripRestrict (a j) (n + a j)
  let step (j : ℕ) (x : ℤ) := regGreedyRead (a j) n x
  let advance (x : ℤ) (w : stripEdgeSet 0 n → ℝ≥0) := x + ζ w
  have hf (j : ℕ) : Measurable (fields j) := regGreedy_restrict_measurable _ _
  have hs (j : ℕ) (x : ℤ) : Measurable (step j x) := regGreedyRead_measurable _ _ _
  have hadv : Measurable (fun p : ℤ × (stripEdgeSet 0 n → ℝ≥0) => advance p.1 p.2) :=
    measurable_fst.add (hζ.comp measurable_snd)
  have hsep : Pairwise fun i j : ℕ => n + a i ≤ a j ∨ n + a j ≤ a i := by
    have hm : Monotone a := fun i j hij =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hn0
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl ((hnext i).symm.trans_le (hm (Nat.succ_le_of_lt h)))
    · exact Or.inr ((hnext j).symm.trans_le (hm (Nat.succ_le_of_lt h)))
  have hi : iIndepFun fields P := iIndepFun_stripRestrict F P hP _ _ hsep
  let Y (j : ℕ) (ω : Config 1) :=
    regGreedyState step advance 0 j (fun i => fields i ω)
  let selected := regGreedyOutput step advance 0 fields
  have hy (j : ℕ) : Measurable (Y j) :=
    (regGreedyState_measurable step advance hs hadv 0 j).comp
      (measurable_pi_iff.mpr fun i : Finset.range j => hf i)
  have hrec (j : ℕ) (ω : Config 1) : Y (j + 1) ω = Y j ω + ζ (selected j ω) := rfl
  obtain ⟨hI, hL⟩ := regGreedyOutput_law step advance hs hadv 0 fields hf hi
    (regGreedy_restrict_measurable 0 n) (fun j x => regGreedyRead_identDistrib F P hP (a j) n x)
  let flat (w : stripEdgeSet 0 n → ℝ≥0) := regFlat μ t b 0 n 0 (regGreedyExtend n w)
  let cost (w : stripEdgeSet 0 n → ℝ≥0) := regStripCost μ t b 0 n 0 (ζ w) (regGreedyExtend n w)
  have hmflat : Measurable flat :=
    (regFlat_measurable μ t b 0 n 0).comp (regGreedyExtend_measurable n)
  have hmcost : Measurable cost :=
    regGreedy_measurable_select (fun y => regStripCost μ t b 0 n 0 y)
      (fun y => regStripCost_measurable μ t b 0 n 0 y) hζ (regGreedyExtend_measurable n)
  have he (ω : Config 1) : flat (stripRestrict 0 n ω) = regFlat μ t b 0 n 0 ω :=
    regGreedy_flat_extend_restrict μ t b hn0 ω
  let good : Set (stripEdgeSet 0 n → ℝ≥0) :=
    {w | ⊥ < flat w ∧ flat w < ⊤ ∧ flat w = cost w}
  have hmgood : MeasurableSet good :=
    (measurableSet_lt measurable_const hmflat).inter
      ((measurableSet_lt hmflat measurable_const).inter (measurableSet_eq_fun hmflat hmcost))
  have hbaseGood : ∀ᵐ ω ∂P, stripRestrict 0 n ω ∈ good := by
    filter_upwards [hopt] with ω hω
    change ⊥ < flat (stripRestrict 0 n ω) ∧ flat (stripRestrict 0 n ω) < ⊤ ∧
      flat (stripRestrict 0 n ω) = cost (stripRestrict 0 n ω)
    simpa only [he, cost, regGreedy_cost_extend_restrict μ t b hn0] using hω
  have hall : ∀ᵐ ω ∂P, ∀ j, selected j ω ∈ good :=
    ae_all_iff.mpr fun j => (hL j).symm.ae_mem_snd hmgood hbaseGood
  let pair (w : stripEdgeSet 0 n → ℝ≥0) := ((flat w).toReal, ζ w)
  have hp : Measurable pair := hmflat.ereal_toReal.prodMk hζ
  let inc (j : ℕ) (ω : Config 1) :=
    ((regStripCost μ t b (n * j) (n * (j + 1)) (Y j ω) (Y (j + 1) ω) ω).toReal,
      Y (j + 1) ω - Y j ω)
  have hcost (j : ℕ) (ω : Config 1) : cost (selected j ω) =
      regStripCost μ t b (a j) (a (j + 1)) (Y j ω) (Y (j + 1) ω) ω := by
    have hread : selected j ω = stripRestrict 0 n (translate (vtx (a j) (Y j ω)) ω) :=
      regGreedyRead_restrict _ _ _ _
    dsimp only [cost]
    rw [hrec, hnext j, hread, regGreedy_cost_extend_restrict μ t b hn0,
      regGreedy_cost_translate μ t b (a j) hn0]
  have hpair (j : ℕ) : pair ∘ selected j =ᵐ[P] inc j := by
    filter_upwards [hall] with ω hω
    have hmin : flat (selected j ω) = cost (selected j ω) := (hω j).2.2
    change ((flat (selected j ω)).toReal, ζ (selected j ω)) = _
    apply Prod.ext
    · exact congrArg EReal.toReal (hmin.trans (hcost j ω))
    · change ζ (selected j ω) = Y (j + 1) ω - Y j ω
      rw [hrec, add_sub_cancel_left]
  refine ⟨Y, hy, fun _ => rfl, (hI.comp (fun _ => pair) (fun _ => hp)).congr hpair, fun j => ?_⟩
  have hj := (hL j).comp hp
  have href : pair ∘ stripRestrict 0 n =
      fun ω => ((regFlat μ t b 0 n 0 ω).toReal, ζ (stripRestrict 0 n ω)) := by
    funext ω
    exact congrArg (fun r : EReal => (r.toReal, ζ (stripRestrict 0 n ω))) (he ω)
  rw [href] at hj
  exact (IdentDistrib.of_ae_eq hj.aemeasurable_fst (hpair j)).symm.trans hj

/-- Starting at height zero, select each endpoint from the next strip in relative
coordinates. The resulting walk costs test the flat minimum and free distance
at every positive multiple of the width. -/
theorem exists_reg_greedy_strip_crossings_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b : ℝ) (ht : |t| ≤ 7 / 4)
    (hb : ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ Y : ℕ → Config 1 → ℤ,
      (∀ j, Measurable (Y j)) ∧ (∀ ω, Y 0 ω = 0) ∧
      let inc := fun (j : ℕ) (ω : Config 1) =>
        ((regStripCost μ t b ((n : ℤ) * j) ((n : ℤ) * (j + 1))
            (Y j ω) (Y (j + 1) ω) ω).toReal, Y (j + 1) ω - Y j ω)
      iIndepFun inc P ∧
      (∀ j, IdentDistrib (inc j) (inc 0) P P) ∧
      (∀ j, IdentDistrib (fun ω => (inc j ω).1) (fun ω => (regFlat μ t b 0 n 0 ω).toReal) P P) ∧
      (∀ j, Integrable (fun ω => (inc j ω).1) P ∧ Integrable (fun ω => ((inc j ω).2 : ℝ)) P) ∧
      (∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k →
        let a := (n : ℤ) * k
        let z := vtx a (Y k ω)
        (regFlat μ t b 0 a 0 ω).toReal ≤ ∑ j ∈ Finset.range k, (inc j ω).1 ∧
        (passageTime ω 0 z : ℝ) - regLinear μ t b 0 z ≤ ∑ j ∈ Finset.range k, (inc j ω).1) := by
  have ht' : |t| ≤ 2 := ht.trans (by norm_num)
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℤ) ≤ n := by omega
  have hwidth : 2 ≤ |(n : ℤ) - 0| := by rwa [sub_zero, abs_of_nonneg hn0]
  have hbase :=
    regFlat_attained_integrable_of_atom_lt_half F hexp hatom P hP μ hμ t b ht' hb 0 n 0 hwidth
  simp only [Int.cast_zero, sub_zero] at hbase
  obtain ⟨hcost, ζ, hζ, hheight, hopt⟩ := hbase
  obtain ⟨Y, hYm, hY0, hi, hl⟩ := regGreedy_joint_law F P hP μ t b n hn' ζ hζ hopt
  have hc := hcost 1
  have hh := hheight 1
  simp only [pow_one] at hc hh
  change Integrable (fun ω => |(ζ (stripRestrict 0 n ω) : ℝ)|) P at hh
  have hfst j := (hl j).comp measurable_fst
  have hsnd j := (hl j).comp
    ((measurable_of_countable (fun x : ℤ => (x : ℝ))).comp measurable_snd)
  refine ⟨Y, hYm, hY0, hi, fun j => (hl j).trans (hl 0).symm, hfst,
    ?_, ?_⟩
  · intro j
    have hc' := (integrable_norm_iff (hfst j).aemeasurable_snd.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs, Function.comp_apply, Prod.fst] using hc)
    have hh' := (integrable_norm_iff (hsnd j).aemeasurable_snd.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs, Function.comp_apply, Prod.snd] using hh)
    exact ⟨(hfst j).symm.integrable_snd hc', (hsnd j).symm.integrable_snd hh'⟩
  · exact regGreedy_ae_walk_comparisons F (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ
      t b n hn' Y hY0 (regGreedy_ae_flat_bot_lt F hexp hatom P hP μ hμ t b ht' hb)

end FPPLattice
