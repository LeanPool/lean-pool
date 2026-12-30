/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.RegFlat.Confinement
import LeanPool.FPPFluctuations.Lattice.RegFlat.LowerTail
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import LeanPool.FPPFluctuations.Lattice.RegFlat.Selection
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Fields
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Paths
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Probability
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.RegFlat.Symmetry
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW

/-!
# Attainment and greedy crossings with a bounded supporting slope

The flat minimum is attained almost surely and has all moments. The
attainment and concatenation proofs adapt Lattice/RegFlat.lean and
Lattice/RegGreedy.lean using the coercivity margin directly.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem double_measure_union_exp_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E₁ E₂ : Set Ω) {A₁ A₂ δ₁ δ₂ u : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hu : 0 ≤ u)
    (h₁ : P E₁ ≤ ENNReal.ofReal (A₁ * Real.exp (-δ₁ * u)))
    (h₂ : P E₂ ≤ ENNReal.ofReal (A₂ * Real.exp (-δ₂ * u))) :
    P (E₁ ∪ E₂) ≤ ENNReal.ofReal ((A₁ + A₂) * Real.exp (-min δ₁ δ₂ * u)) := by
  have hexp {d : ℝ} (hd : min δ₁ δ₂ ≤ d) :
      Real.exp (-d * u) ≤ Real.exp (-min δ₁ δ₂ * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hu)
  refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left (hexp (min_le_left _ _)) hA₁)
    (mul_le_mul_of_nonneg_left (hexp (min_le_right _ _)) hA₂))

theorem double_flat_attained_integrable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b κ : ℝ) (hκ : 0 < κ) (hgap : |b| ≤
        μ.val (pt2 0 1) -
      κ)
    (a a' x : ℤ) (ha : 2 ≤ |a' - a|) :
    (∀ k : ℕ, Integrable (fun ω => |(regFlat μ t b a a' x ω).toReal| ^ k) P) ∧
    ∃ ζ : (stripEdgeSet (min a a') (max a a') → ℝ≥0) → ℤ, Measurable ζ ∧
      (∀ k : ℕ, Integrable (fun ω =>
        |(ζ (stripRestrict (min a a') (max a a') ω) : ℝ) - x| ^ k) P) ∧
      (∀ᵐ ω ∂P, ⊥ < regFlat μ t b a a' x ω ∧ regFlat μ t b a a' x ω < ⊤ ∧
        regFlat μ t b a a' x ω =
          regStripCost μ t b a a' x (ζ (stripRestrict (min a a') (max a a') ω)) ω) := by
  obtain ⟨B₁, A₁, δ₁, hB₁, hA₁, hδ₁, hlower⟩ :=
    reg_measure_exists_stripCost_lt_coercive F hW P hP μ hμ t b κ hκ hgap a a' x ha
  obtain ⟨B₂, A₂, δ₂, _, hA₂, hδ₂, hupper⟩ :=
    reg_measure_stripCost_same_height_gt F hW.1 P hP μ t b a a' x ha
  let c := κ / 2
  have hc : 0 < c := half_pos hκ
  let B := max B₁ B₂
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  let E₁ (n : ℕ) : Set (Config 1) := {ω | ∃ y : ℤ,
    regStripCost μ t b a a' x y ω < ((c * |(y : ℝ) - x| - (B₁ + n) : ℝ) : EReal)}
  let E₂ (n : ℕ) : Set (Config 1) := {ω |
    ((B₂ + n : ℝ) : EReal) < regStripCost μ t b a a' x x ω}
  let E (n : ℕ) := E₁ n ∪ E₂ n
  have hmE (n : ℕ) : MeasurableSet (E n) := by
    refine MeasurableSet.union ?_ (measurableSet_lt measurable_const (regStripCost_measurable _ _ _
      _ _ _ _))
    change MeasurableSet {ω | ∃ y : ℤ, _}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun y =>
      measurableSet_lt (regStripCost_measurable μ t b a a' x y) measurable_const
  have htE (n : ℕ) : P (E n) ≤ ENNReal.ofReal ((A₁ + A₂) * Real.exp (-min δ₁ δ₂ * n)) :=
    double_measure_union_exp_le P (E₁ n) (E₂ n) hA₁.le hA₂.le (Nat.cast_nonneg _)
      (hlower n (Nat.cast_nonneg _)) (hupper n (Nat.cast_nonneg _))
  have hA : 0 ≤ A₁ + A₂ := add_nonneg hA₁.le hA₂.le
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  choose f hmf hf using exists_regStripCost_measurable_eq_comp μ t b a a' x
  let ζ := regHeightSelector f x
  let ρ := stripRestrict (min a a') (max a a')
  have hmζ : Measurable ζ := regHeightSelector_measurable hmf x
  have hmρ : Measurable ρ := measurable_pi_iff.mpr fun e => measurable_pi_apply e.val
  have hgood (n : ℕ) (ω : Config 1) (hn : ω ∉ E n) :
      (∀ y : ℤ, ((c * |(y : ℝ) - x| - (B + n) : ℝ) : EReal) ≤
        regStripCost μ t b a a' x y ω) ∧
      regStripCost μ t b a a' x x ω ≤ ((B + n : ℝ) : EReal) := by
    refine ⟨fun y => le_trans (EReal.coe_le_coe_iff.mpr ?_) (le_of_not_gt fun h => hn (Or.inl ⟨y,
      h⟩)),
      le_trans (le_of_not_gt fun h => hn (Or.inr h)) (EReal.coe_le_coe_iff.mpr ?_)⟩
    · exact sub_le_sub le_rfl (add_le_add (le_max_left B₁ B₂) le_rfl)
    · exact add_le_add (le_max_right B₁ B₂) le_rfl
  have hselect (n : ℕ) (ω : Config 1) (hn : ω ∉ E n) :
      regFlat μ t b a a' x ω = regStripCost μ t b a a' x (ζ (ρ ω)) ω := by
    obtain ⟨hl, hu⟩ := hgood n ω hn
    obtain ⟨y, hy⟩ := regFlat_attains_on_coercive μ t b a a' x ω hc hl hu
    have he : regFlat μ t b a a' x ω = ⨅ z : ℤ, f z (ρ ω) := by
      unfold regFlat
      exact congrArg iInf (funext fun z => hf z ω)
    have hs := (regHeightSelector_spec f x (ρ ω)
      ⟨y, (hf y ω).symm.trans (hy.symm.trans he)⟩).1
    rw [he, hf]
    exact hs.symm
  have hbounds (n : ℕ) (ω : Config 1) (hn : ω ∉ E n) :=
    regFlat_bounds_on_coercive μ t b a a' x ω hc (hgood n ω hn).1 (hgood n ω hn).2
  refine ⟨fun k => ?_, ζ, hmζ, fun k => ?_, ?_⟩
  · have hm := continuous_abs.measurable.comp (regFlat_measurable μ t b a a' x).ereal_toReal
    exact reg_integrable_pow_of_exp_exception P hm (fun _ => abs_nonneg _) hmE hA hδ
      hB zero_le_one htE (fun n ω hn => by simpa only [Function.comp_apply, one_mul] using (hbounds
        n ω hn).2.1) k
  · have hm := continuous_abs.measurable.comp
      (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (hmζ.comp hmρ)).sub_const (x : ℝ))
    have hM : 0 ≤ 2 * B / c := by positivity
    have hL : 0 ≤ 2 / c := by positivity
    refine reg_integrable_pow_of_exp_exception P hm (fun _ => abs_nonneg _) hmE hA hδ hM hL htE
      (fun n ω hn => ((hbounds n ω hn).2.2 _ (hselect n ω hn)).trans_eq ?_) k
    ring
  · filter_upwards [reg_ae_exists_notMem_of_exp_bound P hA hδ htE] with ω hω
    obtain ⟨n, hn⟩ := hω
    exact ⟨(hbounds n ω hn).1.1, (hbounds n ω hn).1.2, hselect n ω hn⟩


-- A finite lower bound on every larger flat minimum is needed when passing
-- from the extended-real path comparison to its real-valued version.
private theorem double_flat_ae_bot_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b κ : ℝ) (hκ : 0 < κ) (hgap : |b| ≤
        μ.val (pt2 0 1) -
      κ) :
    ∀ᵐ ω ∂P, ∀ a : ℤ, 2 ≤ a → ⊥ < regFlat μ t b 0 a 0 ω := by
  rw [ae_all_iff]
  intro a
  by_cases ha : 2 ≤ a
  · have hwidth : 2 ≤ |a - 0| := by
      rwa [sub_zero, abs_of_nonneg (by omega : 0 ≤ a)]
    obtain ⟨_, _, _, _, hζ⟩ :=
      double_flat_attained_integrable F hW P hP μ hμ t b κ hκ hgap 0 a 0 hwidth
    exact hζ.mono fun _ h _ => h.1
  · exact Filter.Eventually.of_forall fun _ h => (ha h).elim

private theorem double_greedy_ae_walk_comparisons (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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

private theorem double_greedy_joint_law (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
theorem double_exists_greedy_strip_crossings (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b κ : ℝ) (hκ : 0 < κ) (hgap : |b| ≤
        μ.val (pt2 0 1) -
    κ)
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
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℤ) ≤ n := by omega
  have hwidth : 2 ≤ |(n : ℤ) - 0| := by rwa [sub_zero, abs_of_nonneg hn0]
  have hbase :=
    double_flat_attained_integrable F hW P hP μ hμ t b κ hκ hgap 0 n 0 hwidth
  simp only [Int.cast_zero, sub_zero] at hbase
  obtain ⟨hcost, ζ, hζ, hheight, hopt⟩ := hbase
  obtain ⟨Y, hYm, hY0, hi, hl⟩ := double_greedy_joint_law F P hP μ t b n hn' ζ hζ hopt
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
  · exact double_greedy_ae_walk_comparisons F hW.2 P hP μ t b n hn' Y hY0
      (double_flat_ae_bot_lt F hW P hP μ hμ t b κ hκ hgap)


theorem double_flat_identDistrib (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) {n : ℕ} (hn : 0 < n) (hw : |a' - a| = n) :
    IdentDistrib (regFlat μ t b a a' x) (regFlat μ t b 0 n 0) P P := by
  have hforward (a x : ℤ) :
      IdentDistrib (regFlat μ t b a (a + n) x) (regFlat μ t b 0 n 0) P P := by
    have he (ω : Config 1) :
        regFlat μ t b 0 n 0 (translate (vtx a x) ω) = regFlat μ t b a (a + n) x ω := by
      conv_rhs => rw [regFlat, ← Equiv.iInf_comp (Equiv.addLeft x)]
      simp only [regFlat, show ∀ y : ℤ, Equiv.addLeft x y = x + y from fun _ => rfl,
        regGreedy_cost_translate μ t b a (Int.natCast_nonneg n), add_comm (n : ℤ) a]
    have hm := regFlat_measurable μ t b 0 n 0
    have hp := IsIIDWeights.measurePreserving_translate hP (vtx a x)
    have hlaw : IdentDistrib (translate (vtx a x)) id P P :=
      ⟨hp.measurable.aemeasurable, measurable_id.aemeasurable, hp.map_eq.trans Measure.map_id.symm⟩
    simpa only [Function.comp_def, id_eq, he] using hlaw.comp hm
  by_cases ha : a ≤ a'
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hw
    rw [show a' = a + (n : ℤ) by omega]
    exact hforward a x
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ha))] at hw
    have href := identDistrib_regFlat_neg F P hP μ t b (a := -a) (a' := -a')
      (by omega) (-x)
    rw [neg_neg, neg_neg, neg_neg] at href
    rw [show -a' = -a + (n : ℤ) by omega] at href
    exact href.trans (hforward (-a) (-x))

end FPPCurvature
