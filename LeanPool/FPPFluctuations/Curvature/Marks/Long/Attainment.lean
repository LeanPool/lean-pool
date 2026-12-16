/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Ring

/-! Attainment of the priced free-terminal minimum from the tilted profiles of h:layer. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem long_layered_bypass {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) :
    IsLayeredWalk L i j p.bypass :=
  ⟨fun d hd => hp.1 d (p.darts_bypass_subset_darts hd),
    hp.2.sublist (p.darts_bypass_sublist_darts.map _)⟩

private theorem long_layeredTime_exists_path {L m : ℕ} {y w : ℤ} (ω : Config 1)
    (hfin : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite)
    (htop : layeredTime L 0 m ω y w ≠ ⊤) :
    ∃ p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w),
      IsLayeredWalk L 0 m p ∧ layeredTime L 0 m ω y w = (walkCost ω p : ℝ≥0∞) := by
  classical
  let T := layeredTime L 0 m ω y w
  let M := T.toNNReal + 1
  let S := {p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w) |
    IsLayeredWalk L 0 m p ∧ p.IsPath ∧ walkCost ω p ≤ M}
  have hs : S.Finite := by
    refine ((hfin (cutSite L 0 y) M).preimage
      (f := fun p => ⟨cutSite L m w, p⟩) ?_).subset ?_
    · intro p _ q _ h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · exact fun p hp => ⟨hp.2.1, hp.2.2⟩
  have hM : T < (M : ℝ≥0∞) := by
    change T < ((T.toNNReal + 1 : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal htop]
    exact ENNReal.lt_add_right htop (by simp)
  have hnonempty : S.Nonempty := by
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp hM
    obtain ⟨hp, hc⟩ := iInf_lt_iff.mp hp
    exact ⟨p.bypass, long_layered_bypass hp, p.bypass_isPath,
      (walkCost_bypass_le _ _).trans (ENNReal.coe_le_coe.mp hc.le)⟩
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image S (walkCost ω) hs hnonempty
  refine ⟨p, hp.1, (layeredTime_le_walkCost _ hp.1).antisymm ?_⟩
  refine le_iInf₂ fun q hq => ENNReal.coe_le_coe.mpr ?_
  by_cases hb : walkCost ω q ≤ M
  · exact (hmin _ ⟨long_layered_bypass hq, q.bypass_isPath,
      (walkCost_bypass_le _ _).trans hb⟩).trans (walkCost_bypass_le _ _)
  · exact hp.2.2.trans (le_of_not_ge hb)

private theorem long_tilted_cost (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (ω : Config 1)
    {a b : ℤ} (π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m b)) :
    reducedCost μ t (deriv (slopeCost μ) t) ω π =
      (walkCost ω π : ℝ) - deriv (slopeCost μ) t * ((b : ℝ) - a) -
        (slopeCost μ t - deriv (slopeCost μ) t * t) * (m * L) := by
  simp only [reducedCost, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.zero_mul, sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
  ring

/-- At each start, an attained tilted endpoint profile gives a walk minimizing reduced cost. -/
theorem long_fixed_start_minimum (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (ω : Config 1) (a : ℤ)
    (hpaths : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite)
    (hprof : ∃ w : ℤ,
      layeredProfile L m (deriv (slopeCost μ) t) ω a =
        (layeredTime L 0 m ω a w : EReal) +
          ((-(deriv (slopeCost μ) t * ((w : ℝ) - a)) : ℝ) : EReal) ∧
      layeredTime L 0 m ω a w ≠ ⊤) :
    ∃ b : ℤ, ∃ π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m b),
      IsLayeredWalk L 0 m π ∧
      ∀ w : ℤ, ∀ q : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m w),
        IsLayeredWalk L 0 m q →
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω q := by
  obtain ⟨b, hb, hfin⟩ := hprof
  obtain ⟨π, hπ, hc⟩ := long_layeredTime_exists_path ω hpaths hfin
  refine ⟨b, π, hπ, fun w q hq => ?_⟩
  have hle := (iInf_le (fun w : ℤ => (layeredTime L 0 m ω a w : EReal) +
      ((-(deriv (slopeCost μ) t * ((w : ℝ) - a)) : ℝ) : EReal)) w).trans
    (add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (layeredTime_le_walkCost ω hq)) _)
  change layeredProfile L m (deriv (slopeCost μ) t) ω a ≤ _ at hle
  rw [hb, hc] at hle
  simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [long_tilted_cost, long_tilted_cost]
  linarith only [hle]

/-- Minimize over the finite set of starts after minimizing separately at each start. -/
theorem long_priced_minimum (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (f : ℤ → EReal) (ω : Config 1)
    (hzero : ∃ y, f y = 0) (hfinite : {y : ℤ | f y ≠ ⊤}.Finite)
    (hpaths : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite)
    (hprof : ∀ a : ℤ, ∃ w : ℤ,
      layeredProfile L m (deriv (slopeCost μ) t) ω a =
        (layeredTime L 0 m ω a w : EReal) +
          ((-(deriv (slopeCost μ) t * ((w : ℝ) - a)) : ℝ) : EReal) ∧
      layeredTime L 0 m ω a w ≠ ⊤) :
    ∃ a b : ℤ, ∃ π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m b),
      IsLayeredWalk L 0 m π ∧ f a ≠ ⊤ ∧
      pricedCost μ t L 0 m f (fun _ => 0) ω π =
        layeredValue μ t L 0 m f (fun _ => 0) ω := by
  classical
  choose b π hπ hmin using fun a => long_fixed_start_minimum μ t L m ω a hpaths (hprof a)
  obtain ⟨y, hy⟩ := hzero
  obtain ⟨a, ha, hleast⟩ := Set.exists_min_image {y : ℤ | f y ≠ ⊤}
    (fun a => pricedCost μ t L 0 m f (fun _ => 0) ω (π a)) hfinite ⟨y,
      hy.trans_ne (EReal.coe_ne_top 0)⟩
  refine ⟨a, b a, π a, hπ a, ha, le_antisymm ?_ ?_⟩
  · refine le_iInf fun u => le_iInf fun v => le_iInf fun q => le_iInf fun hq => ?_
    by_cases hu : f u = ⊤
    · change _ ≤ f u + (↑(reducedCost μ t (deriv (slopeCost μ) t) ω q) : EReal) + 0
      rw [hu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), add_zero]
      exact le_top
    · exact (hleast u hu).trans (add_le_add_left (add_le_add_right
        (EReal.coe_le_coe_iff.mpr (hmin u v q hq)) _) _)
  · exact iInf_le_of_le a (iInf_le_of_le (b a) (iInf_le_of_le (π a) (iInf_le _ (hπ a))))

private theorem long_finite_walk_length_le (n : ℕ) (u : Vertex 1) :
    {q : Σ v, (latticeGraph 1).Walk u v | q.2.length ≤ n}.Finite := by
  induction n generalizing u with
  | zero =>
    apply (Set.finite_singleton (⟨u, SimpleGraph.Walk.nil⟩ :
      Σ v, (latticeGraph 1).Walk u v)).subset
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Set.mem_singleton _
    | cons h q =>
      exact (Nat.not_succ_le_zero _ hp).elim
  | succ n ih =>
    let prepend (a : (latticeGraph 1).neighborSet u)
        (q : Σ v, (latticeGraph 1).Walk a.val v) : Σ v, (latticeGraph 1).Walk u v :=
      ⟨q.1, q.2.cons a.property⟩
    have hfinite : (⋃ a : (latticeGraph 1).neighborSet u,
        prepend a '' {q : Σ v, (latticeGraph 1).Walk a.val v | q.2.length ≤ n}).Finite :=
      Set.finite_iUnion (fun a => (ih a.val).image (prepend a))
    refine ((Set.finite_singleton ⟨u, SimpleGraph.Walk.nil⟩).union hfinite).subset ?_
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Or.inl (Set.mem_singleton _)
    | @cons _ x _ h q =>
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, h⟩, ⟨⟨_, q⟩, Nat.le_of_succ_le_succ hp, rfl⟩⟩)

/-- Almost surely, only finitely many paths from a fixed vertex have a bounded primary cost. -/
theorem long_ae_finite_paths (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∀ᵐ ω ∂P, ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite := by
  obtain ⟨c₁, c₂, C, hc₁, hc₂, hC, hbound⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hU.assumptionW.2
  have hsum : Summable (fun n : ℕ => C * Real.exp (-(c₂ * n))) := by
    refine ((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc₂)).mul_left C).congr ?_
    intro n
    rw [mul_comm (n : ℝ) (-c₂), neg_mul]
  rw [ae_all_iff]
  intro u
  let E (n : ℕ) : Set (Config 1) :=
    {ω | ∃ (v : Vertex 1) (p : (latticeGraph 1).Walk u v), p.IsPath ∧ n ≤ p.length ∧
      (walkCost ω p : ℝ) ≤ c₁ * p.length}
  have hfin : (∑' n, P (E n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hC.le (Real.exp_nonneg _)) hsum]
    exact tsum_le_tsum (hbound P hP u)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨n, hn⟩ := hω.exists
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / c₁)
  refine (long_finite_walk_length_le (max n N) u).subset ?_
  rintro ⟨v, p⟩ ⟨hpath, hcost⟩
  change p.length ≤ max n N
  by_contra! hlong
  have hlen : N < p.length := (le_max_right n N).trans_lt hlong
  have hlarge : (M : ℝ) < c₁ * (p.length : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc₁).mp (hN.trans (by exact_mod_cast hlen))
  exact hn ⟨v, p, hpath, (le_max_left n N).trans hlong.le,
    (NNReal.coe_le_coe.mpr hcost).trans hlarge.le⟩

end FPPCurvature
