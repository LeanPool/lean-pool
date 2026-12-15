/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationSetup
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-! # Edge dependence of the length-restricted passage time -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem scLargeUpper_vertex_bound {u v z : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hz : z ∈ p.support) :
    |(z.1 : ℝ) - (u.1 : ℝ)| ≤ p.length := by
  classical
  have h := (l1Dist_le_length (p.takeUntil z hz)).trans (p.length_takeUntil_le_length hz)
  have hf : (u.1 - z.1).natAbs ≤ l1Dist u z := Nat.le_add_right _ _
  have hcast : ((u.1 - z.1).natAbs : ℝ) ≤ p.length := by exact_mod_cast hf.trans h
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, abs_sub_comm] at hcast
  exact hcast

private theorem scLargeUpper_edge_bound {u v : Vertex 1} {R : ℕ}
    {S : Finset (Edge 1)} (hS : S ∈ pathFamily u v R) {e : Edge 1} (he : e ∈ S)
    {z : Vertex 1} (hz : z ∈ (e : Sym2 (Vertex 1))) :
    |(z.1 : ℝ) - (u.1 : ℝ)| ≤ R := by
  obtain ⟨p, _, hp, rfl⟩ := mem_pathFamily.mp hS
  have he' : (e : Sym2 (Vertex 1)) ∈ p.edges := by
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact List.mem_map.mpr ⟨d, hd, congrArg Subtype.val heq⟩
  exact (scLargeUpper_vertex_bound p (p.mem_support_of_mem_edges he' hz)).trans
    (by exact_mod_cast hp)

private noncomputable def scLargeUpper_extend (E : Set (Edge 1)) (f : E → ℝ≥0) : Config 1 := by
  classical
  exact fun e => if h : e ∈ E then f ⟨e, h⟩ else 0

private theorem scLargeUpper_extend_measurable (E : Set (Edge 1)) :
    Measurable (scLargeUpper_extend E) := by
  apply measurable_pi_iff.mpr
  intro e
  classical
  by_cases h : e ∈ E
  · simpa only [scLargeUpper_extend, dite_eq_left h] using
      (measurable_pi_apply (⟨e, h⟩ : E) : Measurable (fun f : E → ℝ≥0 => f ⟨e, h⟩))
  · simpa only [scLargeUpper_extend, dite_eq_right h] using
      (measurable_const (a := (0 : ℝ≥0)) : Measurable (fun _ : E → ℝ≥0 => (0 : ℝ≥0)))

private theorem scLargeUpper_minCost_congr {S : Finset (Finset (Edge 1))} {hS : S.Nonempty}
    {ω ω' : Config 1} (h : ∀ F ∈ S, ∀ e ∈ F, ω e = ω' e) :
    minCost S hS ω = minCost S hS ω' := by
  unfold minCost
  exact Finset.inf'_congr hS rfl fun F hF => Finset.sum_congr rfl fun e he => congrArg _ (h F hF e
    he)

/-- Length-restricted times are independent when the supporting longitudinal bands are separated. -/
theorem scLargeUpper_iIndep_restricted {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (α a c : ℝ)
    {ι : Type*} (u v : ι → Vertex 1)
    (hsep : Pairwise fun i j =>
      (restrictLength F α a c (u i) (v i) : ℝ) + restrictLength F α a c (u j) (v j) <
        |((u i).1 : ℝ) - ((u j).1 : ℝ)|) :
    iIndepFun (fun i => restrictedTime F α a c (u i) (v i)) P := by
  classical
  let R (i : ι) := restrictLength F α a c (u i) (v i)
  let E (i : ι) : Set (Edge 1) :=
    {e | ∀ z ∈ (e : Sym2 (Vertex 1)), |(z.1 : ℝ) - ((u i).1 : ℝ)| ≤ R i}
  have hdis : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    obtain ⟨z, hz⟩ : ∃ z, z ∈ (e : Sym2 (Vertex 1)) :=
      Sym2.inductionOn e.val fun x y => ⟨x, Sym2.mem_mk_left x y⟩
    have ht := abs_sub_le ((u i).1 : ℝ) z.1 (u j).1
    rw [abs_sub_comm ((u i).1 : ℝ) z.1] at ht
    exact (hsep hij).not_ge (ht.trans (add_le_add (hi z hz) (hj z hz)))
  let G (i : ι) (f : E i → ℝ≥0) :=
    restrictedTime F α a c (u i) (v i) (scLargeUpper_extend (E i) f)
  have hG (i : ι) : Measurable (G i) :=
    (measurable_restrictedTime (u i) (v i)).comp (scLargeUpper_extend_measurable _)
  have heq (i : ι) (ω : Config 1) :
      G i (fun e => ω e) = restrictedTime F α a c (u i) (v i) ω := by
    apply scLargeUpper_minCost_congr
    intro S hS e he
    have hh : e ∈ E i := fun z hz => scLargeUpper_edge_bound hS he hz
    simp only [scLargeUpper_extend, dite_eq_left hh]
  rw [IsIIDWeights.eq_infinitePi hP]
  simpa only [heq] using
    Infra.EfronStein.iIndepFun_comp_restrict_infinitePi (fun _ : Edge 1 => F) E hdis G hG

end FPPLattice
