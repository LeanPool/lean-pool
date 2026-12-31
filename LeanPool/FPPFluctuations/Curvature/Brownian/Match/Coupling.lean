/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Geometry
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Comparison
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Order.Lattice

/-! Equality in law of the independent and adjacent joined costs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem match_measurable_strip_field (a b : ℤ)
    (u v : ℤ → ℤ → Vertex 1) :
    Measurable (fun ω : Config 1 => fun y j : ℤ => stripTime a b ω (u y j) (v y j)) :=
  measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun j => measurable_stripTime a b (u y j) (v
    y j)

theorem match_measurable_exit (N : ℕ) (q : ℝ) (y : ℤ) :
    Measurable fun ω => (corLinearExit 0 N q y ω).toReal := by
  simp_rw [join_corLinearExit_eq_iInf]
  exact (Measurable.iInf fun j =>
    (measurable_coe_ennreal_ereal.comp (measurable_stripTime 0 N (vtx 0 y) (vtx N j))).add_const
      _).ereal_toReal

theorem match_exit_finite_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t q κ : ℝ)
    (hκ : 0 < κ) (hq : |q| ≤ μ.val (pt2 0 1) - κ) (N : ℕ) (hN : 2 ≤ N) (y : ℤ) :
    ∀ᵐ ω ∂P, corLinearExit 0 N q y ω ≠ ⊥ ∧ corLinearExit 0 N q y ω ≠ ⊤ := by
  filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ t q κ hκ hq N hN y]
    with ω ⟨hb, ht, _⟩
  rw [corLinearExit_eq_regFlat_add μ t q N (by omega)]
  exact ⟨EReal.add_ne_bot_iff.mpr ⟨hb.ne', EReal.coe_ne_bot _⟩,
    (EReal.add_lt_top ht.ne (EReal.coe_ne_top _)).ne⟩

/-- The spatially joined strip on one environment has the same value law as two independent strips.
-/
private theorem match_joined_field_identDistrib (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (n N : ℕ) (q : ℝ) :
    IdentDistrib (fun ω => matchJoinedAt n N q (matchStripPair n ω))
      (matchJoinedAt n N q) P (P.prod P) := by
  let A (ω : Config 1) (y : ℤ) := stripTime 0 n ω (vtx 0 0) (vtx n y)
  let B (ω : Config 1) (y j : ℤ) := stripTime 0 N ω (vtx 0 y) (vtx N j)
  let G (ω : Config 1) := B (matchStripPair n ω).2
  have hA : Measurable A := measurable_pi_iff.mpr fun y => measurable_stripTime _ _ _ _
  have hB : Measurable B := match_measurable_strip_field 0 N (fun y _ => vtx 0 y) (fun _ j =>
    vtx N j)
  have hG' (ω : Config 1) (y j : ℤ) : G ω y j =
      stripTime n (n + N : ℕ) ω (vtx n y) (vtx (n + N : ℕ) j) :=
    match_stripTime_translate n N ω y j
  have hGe : G = fun ω y j => stripTime n (n + N : ℕ) ω (vtx n y) (vtx (n + N : ℕ) j) := by
    funext ω y j
    exact hG' ω y j
  have hG : Measurable G := by
    rw [hGe]
    exact match_measurable_strip_field n (n + N : ℕ) (fun y _ => vtx n y) (fun _ j => vtx (n + N :
      ℕ) j)
  let a (b : Bool) : ℤ := if b then n else 0
  let b (b : Bool) : ℤ := if b then (n + N : ℕ) else n
  have hab : Pairwise fun i j => b i ≤ a j ∨ b j ≤ a i := by
    intro i j hij
    cases i <;> cases j <;> simp_all [a, b]
  have hind := (iIndepFun_stripTime F P hP a b hab).indepFun (show false ≠ true by decide)
  have h₁ : Measurable fun f : Vertex 1 × Vertex 1 → ℝ≥0∞ => fun y : ℤ => f (vtx 0 0, vtx n y) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have h₂ : Measurable fun f : Vertex 1 × Vertex 1 → ℝ≥0∞ => fun y j : ℤ =>
      f (vtx n y, vtx (n + N : ℕ) j) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hAG : IndepFun A G P := by
    rw [hGe]
    exact hind.comp h₁ h₂
  have hGB : P.map G = P.map B := by
    have ht := IsIIDWeights.measurePreserving_translate hP (vtx n 0)
    change P.map (B ∘ translate (vtx n 0)) = _
    rw [← Measure.map_map hB ht.measurable, ht.map_eq]
  have he : IdentDistrib (fun ω => (A ω, G ω)) (Prod.map A B) P (P.prod P) :=
    ⟨(hA.prodMk hG).aemeasurable, (hA.prodMap hB).aemeasurable, by
      rw [hAG.map_prod_eq_prod_map_map hA.aemeasurable hG.aemeasurable, hGB,
        Measure.map_prod_map P P hA hB]⟩
  let f (z : (ℤ → ℝ≥0∞) × (ℤ → ℤ → ℝ≥0∞)) (y : ℤ) : ℝ := (z.1 y).toReal - q * y +
    (⨅ j : ℤ, (z.2 y j : EReal) + ((-(q * ((j : ℝ) - y)) : ℝ) : EReal)).toReal
  have hf : Measurable f := by
    refine measurable_pi_iff.mpr fun y => ?_
    have h₁ : Measurable fun z : (ℤ → ℝ≥0∞) × (ℤ → ℤ → ℝ≥0∞) => z.1 y :=
      (measurable_pi_apply y).comp measurable_fst
    have h₂ : Measurable fun z : (ℤ → ℝ≥0∞) × (ℤ → ℤ → ℝ≥0∞) => z.2 y :=
      (measurable_pi_apply y).comp measurable_snd
    exact (h₁.ennreal_toReal.sub_const _).add ((Measurable.iInf fun j =>
      (measurable_coe_ennreal_ereal.comp ((measurable_pi_apply j).comp h₂)).add_const
        _).ereal_toReal)
  change IdentDistrib (fun ω y => matchJoinedAt n N q (matchStripPair n ω) y)
    (fun z y => matchJoinedAt n N q z y) P (P.prod P)
  simp_rw [matchJoinedAt, join_corLinearExit_eq_iInf]
  exact he.comp hf

theorem match_joined_identDistrib (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (n N : ℕ) (q : ℝ) :
    IdentDistrib (fun ω => ⨅ y : ℤ, matchJoinedAt n N q (matchStripPair n ω) y)
      (fun z => ⨅ y : ℤ, matchJoinedAt n N q z y) P (P.prod P) :=
  (match_joined_field_identDistrib F P hP n N q).comp
    (Measurable.iInf fun y => measurable_pi_apply y)

theorem match_joined_ae_lower_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t q κ : ℝ)
    (hκ : 0 < κ) (hq : |q| ≤ μ.val (pt2 0 1) - κ) (n N : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N) :
    ∀ᵐ ω ∂P, ∀ y, (corLinearExit 0 (n + N : ℕ) q 0 ω).toReal ≤
      matchJoinedAt n N q (matchStripPair n ω) y := by
  have ht := IsIIDWeights.measurePreserving_translate hP (vtx n 0)
  have hfinite := ae_all_iff.mpr fun y => ht.quasiMeasurePreserving.ae
    (match_exit_finite_of_useful F hU P hP μ hμ t q κ hκ hq N hN y)
  filter_upwards [match_exit_finite_of_useful F hU P hP μ hμ t q κ hκ hq (n + N) (by omega) 0,
    hfinite] with ω hb hf y
  exact match_exit_le_joinedAt hn hN q ω hb.1 y (hf y).2

theorem match_joined_ae_bddBelow_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t q κ : ℝ)
    (hκ : 0 < κ) (hq : |q| ≤ μ.val (pt2 0 1) - κ) (n N : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N) :
    ∀ᵐ z ∂(P.prod P), BddBelow (range (matchJoinedAt n N q z)) := by
  apply (match_joined_field_identDistrib F P hP n N q).ae_snd
    (p := fun f => BddBelow (range f))
  · have he : {f : ℤ → ℝ | BddBelow (range f)} = ⋃ b : ℤ, ⋂ y : ℤ, {f | (b : ℝ) ≤ f y} := by
      ext f
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨⌊b⌋, fun y => (Int.floor_le b).trans (hb (mem_range_self y))⟩
      · rintro ⟨b, hb⟩
        exact ⟨b, by rintro _ ⟨y, rfl⟩; exact hb y⟩
    rw [he]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_pi_apply _)
  · filter_upwards [match_joined_ae_lower_of_useful F hU P hP μ hμ t q κ hκ hq n N hn hN] with ω hω
    exact ⟨_, by rintro _ ⟨y, rfl⟩; exact hω y⟩

end FPPCurvature
