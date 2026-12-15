/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.LayeredValue
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! The two approaching walks supplied by the encounter on the original sample. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem sep_cutPoint_append {L : ℕ} {u x v : Vertex 1} {i j k : ℤ}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hp : IsLayeredWalk L i j p) (hq : IsLayeredWalk L j k q) :
    cutPoint L j (p.append q) = x := by
  let f := fun d : (latticeGraph 1).Dart => decide (j ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have hp' : p.darts.findIdx f = p.darts.length :=
    List.findIdx_eq_length_of_false fun d hd => decide_eq_false (not_le_of_gt (hp.1 d hd).2.2)
  have hq' : q.darts.findIdx f = 0 := by
    cases h : q.darts with
    | nil => rfl
    | cons d ds =>
      have hd : d ∈ q.darts := by rw [h]; exact List.mem_cons_self
      rw [List.findIdx_cons]
      simp only [f, decide_eq_true (hq.1 d hd).2.1, ite_true]
  have hi : cutIndex L j (p.append q) = p.length := by
    change (p.append q).darts.findIdx f = p.length
    rw [Walk.darts_append, List.findIdx_append, hp', hq']
    simp
  rw [cutPoint, hi, Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]

private theorem sep_cut_le_of_layered {L : ℕ} (hL : 1 ≤ L) {i j y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (hp : IsLayeredWalk L i j p) :
    i ≤ j := by
  by_contra! hji
  have hn : p.darts = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    exact (not_lt_of_ge (hji.le.trans (hp.1 d hd).2.1)) (hp.1 d hd).2.2
  have hz : p.length = 0 := by rw [← Walk.length_darts, hn]; rfl
  have hv := Walk.getVert_length p
  rw [hz, Walk.getVert_zero] at hv
  have hc : i * (L : ℤ) = j * (L : ℤ) := congrArg Prod.fst hv
  exact hji.ne (mul_right_cancel₀ (by omega : (L : ℤ) ≠ 0) hc.symm)

private theorem sep_mem_walkEdgeSet {u v : Vertex 1} {p : (latticeGraph 1).Walk u v}
    {d : (latticeGraph 1).Dart} (hd : d ∈ p.darts) :
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ walkEdgeSet p :=
  List.mem_map.mpr ⟨d, hd, rfl⟩

/-- An encounter on the original sample supplies the approaching full walks. -/
theorem exists_isApproachWitness_of_useful_of_inputs
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (_h₀ : ℝ) (_hh₀ : 0 < _h₀) (_hh₀' : _h₀ < 1 / 10000) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ (pr : LayerProblem) (o : Site)
      (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample),
      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
      ∃ π : Cls → FullWalk (k ^ 19) pr.m,
        IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
          (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
          (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) ω π := by
  classical
  refine ⟨1, ?_⟩
  intro k hk t ht pr o c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r ω hinput
  let L := k ^ 19
  have hL : 1 ≤ L := pow_pos (by omega : 0 < k) _
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  obtain ⟨_, _, _, _, _, _, henc, _⟩ := hinput
  obtain ⟨a, z, y, p, q, hw, hd⟩ := henc
  have hpm : (o.1 : ℤ) ≤ pr.m := sep_cut_le_of_layered hL (q 0) (hw 0).2.1
  let W (J : Fin 2) : FullWalk L pr.m :=
    ⟨a J, z J, (p J).append (q J), IsLayeredWalk.append (Int.natCast_nonneg _) hpm
      (hw J).1 (hw J).2.1⟩
  let π : Cls → FullWalk L pr.m := fun
    | .A => W 0
    | .B => W 1
  have hJ (J : Fin 2) : a J ∈ pr.grp (problemCls J) := by
    by_contra ha
    apply (hw J).2.2.1
    simp only [pricedCost, problemInitPrice, ite_eq_right ha, problemFinalPrice, EReal.top_add_coe]
  have hval (J : Fin 2) :
      fullValue μ t L pr (problemCls J) (primaryField ω) (W J) ≤
        levelMin μ t L pr (problemCls J) (primaryField ω) +
          ((Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ L t : ℝ) : EReal) := by
    rw [← pricedCost_eq_fullValue_of_inputs h_kernelPrice_eq_tangentLine
        F hU P hP μ hμ t ht' L pr J (primaryField ω) (W J),
      ← layeredValue_eq_levelMin_of_inputs h_kernelPrice_eq_tangentLine
        F hU P hP μ hμ t ht' L hL pr J ⟨a J, hJ J⟩ (primaryField ω)]
    exact (hw J).2.2.2.2.1
  have hheight (J : Fin 2) :
      |lineOffset t 0 ((cutPoint L o.1 (W J).walk) - siteVertex L (respShift μ k t) o)| ≤
        Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ L t := by
    change |lineOffset t 0 (cutPoint L o.1 ((p J).append (q J)) - _)| ≤ _
    rw [sep_cutPoint_append _ _ (hw J).1 (hw J).2.1]
    exact (hw J).2.2.2.2.2.1
  refine ⟨π, fun J => ?_, ?_⟩
  · cases J
    · exact ⟨hval 0, hheight 0⟩
    · exact ⟨hval 1, hheight 1⟩
  · intro d hdA e hdB hde
    by_contra hn
    have splitDart (J : Fin 2) (f : (latticeGraph 1).Dart)
        (hf : f ∈ (W J).walk.darts) (hl : ¬ (o.1 : ℤ) ≤ layerOf L ⟨f.edge, f.edge_mem⟩) :
        f ∈ (p J).darts := by
      change f ∈ ((p J).append (q J)).darts at hf
      rw [Walk.darts_append, List.mem_append] at hf
      exact hf.resolve_right fun he => hl ((hw J).2.1.1 f he).2.1
    have heq : (⟨d.edge, d.edge_mem⟩ : Edge 1) = ⟨e.edge, e.edge_mem⟩ := Subtype.ext hde
    have hn' : ¬ (o.1 : ℤ) ≤ layerOf L ⟨e.edge, e.edge_mem⟩ := by rwa [← heq]
    have hda := sep_mem_walkEdgeSet (splitDart 0 d hdA hn)
    have hdb := sep_mem_walkEdgeSet (splitDart 1 e hdB hn')
    rw [← heq] at hdb
    exact Set.disjoint_left.mp hd hda hdb


end FPPCurvature
