/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Ends.WalkValue
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import Mathlib.Tactic.FinCases
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Lex
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Full-walk witnesses obtained at a contributing cutoff. -/

public section

open MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A minimized prefix extended to a near-optimal ordinary full walk. -/
structure EndsCutWalk (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) (c : ℕ) (y : ℤ) (δ : ℝ) where
  /-- Starting height at cut zero. -/
  start : ℤ
  /-- Finishing height at the terminal cut of the layer problem. -/
  finish : ℤ
  /-- Prefix from the initial cut to the prescribed height on cut `c`. -/
  pre : (latticeGraph 1).Walk (cutSite L 0 start) (cutSite L c y)
  /-- Suffix from the prescribed cut vertex to the terminal cut. -/
  suffix : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m finish)
  start_mem : start ∈ pr.grp J
  prefix_layered : IsLayeredWalk L 0 c pre
  suffix_layered : IsLayeredWalk L c pr.m suffix
  prefix_min : arrival μ t L pr J ω 0 start + (kernelCost μ t ω pre : EReal) =
    arrival μ t L pr J ω c y
  slack : ∀ hc : c ≤ pr.m,
    fullValue μ t L pr J ω
      ⟨start, finish, pre.append suffix, IsLayeredWalk.append (Int.natCast_nonneg _)
        (by exact_mod_cast hc) prefix_layered suffix_layered⟩ ≤
      levelMin μ t L pr J ω + (δ : EReal)

/-- A finite near-optimal split value supplies a minimized prefix with a near-optimal continuation.
-/
theorem ends_nonempty_cutWalk_of_near (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (c : ℕ) (hc : c ≤ pr.m) (y : ℤ) (b : ℝ) (hb : 0 < b)
    (hf : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite)
    (ha : arrival μ t L pr J ω c y ≠ ⊥ ∧ arrival μ t L pr J ω c y ≠ ⊤)
    (hH : continuation μ t L pr ω c y ≠ ⊥ ∧ continuation μ t L pr ω c y ≠ ⊤)
    (hnear : arrival μ t L pr J ω c y + continuation μ t L pr ω c y ≤
      levelMin μ t L pr J ω + (b : EReal)) :
    Nonempty (EndsCutWalk μ t L pr J ω c y (b + b)) := by
  obtain ⟨a, p, ha', hp, hv⟩ := ends_exists_minimizing_prefix μ t L pr J ω c y hf ha.1 ha.2
  obtain ⟨w, q, hq, hv'⟩ := ends_exists_suffix_of_near μ t L pr J ω c hc p hp hv b b hb
    ⟨hH.2, hH.1⟩ hnear
  exact ⟨⟨a, w, p, q, ha', hp, hq, hv, fun _ => hv'⟩⟩

/-- Both heights next to the cutoff are at most one cell width from the cell's base. -/
theorem ends_siteCell_adjacent_bounds {d : ℕ} {j z : ℤ} (hz : z ∈ siteCell d j) :
    |(z : ℝ) - ((j * d : ℤ) : ℝ)| ≤ d ∧
      |((z + 1 : ℤ) : ℝ) - ((j * d : ℤ) : ℝ)| ≤ d := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hz
  have hhi' : z + 1 ≤ j * d + d := by rw [← add_one_mul]; omega
  have he₁ : 0 ≤ (z : ℝ) - ((j * d : ℤ) : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlo)
  have he₂ : 0 ≤ ((z + 1 : ℤ) : ℝ) - ((j * d : ℤ) : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast (show j * d ≤ z + 1 by omega))
  have hu : ((z + 1 : ℤ) : ℝ) ≤ ((j * d : ℤ) : ℝ) + (d : ℝ) := by exact_mod_cast hhi'
  rw [abs_of_nonneg he₁, abs_of_nonneg he₂]
  push_cast at hu ⊢
  constructor <;> linarith only [hu]

/-- Two full walks split at the same cut, together with their class prices and common slack. -/
structure EndsPair (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (i : ℕ) (b : ℝ) where
  /-- Starting height of each of the two walks. -/
  start : Fin 2 → ℤ
  /-- Terminal height of each of the two walks. -/
  finish : Fin 2 → ℤ
  /-- Height of each walk on the shared cut. -/
  height : Fin 2 → ℤ
  /-- Prefix of each walk up to the shared cut. -/
  pre : ∀ J, (latticeGraph 1).Walk (cutSite L 0 (start J)) (cutSite L i (height J))
  /-- Suffix of each walk after the shared cut. -/
  post : ∀ J, (latticeGraph 1).Walk (cutSite L i (height J)) (cutSite L pr.m (finish J))
  pre_layered : ∀ J, IsLayeredWalk L 0 i (pre J)
  post_layered : ∀ J, IsLayeredWalk L i pr.m (post J)
  start_mem : ∀ J, start J ∈ pr.grp (problemCls J)
  slack : ∀ (J) (hi : i ≤ pr.m),
    fullValue μ t L pr (problemCls J) ω
      ⟨start J, finish J, (pre J).append (post J), IsLayeredWalk.append (Int.natCast_nonneg _)
        (by exact_mod_cast hi) (pre_layered J) (post_layered J)⟩ ≤
      levelMin μ t L pr (problemCls J) ω + (b : EReal)
  disjoint : Disjoint (walkEdgeSet (pre 0)) (walkEdgeSet (pre 1))

/-- Join the initial and terminal walks at the central cut to obtain a full layered walk. -/
@[expose] def EndsPair.walk {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω : Config 1} {i : ℕ} {b : ℝ} (W : EndsPair μ t L pr ω i b) (hi : i ≤ pr.m) (J : Fin 2) :
    FullWalk L pr.m :=
  ⟨W.start J, W.finish J, (W.pre J).append (W.post J),
    IsLayeredWalk.append (Int.natCast_nonneg _) (by exact_mod_cast hi) (W.pre_layered J)
      (W.post_layered J)⟩

theorem ends_pair_walkCutHeight {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω : Config 1} {i : ℕ} {b : ℝ} (W : EndsPair μ t L pr ω i b) (hL : 1 ≤ L)
    (hi : i ≤ pr.m) (J : Fin 2) : walkCutHeight L i (W.walk hi J).walk = W.height J :=
  walkCutHeight_eq_of_append hL _ _ (W.pre_layered J) (W.post_layered J)

theorem ends_pair_of_cutWalks {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω : Config 1} {i : ℕ} {b : ℝ} {y z : ℤ}
    (A : EndsCutWalk μ t L pr .A ω i y b) (B : EndsCutWalk μ t L pr .B ω i z b)
    (hdisj : Disjoint (walkEdgeSet A.pre) (walkEdgeSet B.pre)) :
    ∃ W : EndsPair μ t L pr ω i b, W.height 0 = y ∧ W.height 1 = z := by
  let pre : ∀ J : Fin 2, (latticeGraph 1).Walk
      (cutSite L 0 (![A.start, B.start] J)) (cutSite L i (![y, z] J)) :=
    Fin.cases A.pre (Fin.cases B.pre (fun j => nomatch j))
  let post : ∀ J : Fin 2, (latticeGraph 1).Walk
      (cutSite L i (![y, z] J)) (cutSite L pr.m (![A.finish, B.finish] J)) :=
    Fin.cases A.suffix (Fin.cases B.suffix (fun j => nomatch j))
  let W : EndsPair μ t L pr ω i b :=
    { start := ![A.start, B.start]
      finish := ![A.finish, B.finish]
      height := ![y, z]
      pre := pre
      post := post
      pre_layered := by intro J; fin_cases J; exacts [A.prefix_layered, B.prefix_layered]
      post_layered := by intro J; fin_cases J; exacts [A.suffix_layered, B.suffix_layered]
      start_mem := by intro J; fin_cases J; exacts [A.start_mem, B.start_mem]
      slack := by intro J hi; fin_cases J; exacts [A.slack hi, B.slack hi]
      disjoint := hdisj }
  exact ⟨W, rfl, rfl⟩


/-- Two selected walks with different heights at cut `i` have disjoint prefixes there. -/
theorem ends_pair_of_lex (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (ω : RSample)
    {L : ℕ} (hL : 1 ≤ L) {i : ℕ} (hi : i ≤ pr.m)
    (A B : FullWalk L pr.m) (hA : IsLexOptimal μ t L pr .A ω A)
    (hB : IsLexOptimal μ t L pr .B ω B)
    (huniq : ∃! X : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω X)
    (hfin : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (hne : walkCutHeight L i A.walk ≠ walkCutHeight L i B.walk)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ W : EndsPair μ t L pr (primaryField ω) i b, W.walk hi 0 = A ∧ W.walk hi 1 = B := by
  classical
  let V : Fin 2 → FullWalk L pr.m := ![A, B]
  have hv (J : Fin 2) : IsLexOptimal μ t L pr (problemCls J) ω (V J) := by
    fin_cases J
    · exact hA
    · exact hB
  have hs (J : Fin 2) : (V J).y₀ ∈ pr.grp (problemCls J) := by
    by_contra hn
    have hh := (hv J).1
    rw [ends_fullValue_eq, ite_eq_right hn] at hh
    exact hfin _ hh.symm
  have he (J : Fin 2) := exists_append_walkCutHeight hL (Int.natCast_nonneg i)
    (show (i : ℤ) ≤ pr.m by exact_mod_cast hi) (V J).walk (V J).layered
  choose p q he hp hq using he
  have hdisj : Disjoint (walkEdgeSet (p 0)) (walkEdgeSet (p 1)) := by
    rw [Set.disjoint_left]
    intro e ha hb
    change e.val ∈ (p 0).edges at ha
    change e.val ∈ (p 1).edges at hb
    have ha' : e.val ∈ A.walk.edges := by
      change e.val ∈ (V 0).walk.edges
      rw [he 0, Walk.edges_append]
      exact List.mem_append_left _ ha
    have hb' : e.val ∈ B.walk.edges := by
      change e.val ∈ (V 1).walk.edges
      rw [he 1, Walk.edges_append]
      exact List.mem_append_left _ hb
    rw [Walk.edges_eq_map_darts] at ha
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp ha
    have hd' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
    have hl := (hp 0).1 d hd |>.2.2
    rw [hd'] at hl
    exact hne (ends_lex_cutHeight_eq_of_common_edge μ t pr ω A B hA hB
      (hs 0) (hs 1) huniq ha' hb' hl)
  let W : EndsPair μ t L pr (primaryField ω) i b :=
    { start := fun J => (V J).y₀
      finish := fun J => (V J).y₁
      height := fun J => walkCutHeight L i (V J).walk
      pre := p
      post := q
      pre_layered := hp
      post_layered := hq
      start_mem := hs
      slack := by
        intro J hj
        have h : fullValue μ t L pr (problemCls J) (primaryField ω)
          ⟨(V J).y₀, (V J).y₁, (p J).append (q J), IsLayeredWalk.append (Int.natCast_nonneg _)
            (by exact_mod_cast hj) (hp J) (hq J)⟩ =
            levelMin μ t L pr (problemCls J) (primaryField ω) := by
          simpa only [fullValue, he J] using (hv J).1
        rw [h]
        simpa only [add_zero] using add_le_add_right (EReal.coe_nonneg.mpr hb)
          (levelMin μ t L pr (problemCls J) (primaryField ω))
      disjoint := hdisj }
  have hw (J : Fin 2) : W.walk hi J = V J := by
    let wrap (r : {r : (latticeGraph 1).Walk (cutSite L 0 (V J).y₀) (cutSite L pr.m (V J).y₁) //
        IsLayeredWalk L 0 pr.m r}) : FullWalk L pr.m := ⟨(V J).y₀, (V J).y₁, r.val, r.property⟩
    let r : {r : (latticeGraph 1).Walk (cutSite L 0 (V J).y₀) (cutSite L pr.m (V J).y₁) //
        IsLayeredWalk L 0 pr.m r} := ⟨(p J).append (q J), IsLayeredWalk.append
          (Int.natCast_nonneg _) (by exact_mod_cast hi) (hp J) (hq J)⟩
    have hr : r = ⟨(V J).walk, (V J).layered⟩ := Subtype.ext (he J).symm
    exact congrArg wrap hr
  exact ⟨W, hw 0, hw 1⟩

end FPPCurvature
