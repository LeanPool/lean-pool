/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapFloors
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Core
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry

/-! Compactness and motion on the box-free joining pieces in the pasted test field. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Apply the field's motion estimate to a single slice, including the slice endpoints. -/
theorem hit_motion_on_slice {u v : Vertex 1} {L : ℕ} {i j : ℤ}
    (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1) (ω : Config 1)
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    (a b : ℕ) (hab : a ≤ b) (δ bound B : ℝ)
    (hδ₁ : δ ≤ 1) (hδab : |scaledU O r (p.getVert b) - scaledU O r (p.getVert a)| ≤ δ)
    (InSq : Vertex 1 → Prop) (ha : InSq (p.getVert a)) (hb : InSq (p.getVert b))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω ((p.drop a).take (b - a)) ≤ B)
    (hmotion : ∀ (u v : Vertex 1) (q : (latticeGraph 1).Walk u v), IsLayeredWalk L i j q →
      InSq u → InSq v → reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ B →
      ∀ a b, a ≤ q.length → b ≤ q.length → ∀ δ : ℝ, δ ≤ 1 →
        |scaledU O r (q.getVert b) - scaledU O r (q.getVert a)| ≤ δ →
        |scaledY μ t O r (q.getVert b) - scaledY μ t O r (q.getVert a)| ≤
          bound * (δ + (L : ℝ) / r) ^ (1 / 20 : ℝ)) :
    |scaledY μ t O r (p.getVert b) - scaledY μ t O r (p.getVert a)| ≤
      bound * (δ + (L : ℝ) / r) ^ (1 / 20 : ℝ) := by
  let q := (p.drop a).take (b - a)
  have he : (p.drop a).getVert (b - a) = p.getVert b := by rw [Walk.drop_getVert, Nat.add_sub_of_le
    hab]
  have hsub : q.darts.Sublist p.darts := by
    simp only [q, Walk.darts_take, Walk.darts_drop]
    exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hq : IsLayeredWalk L i j q :=
    ⟨fun dart hd => hp.1 dart (hsub.subset hd), hp.2.sublist (hsub.map _)⟩
  have hm := hmotion _ _ q hq ha (he ▸ hb) hcost 0 q.length (Nat.zero_le _) le_rfl δ hδ₁
  rw [Walk.getVert_zero, Walk.getVert_length, he] at hm
  exact hm hδab

/-- The box-free restrictions forming the core agree with the field used in the split
compactness estimate. The same field supplies all three pieces, even through the option layer. -/
theorem hit_core_height_in_pasted_field {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hL : 1 ≤ k ^ 19) (hh : h ≤ 1) {s : ℤ} (hs : h * r = (s : ℝ) * (k ^ 19 : ℕ))
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (κ : OptionKind) (cap C₂ : ℝ) :
    let L := k ^ 19
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let oe := pairSite o ō e
    let O := siteVertex L d oe
    let a := siteShift L d o ō
    let X := siteVertex L d o
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    let ω := assignment C a e f (completion H a z' ζ)
    let old := assignment C a e f z
    let φ := κ.field L t d oe.1 (primaryField ω) (auxField ω)
    let field : Config 1 := fun x => if layerOf L x = oe.1
      then φ x else if (oe.1 : ℤ) - s ≤ layerOf L x ∧ layerOf L x < oe.1 + s
        then primaryField ω x else primaryField old x
    κ.IsAdmissible (siteCell d oe.2) → oe.1 < pe.m →
    ∀ (W : OptionWalk L d pe.m oe.1 κ) (b a : ℕ),
      (HitOptionPosition.pre b).NoVisitBetween W box (.post a) →
      (∀ (c y e : ℤ) (p : (latticeGraph 1).Walk (W.pre.getVert b) (cutSite L c y))
        (q : (latticeGraph 1).Walk (cutSite L c (y - e)) (W.post.getVert a)),
        0 ≤ e → e ≤ d → IsLayeredWalk L 0 c p → IsLayeredWalk L c pe.m q →
        reducedCost μ t (deriv (slopeCost μ) t) field p +
          reducedCost μ t (deriv (slopeCost μ) t) field q ≤ cap →
        (∀ v ∈ p.support, |scaledY μ t O r v| ≤ C₂) ∧ (∀ v ∈ q.support, |scaledY μ t O r v| ≤ C₂)) →
      kernelCost μ t (primaryField ω) (W.pre.drop b) + kernelCost μ t φ W.mid +
        kernelCost μ t (primaryField ω) (W.post.take a) ≤ cap →
      (∀ n, b ≤ n → n ≤ W.pre.length → |scaledY μ t O r (W.pre.getVert n)| ≤ C₂) ∧
      (∀ v ∈ W.mid.support, |scaledY μ t O r v| ≤ C₂) ∧
      (∀ n, n ≤ a → |scaledY μ t O r (W.post.getVert n)| ≤ C₂) := by
  intro L d pe oe O a X C H ω old φ field hκ hi W b c hno hbound hcost
  have hp : reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) (W.pre.drop b) =
      reducedCost μ t (deriv (slopeCost μ) t) field (W.pre.drop b) := by
    refine hit_gap_cost_eq_shell_field hF hL hh hs _ (fun j => (hno j).1) (fun dart hm => ?_) κ
    have hm' : dart ∈ W.pre.darts := by
      rw [Walk.darts_drop] at hm
      exact (List.drop_sublist _ _).subset hm
    obtain ⟨hn, _, hj⟩ := W.pre_layered.1 dart hm'
    exact ⟨hn, ne_of_lt hj⟩
  have hq : reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) (W.post.take c) =
      reducedCost μ t (deriv (slopeCost μ) t) field (W.post.take c) := by
    refine hit_gap_cost_eq_shell_field hF hL hh hs _ (fun j => (hno j).2) (fun dart hm => ?_) κ
    have hm' : dart ∈ W.post.darts := by
      rw [Walk.darts_take] at hm
      exact (List.take_sublist _ _).subset hm
    obtain ⟨hn, hj, _⟩ := W.post_layered.1 dart hm'
    exact ⟨hn, show layerOf L ⟨dart.edge, dart.edge_mem⟩ ≠ (oe.1 : ℤ) from by omega⟩
  have hm := hit_mid_cost_eq_shell_field μ t L d κ (primaryField ω) (auxField ω)
    (fun x => if (oe.1 : ℤ) - s ≤ layerOf L x ∧ layerOf L x < oe.1 + s
      then primaryField ω x else primaryField old x) W.mid W.mid_layered
  rw [sep_kernelCost_eq_reducedCost μ t (primaryField ω) _ htangent,
    sep_kernelCost_eq_reducedCost μ t φ _ htangent,
    sep_kernelCost_eq_reducedCost μ t (primaryField ω) _ htangent, hp, hm, hq] at hcost
  apply hit_core_height_of_split_bound μ t L d pe.m oe.1 κ (siteCell d oe.2) hκ hi W field b c
    O r cap C₂ hcost
  intro c y e p q he₀ he₁ hp hq hcost
  exact hbound c y e p q he₀ he₁ hp hq hcost

end FPPCurvature
