/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkIndices
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ExteriorFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Marks
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! The retained exterior uses original prices, including auxiliary and translated weights. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Darts in a retained prefix have an unmarked tail, and those in a retained suffix have an
unmarked head. In either case the cost agrees with the original field. This holds for ordinary
pieces and for a retained part of the central option layer. -/
theorem hit_retained_costs_eq_original {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hr : 0 < (r : ℝ)) (hL : 1 ≤ k ^ 19) (s : ℕ) (hs : 1 ≤ s)
    (hR : (r : ℝ) = 2 * s * (k ^ 19 : ℕ))
    (ht : |t| ≤ 1) (hh : h ≤ 1) (hW : 1 ≤ scaleW μ r t)
    (hd : (respShift μ k t : ℝ) ≤ scaleW μ r t)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v) :
    let L := k ^ 19
    let d := respShift μ k t
    let oe := pairSite o ō e
    let O := siteVertex L d oe
    let a := siteShift L d o ō
    let X := siteVertex L d o
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    let ω := assignment C a e f (completion H a z' ζ)
    let ωe := sampleOf e z
    let central := fun v : Vertex 1 => |scaledU O r v| ≤ 1 ∧ |scaledY μ t O r v| ≤ D + 2
    (∀ i j : ℤ, ∀ {u v : Vertex 1} (p : (latticeGraph 1).Walk u v), IsLayeredWalk L i j p →
      ∀ n : ℕ,
      ((∀ m < n, ¬ hitMarkedIndex L box central p m) →
        kernelCost μ t (primaryField ω) (p.take n) = kernelCost μ t (primaryField ωe) (p.take n)) ∧
      ((∀ m, n < m → ¬ hitMarkedIndex L box central p m) →
        kernelCost μ t (primaryField ω) (p.drop n) = kernelCost μ t (primaryField ωe) (p.drop n))) ∧
    (∀ κ : OptionKind, ∀ {u v : Vertex 1} (p : (latticeGraph 1).Walk u v),
      IsLayeredWalk L oe.1 (oe.1 + 1) p → ∀ n : ℕ,
      ((∀ m < n, ¬ hitMarkedIndex L box central p m) →
        kernelCost μ t (κ.field L t d oe.1 (primaryField ω) (auxField ω)) (p.take n) =
          kernelCost μ t (κ.field L t d oe.1 (primaryField ωe) (auxField ωe)) (p.take n)) ∧
      ((∀ m, n < m → ¬ hitMarkedIndex L box central p m) →
        kernelCost μ t (κ.field L t d oe.1 (primaryField ω) (auxField ω)) (p.drop n) =
          kernelCost μ t (κ.field L t d oe.1 (primaryField ωe) (auxField ωe)) (p.drop n))) := by
  intro L d oe O a X C H ω ωe central
  have hr' : (r : ℝ) = (((2 : ℤ) * s : ℤ) : ℝ) * L := by
    push_cast
    exact hR
  have hcost (ω₀ ω₁ : Config 1) {u v : Vertex 1} (q : (latticeGraph 1).Walk u v)
      (heq : ∀ dart ∈ q.darts, ω₀ ⟨dart.edge, dart.edge_mem⟩ = ω₁ ⟨dart.edge, dart.edge_mem⟩) :
      kernelCost μ t ω₀ q = kernelCost μ t ω₁ q := by
    rw [sep_kernelCost_eq_reducedCost μ t ω₀ q htangent,
      sep_kernelCost_eq_reducedCost μ t ω₁ q htangent]
    exact hit_reducedCost_eq_on_darts μ t ω₀ ω₁ q heq
  have ordinary (dart : (latticeGraph 1).Dart)
      (hn : ¬ IsJoiningVertical L ⟨dart.edge, dart.edge_mem⟩) (hb : ¬ hitMarkedDart L box dart)
      (x : Vertex 1) (hx : x ∈ dart.edge) (hc : ¬ central x) :
      primaryField ω ⟨dart.edge, dart.edge_mem⟩ = primaryField ωe ⟨dart.edge, dart.edge_mem⟩ :=
    hit_primary_dart_eq_original hF hr hL (2 * s) hr' ht hh hW dart hn hb x hx hc
  have modified (κ : OptionKind) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (hp : IsLayeredWalk L oe.1 (oe.1 + 1) p) (dart : (latticeGraph 1).Dart) (hmem : dart ∈
      p.darts)
      (x : Vertex 1) (hx : x ∈ dart.edge) (hc : ¬ central x) :
      κ.field L t d oe.1 (primaryField ω) (auxField ω) ⟨dart.edge, dart.edge_mem⟩ =
        κ.field L t d oe.1 (primaryField ωe) (auxField ωe) ⟨dart.edge, dart.edge_mem⟩ := by
    obtain ⟨hn, hlo, hhi⟩ := hp.1 dart hmem
    have heq : layerOf L ⟨dart.edge, dart.edge_mem⟩ = (oe.1 : ℤ) := by omega
    exact hit_option_eq_of_no_central_mark hF hr hL s hs hR ht hh hW hd κ
      ⟨dart.edge, dart.edge_mem⟩ ⟨hn, heq⟩ ⟨x, hx, hc⟩
  have take_sub {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (n : ℕ) :
      (p.take n).darts.Sublist p.darts := by rw [Walk.darts_take]; exact List.take_sublist _ _
  have drop_sub {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (n : ℕ) :
      (p.drop n).darts.Sublist p.darts := by rw [Walk.darts_drop]; exact List.drop_sublist _ _
  constructor
  · intro i j u v p hp n
    constructor
    · intro hbefore
      apply hcost
      intro dart hmem
      obtain ⟨hc, hb⟩ := hit_take_darts_unmarked p n hbefore dart hmem
      exact ordinary dart (hp.1 dart ((take_sub p n).subset hmem)).1 hb _ (Sym2.mem_mk_left _ _) hc
    · intro hafter
      apply hcost
      intro dart hmem
      obtain ⟨hc, hb⟩ := hit_drop_darts_unmarked p n hafter dart hmem
      exact ordinary dart (hp.1 dart ((drop_sub p n).subset hmem)).1 hb _ (Sym2.mem_mk_right _ _) hc
  · intro κ u v p hp n
    constructor
    · intro hbefore
      apply hcost
      intro dart hmem
      exact modified κ p hp dart ((take_sub p n).subset hmem) _ (Sym2.mem_mk_left _ _)
        (hit_take_darts_unmarked p n hbefore dart hmem).1
    · intro hafter
      apply hcost
      intro dart hmem
      exact modified κ p hp dart ((drop_sub p n).subset hmem) _ (Sym2.mem_mk_right _ _)
        (hit_drop_darts_unmarked p n hafter dart hmem).1

end FPPCurvature
