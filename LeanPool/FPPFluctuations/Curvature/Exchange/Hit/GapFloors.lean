/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.PositionCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.SplitGaps
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry

/-! Lower bounds on box-free portions of an option with endpoints in the tested square. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

namespace HitOptionPosition

variable {L d m i : ℕ} {κ : OptionKind}

/-- No box is visited by any of the restrictions lying between the two positions. Only the
ordinary prefix and suffix can visit a box, since the four boxes avoid the central layer. -/
def NoVisitBetween (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1)) :
    HitOptionPosition → HitOptionPosition → Prop
  | .pre a, .pre b => ∀ j, ¬ VisitsBox L (box j) ((W.pre.drop a).take (b - a))
  | .pre a, .mid _ => ∀ j, ¬ VisitsBox L (box j) (W.pre.drop a)
  | .pre a, .post b =>
    ∀ j, ¬ VisitsBox L (box j) (W.pre.drop a) ∧ ¬ VisitsBox L (box j) (W.post.take b)
  | .mid _, .mid _ => True
  | .mid _, .post b => ∀ j, ¬ VisitsBox L (box j) (W.post.take b)
  | .post a, .post b => ∀ j, ¬ VisitsBox L (box j) ((W.post.drop a).take (b - a))
  | _, _ => False

private theorem hit_gap_of_darts_sublist {i j : ℤ} {u v u' v' : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk u' v'}
    (hp : IsLayeredWalk L i j p) (h : q.darts.Sublist p.darts) :
    IsLayeredWalk L i j q :=
  ⟨fun dart hd => hp.1 dart (h.subset hd), hp.2.sublist (h.map _)⟩

private theorem hit_gap_layered_drop {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p) (a : ℕ) :
    IsLayeredWalk L i j (p.drop a) := by
  apply hit_gap_of_darts_sublist hp
  rw [Walk.darts_drop]
  exact List.drop_sublist _ _

private theorem hit_gap_layered_take {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p) (a : ℕ) :
    IsLayeredWalk L i j (p.take a) := by
  apply hit_gap_of_darts_sublist hp
  rw [Walk.darts_take]
  exact List.take_sublist _ _

/-- Apply the ordinary and split gap floors in the same pasted field. Each ordinary
box-free portion agrees with that field and the middle portion reads its central modification. -/
theorem gap_floor_of_pasted_field {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hL : 1 ≤ k ^ 19) (hh : h ≤ 1) {s : ℤ} (hs : h * r = (s : ℝ) * (k ^ 19 : ℕ))
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (κ : OptionKind) (InSq : Vertex 1 → Prop) (floor : ℝ) :
    let L := k ^ 19
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let oe := pairSite o ō e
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
    (∀ (i j : ℤ) (u v : Vertex 1) (p : (latticeGraph 1).Walk u v), IsLayeredWalk L i j p →
      InSq u → InSq v → floor ≤ reducedCost μ t (deriv (slopeCost μ) t) field p) →
    (∀ (a c b : ℤ) (x z : Vertex 1) (y e : ℤ), 0 ≤ e → e ≤ d →
      ∀ (p : (latticeGraph 1).Walk x (cutSite L c y))
        (q : (latticeGraph 1).Walk (cutSite L c (y - e)) z),
        IsLayeredWalk L a c p → IsLayeredWalk L c b q → InSq x → InSq z →
        floor ≤ reducedCost μ t (deriv (slopeCost μ) t) field p +
          reducedCost μ t (deriv (slopeCost μ) t) field q) →
    ∀ (W : OptionWalk L d pe.m oe.1 κ) (p q : HitOptionPosition),
      p.InSupport W → p.index W ≤ q.index W → p.NoVisitBetween W box q →
      InSq (p.vertex W) → InSq (q.vertex W) →
      floor ≤ q.cost μ t W (primaryField ω) (auxField ω) - p.cost μ t W (primaryField ω) (auxField
      ω) := by
  intro L d pe oe a X C H ω old φ field hκ hi hsingle hsplit W p q hpq horder hno hp hq
  have ordinary {i j : ℤ} {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
      (hγ : IsLayeredWalk L i j γ) (haway : j ≤ oe.1 ∨ (oe.1 : ℤ) + 1 ≤ i)
      (hn : ∀ i, ¬ VisitsBox L (box i) γ) :
      kernelCost μ t (primaryField ω) γ = reducedCost μ t (deriv (slopeCost μ) t) field γ := by
    rw [sep_kernelCost_eq_reducedCost μ t (primaryField ω) γ htangent]
    refine hit_gap_cost_eq_shell_field hF hL hh hs γ hn (fun dart hm => ?_) κ
    obtain ⟨hd, hlo, hhi⟩ := hγ.1 dart hm
    have he : layerOf L ⟨dart.edge, dart.edge_mem⟩ ≠ (oe.1 : ℤ) := by
      rcases haway with h | h <;> omega
    exact ⟨hd, he⟩
  have modified {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
      (hγ : IsLayeredWalk L oe.1 (oe.1 + 1) γ) :
      kernelCost μ t φ γ = reducedCost μ t (deriv (slopeCost μ) t) field γ := by
    rw [sep_kernelCost_eq_reducedCost μ t φ γ htangent]
    exact hit_mid_cost_eq_shell_field μ t L d κ (primaryField ω) (auxField ω)
      (fun x => if (oe.1 : ℤ) - s ≤ layerOf L x ∧ layerOf L x < oe.1 + s
        then primaryField ω x else primaryField old x) γ hγ
  obtain ⟨hpreMid, hmidPost, hprePost⟩ :=
    hit_option_transition_gap_floor μ t L d pe.m oe.1 κ (siteCell d oe.2)
      hκ hi W field InSq floor hsplit
  cases p <;> cases q
  all_goals simp only [index, InSupport, vertex, NoVisitBetween] at horder hpq hno hp hq
  · rename_i a b
    have hh := (cost_sub_same_piece μ t W (primaryField ω) (auxField ω) htangent a b horder).1
    rw [hh]
    have hγ := hit_gap_layered_take (W.pre.drop a) (hit_gap_layered_drop W.pre W.pre_layered a) (b -
    a)
    have he := ordinary _ hγ (Or.inl le_rfl) hno
    rw [sep_kernelCost_eq_reducedCost μ t (primaryField ω) _ htangent] at he
    have hv : (W.pre.drop a).getVert (b - a) = W.pre.getVert b := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le horder]
    have hf := hsingle _ _ _ _ _ hγ hp (hv ▸ hq)
    rw [compact_segmentReduced_eq _ _ _ _ horder, he]
    exact hf
  · rename_i a b
    rw [(cost_sub_across_pieces μ t W (primaryField ω) (auxField ω) a b).1,
      ordinary _ (hit_gap_layered_drop W.pre W.pre_layered a) (Or.inl le_rfl) hno,
      modified _ (hit_gap_layered_take W.mid W.mid_layered b)]
    exact hpreMid a b hp hq
  · rename_i a b
    rw [(cost_sub_across_pieces μ t W (primaryField ω) (auxField ω) a b).2.2,
      ordinary _ (hit_gap_layered_drop W.pre W.pre_layered a) (Or.inl le_rfl) (fun j => (hno j).1),
      modified _ W.mid_layered,
      ordinary _ (hit_gap_layered_take W.post W.post_layered b) (Or.inr le_rfl) (fun j => (hno
      j).2)]
    exact hprePost a b hp hq
  · rename_i a b
    have hn : a ≤ b := by omega
    rw [(cost_sub_same_piece μ t W (primaryField ω) (auxField ω) htangent a b hn).2.1]
    have hγ := hit_gap_layered_take (W.mid.drop a) (hit_gap_layered_drop W.mid W.mid_layered a) (b -
    a)
    have he := modified _ hγ
    rw [sep_kernelCost_eq_reducedCost μ t φ _ htangent] at he
    have hv : (W.mid.drop a).getVert (b - a) = W.mid.getVert b := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le hn]
    have hf := hsingle _ _ _ _ _ hγ hp (hv ▸ hq)
    rw [compact_segmentReduced_eq _ _ _ _ hn, he]
    exact hf
  · rename_i a b
    rw [(cost_sub_across_pieces μ t W (primaryField ω) (auxField ω) a b).2.1,
      modified _ (hit_gap_layered_drop W.mid W.mid_layered a),
      ordinary _ (hit_gap_layered_take W.post W.post_layered b) (Or.inr le_rfl) hno]
    exact hmidPost a b hp hq
  · rename_i a b
    have hn : a ≤ b := by omega
    rw [(cost_sub_same_piece μ t W (primaryField ω) (auxField ω) htangent a b hn).2.2]
    have hγ :=
      hit_gap_layered_take (W.post.drop a) (hit_gap_layered_drop W.post W.post_layered a) (b - a)
    have he := ordinary _ hγ (Or.inr le_rfl) hno
    rw [sep_kernelCost_eq_reducedCost μ t (primaryField ω) _ htangent] at he
    have hv : (W.post.drop a).getVert (b - a) = W.post.getVert b := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le hn]
    have hf := hsingle _ _ _ _ _ hγ hp (hv ▸ hq)
    rw [compact_segmentReduced_eq _ _ _ _ hn, he]
    exact hf

end HitOptionPosition

end FPPCurvature
