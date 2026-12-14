/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.OptionMarks
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith

/-! Indexed positions and cumulative costs, keeping the two copies of each displacement face. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A position in one of the three ordinary supports of the option. Its natural index is local
to that component, so the two sides of each displacement are distinct positions. -/
inductive HitOptionPosition
  | pre (n : ℕ)
  | mid (n : ℕ)
  | post (n : ℕ)

namespace HitOptionPosition

variable {L d m i : ℕ} {κ : OptionKind}

/-- The chronological index used to order marks and visiting darts. -/
def index (W : OptionWalk L d m i κ) : HitOptionPosition → ℕ
  | .pre n => n
  | .mid n => W.pre.length + 1 + n
  | .post n => W.pre.length + 1 + (W.mid.length + 1) + n

/-- An index lies in its own component support. -/
def InSupport (W : OptionWalk L d m i κ) : HitOptionPosition → Prop
  | .pre n => n ≤ W.pre.length
  | .mid n => n ≤ W.mid.length
  | .post n => n ≤ W.post.length

/-- The vertex of the corresponding support and layer copy. -/
def vertex (W : OptionWalk L d m i κ) : HitOptionPosition → Vertex 1
  | .pre n => W.pre.getVert n
  | .mid n => W.mid.getVert n
  | .post n => W.post.getVert n

/-- The sum of walk costs accrued before a position. A displacement has zero reduced cost. -/
noncomputable def cost (μ : PtNorm 1) (t : ℝ) (W : OptionWalk L d m i κ) (ω aux : Config 1) :
    HitOptionPosition → ℝ
  | .pre n => kernelCost μ t ω (W.pre.take n)
  | .mid n => kernelCost μ t ω W.pre + kernelCost μ t (κ.field L t d i ω aux) (W.mid.take n)
  | .post n => kernelCost μ t ω W.pre + kernelCost μ t (κ.field L t d i ω aux) W.mid +
      kernelCost μ t ω (W.post.take n)

/-- An option mark corresponds to a marked vertex position in its own support. -/
theorem exists_position_of_mark (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) {n : ℕ} (hm : hitOptionMark W box central n) :
    ∃ p : HitOptionPosition, p.index W = n ∧
      (match p with
        | .pre j => hitMarkedIndex L box central W.pre j
        | .mid j => hitMarkedIndex L box central W.mid j
        | .post j => hitMarkedIndex L box central W.post j) := by
  rcases hm with hm | ⟨j, rfl, hm⟩ | ⟨j, rfl, hm⟩
  · exact ⟨.pre n, rfl, hm⟩
  · exact ⟨.mid j, rfl, hm⟩
  · exact ⟨.post j, rfl, hm⟩

private theorem hit_position_take_cost_of_segment
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (a b : ℕ) (hab : a ≤ b) :
    kernelCost μ t ω (p.take b) - kernelCost μ t ω (p.take a) = segmentReduced μ t ω p a b := by
  have hp := compact_reducedCost_split μ t ω p hab
  rw [← sep_kernelCost_eq_reducedCost μ t ω p htangent,
    ← sep_kernelCost_eq_reducedCost μ t ω (p.take a) htangent,
    ← sep_kernelCost_eq_reducedCost μ t ω (p.drop b) htangent] at hp
  have hb := sep_kernelCost_append μ t ω (p.take b) (p.drop b)
  rw [Walk.append_take_drop_eq] at hb
  linarith only [hp, hb]

/-- On one support the difference of cumulative costs is exactly the reduced cost of the
dart interval, including the incident darts at a row's first and last visit. -/
theorem cost_sub_same_piece (μ : PtNorm 1) (t : ℝ) (W : OptionWalk L d m i κ) (ω aux : Config 1)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (a b : ℕ) (hab : a ≤ b) :
    (.pre b : HitOptionPosition).cost μ t W ω aux - (.pre a : HitOptionPosition).cost μ t W ω aux =
      segmentReduced μ t ω W.pre a b ∧
    (.mid b : HitOptionPosition).cost μ t W ω aux - (.mid a : HitOptionPosition).cost μ t W ω aux =
      segmentReduced μ t (κ.field L t d i ω aux) W.mid a b ∧
    (.post b : HitOptionPosition).cost μ t W ω aux - (.post a : HitOptionPosition).cost μ t W ω aux
    =
      segmentReduced μ t ω W.post a b := by
  simp only [cost, add_sub_add_left_eq_sub]
  exact ⟨hit_position_take_cost_of_segment μ t ω htangent W.pre a b hab,
    hit_position_take_cost_of_segment μ t _ htangent W.mid a b hab,
    hit_position_take_cost_of_segment μ t ω htangent W.post a b hab⟩

/-- Across displacements the difference is the cost of the end of one support, the beginning
of the next support and the whole middle when both displacements are crossed. -/
theorem cost_sub_across_pieces (μ : PtNorm 1) (t : ℝ) (W : OptionWalk L d m i κ) (ω aux : Config 1)
    (a b : ℕ) :
    let φ := κ.field L t d i ω aux
    ((.mid b : HitOptionPosition).cost μ t W ω aux - (.pre a : HitOptionPosition).cost μ t W ω aux =
      kernelCost μ t ω (W.pre.drop a) + kernelCost μ t φ (W.mid.take b)) ∧
    ((.post b : HitOptionPosition).cost μ t W ω aux - (.mid a : HitOptionPosition).cost μ t W ω aux
    =
      kernelCost μ t φ (W.mid.drop a) + kernelCost μ t ω (W.post.take b)) ∧
    ((.post b : HitOptionPosition).cost μ t W ω aux - (.pre a : HitOptionPosition).cost μ t W ω aux
    =
      kernelCost μ t ω (W.pre.drop a) + kernelCost μ t φ W.mid + kernelCost μ t ω (W.post.take b))
      := by
  intro φ
  have hpre := sep_kernelCost_append μ t ω (W.pre.take a) (W.pre.drop a)
  have hmid := sep_kernelCost_append μ t φ (W.mid.take a) (W.mid.drop a)
  rw [Walk.append_take_drop_eq] at hpre hmid
  simp only [cost]
  change _ ∧ (_ - (kernelCost μ t ω W.pre + kernelCost μ t φ (W.mid.take a)) = _) ∧ _
  exact ⟨by linarith only [hpre], by linarith only [hmid], by linarith only [hpre]⟩

/-- A start in the class gives a real priced option value. -/
theorem hit_optionValue_coe {pr : LayerProblem} (μ : PtNorm 1) (t : ℝ) (J : Cls)
    (ω aux : Config 1) (W : OptionWalk L d pr.m i κ) (hy : W.y₀ ∈ pr.grp J) :
    optionValue μ t L d pr J ω aux W =
      ((pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
        kernelCost μ t ω W.pre + kernelCost μ t (κ.field L t d i ω aux) W.mid + kernelCost μ t ω
        W.post -
        (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) : ℝ) : EReal) := by
  rw [optionValue, arrival]
  simp only [ite_eq_left hy, ← EReal.coe_add, ← sub_eq_add_neg]

end HitOptionPosition

end FPPCurvature
