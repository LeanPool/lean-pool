/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.SelectRows
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RetainedCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Transfer the exterior costs at the extremal marks to the original sample. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

namespace HitOptionPosition

variable {L d m i : ℕ} {κ : OptionKind}

/-- The total unpriced cost of the option. -/
noncomputable def totalCost (μ : PtNorm 1) (t : ℝ) (W : OptionWalk L d m i κ) (ω aux : Config 1) :
  ℝ :=
  kernelCost μ t ω W.pre + kernelCost μ t (κ.field L t d i ω aux) W.mid + kernelCost μ t ω W.post

/-- Subtracting the cumulative cost leaves the suffix with the appropriate option field. -/
theorem totalCost_sub_cost (μ : PtNorm 1) (t : ℝ) (W : OptionWalk L d m i κ) (ω aux : Config 1)
    (n : ℕ) :
    let φ := κ.field L t d i ω aux
    (totalCost μ t W ω aux - (.pre n : HitOptionPosition).cost μ t W ω aux =
      kernelCost μ t ω (W.pre.drop n) + kernelCost μ t φ W.mid + kernelCost μ t ω W.post) ∧
    (totalCost μ t W ω aux - (.mid n : HitOptionPosition).cost μ t W ω aux =
      kernelCost μ t φ (W.mid.drop n) + kernelCost μ t ω W.post) ∧
    (totalCost μ t W ω aux - (.post n : HitOptionPosition).cost μ t W ω aux =
      kernelCost μ t ω (W.post.drop n)) := by
  intro φ
  have hp := sep_kernelCost_append μ t ω (W.pre.take n) (W.pre.drop n)
  have hc := sep_kernelCost_append μ t φ (W.mid.take n) (W.mid.drop n)
  have hq := sep_kernelCost_append μ t ω (W.post.take n) (W.post.drop n)
  rw [Walk.append_take_drop_eq] at hp hc hq
  simp only [totalCost, cost]
  exact ⟨by linarith only [hp], by linarith only [hc], by linarith only [hq]⟩

private theorem hit_kernel_take_length (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    kernelCost μ t ω (p.take p.length) = kernelCost μ t ω p := by
  have he := sep_kernelCost_append μ t ω (p.take p.length) (p.drop p.length)
  rw [Walk.append_take_drop_eq] at he
  have hn : (p.drop p.length).Nil := Walk.nil_drop_of_length_le le_rfl
  have hz {x y : Vertex 1} (q : (latticeGraph 1).Walk x y) (hq : q.Nil) :
      kernelCost μ t ω q = 0 := by
    cases hq
    simp [kernelCost, kernelPrice, walkCost]
  have he₀ := hz _ hn
  linarith only [he, he₀]

/-- At the first mark the accumulated cost reads only the original sample. At the last mark
the remaining cost has the same property. Marks include both incident endpoints of each
visiting dart and distinguish the two faces at a displacement. -/
theorem costs_eq_at_extremal_marks {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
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
    ∀ (κ : OptionKind)
      (W : OptionWalk L d (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m oe.1 κ)
      (p q : HitOptionPosition), q.InSupport W →
      (∀ n, hitOptionMark W box central n → p.index W ≤ n ∧ n ≤ q.index W) →
      p.cost μ t W (primaryField ω) (auxField ω) = p.cost μ t W (primaryField ωe) (auxField ωe) ∧
      totalCost μ t W (primaryField ω) (auxField ω) - q.cost μ t W (primaryField ω) (auxField ω) =
        totalCost μ t W (primaryField ωe) (auxField ωe) - q.cost μ t W (primaryField ωe) (auxField
        ωe) := by
  intro L d oe O a X C H ω ωe central κ W p q hqSupport hext
  obtain ⟨hord, hmod⟩ := hit_retained_costs_eq_original hF hr hL s hs hR ht hh hW hd htangent
  have hpre n := hord 0 oe.1 W.pre W.pre_layered n
  have hmid n := hmod κ W.mid W.mid_layered n
  have hpost n := hord ((oe.1 : ℤ) + 1) _ W.post W.post_layered n
  have first (v : HitOptionPosition) (hv : v.IsMarked W box central) : p.index W ≤ v.index W :=
    (hext _ ((marked_iff_optionMark W box central v (inSupport_of_marked W box central v hv)).mp
    hv)).1
  have last (v : HitOptionPosition) (hv : v.IsMarked W box central) : v.index W ≤ q.index W :=
    (hext _ ((marked_iff_optionMark W box central v (inSupport_of_marked W box central v hv)).mp
    hv)).2
  constructor
  · cases p with
    | pre n =>
      exact (hpre n).1 (fun j hj hm => Nat.not_le_of_lt hj (first (.pre j) hm))
    | mid n =>
      have hp := (hpre W.pre.length).1 (fun j hj hm => by
        have hle := first (.pre j) hm
        simp only [index] at hle
        omega)
      have hm := (hmid n).1 (fun j hj hm => by
        have hle := first (.mid j) hm
        simp only [index] at hle
        omega)
      rw [hit_kernel_take_length, hit_kernel_take_length] at hp
      exact congrArg₂ (· + ·) hp hm
    | post n =>
      have hp := (hpre W.pre.length).1 (fun j hj hm => by
        have hle := first (.pre j) hm
        simp only [index] at hle
        omega)
      have hm := (hmid W.mid.length).1 (fun j hj hm => by
        have hle := first (.mid j) hm
        simp only [index] at hle
        omega)
      have hq := (hpost n).1 (fun j hj hm => by
        have hle := first (.post j) hm
        simp only [index] at hle
        omega)
      rw [hit_kernel_take_length, hit_kernel_take_length] at hp hm
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hp hm) hq
  · have postFull (h : q.index W < index W (.post 0)) :
        kernelCost μ t (primaryField ω) W.post = kernelCost μ t (primaryField ωe) W.post := by
      have hh := (hpost W.post.length).1 (fun j _ hm => by
        have hle := last (.post j) hm
        simp only [index] at hle h
        omega)
      rwa [hit_kernel_take_length, hit_kernel_take_length] at hh
    cases q with
    | pre n =>
      have hp := (hpre n).2 (fun j hj hm => Nat.not_le_of_lt hj (last (.pre j) hm))
      have hm := (hmid W.mid.length).1 (fun j _ hm => by
        have hle := last (.mid j) hm
        simp only [index, InSupport] at hle hqSupport
        omega)
      rw [hit_kernel_take_length, hit_kernel_take_length] at hm
      have hpostEq := postFull (by simp only [index, InSupport] at hqSupport ⊢; omega)
      rw [(totalCost_sub_cost μ t W (primaryField ω) (auxField ω) n).1,
        (totalCost_sub_cost μ t W (primaryField ωe) (auxField ωe) n).1, hp, hm, hpostEq]
    | mid n =>
      have hm := (hmid n).2 (fun j hj hm => by
        have hle := last (.mid j) hm
        simp only [index] at hle
        omega)
      have hpostEq := postFull (by simp only [index, InSupport] at hqSupport ⊢; omega)
      rw [(totalCost_sub_cost μ t W (primaryField ω) (auxField ω) n).2.1,
        (totalCost_sub_cost μ t W (primaryField ωe) (auxField ωe) n).2.1, hm, hpostEq]
    | post n =>
      have hq := (hpost n).2 (fun j hj hm => by
        have hle := last (.post j) hm
        simp only [index] at hle
        omega)
      rw [(totalCost_sub_cost μ t W (primaryField ω) (auxField ω) n).2.2,
        (totalCost_sub_cost μ t W (primaryField ωe) (auxField ωe) n).2.2, hq]

end HitOptionPosition

end FPPCurvature
