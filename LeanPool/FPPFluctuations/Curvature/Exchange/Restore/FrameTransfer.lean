/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transfer
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Unchanged
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RetainedPieces
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.AnnularPiece
import Mathlib.Tactic.Linarith

/-! Transfer the five trimmed walks to the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Transfer all the retained ordinary pieces to the original sample at the same cost. -/
theorem restore_transfer_retained_pieces
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
    {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hL : 1 ≤ k ^ 19) (hW : 0 < scaleW μ r t)
    (hr : 0 < (r : ℝ)) (hh : h ≤ 1) {s : ℤ}
    (hs : h * r = (s : ℝ) * (k ^ 19 : ℕ)) (κ : OptionKind)
    {a b' n p u v zcut : ℤ}
    (pieces : RestoreRetainedPieces (k ^ 19) a b' n p u v zcut)
    (hno : ∀ i, ¬ VisitsBox (k ^ 19) (box i) pieces.first ∧
      ¬ VisitsBox (k ^ 19) (box i) pieces.left ∧ ¬ VisitsBox (k ^ 19) (box i) pieces.adjust ∧
      ¬ VisitsBox (k ^ 19) (box i) pieces.right ∧ ¬ VisitsBox (k ^ 19) (box i) pieces.last)
    (hbn : b' ≤ n) (hni : n ≤ (pairSite o ō e).1)
    (hip : ((pairSite o ō e).1 : ℤ) + 1 ≤ p) (hpu : p ≤ u) (huv : u ≤ v)
    (hh0 : 0 ≤ h) (hh16 : h < 1 / 16) :
    let L := k ^ 19
    let d := respShift μ k t
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let O := siteVertex L d oe
    let C := scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)
    let H := scaledBox t r (scaleW μ r t) h D (siteVertex L d o)
    let A := siteShift L d o ō
    let changed := assignment C A e f (completion H A z' ζ)
    let old := assignment C A e f z
    let field : Config 1 := fun x => if layerOf L x = oe.1
      then κ.field L t d oe.1 (primaryField changed) (auxField changed) x
      else if (oe.1 : ℤ) - s ≤ layerOf L x ∧ layerOf L x < oe.1 + s
        then primaryField changed x else primaryField old x
    let U := scaledU O r
    (∀ y : ℤ, U (cutSite L a y) = -1 / 2) →
    (∀ y : ℤ, U (cutSite L b' y) = -7 / 16) →
    (∀ y : ℤ, U (cutSite L n y) = -h) →
    (∀ y : ℤ, U (cutSite L p y) = h) →
    (∀ y : ℤ, U (cutSite L u y) = 1 / 8) →
    (∀ y : ℤ, U (cutSite L v y) = 7 / 16) →
    (∀ y : ℤ, U (cutSite L zcut y) = 1 / 2) →
    (∀ x, x ∈ pieces.first.support ∨ x ∈ pieces.left.support ∨ x ∈ pieces.adjust.support ∨
      x ∈ pieces.right.support ∨ x ∈ pieces.last.support → |scaledY μ t O r x| ≤ D) →
    let kt : ℤ := (of.1 : ℤ) - oe.1
    let shift : ℤ := (of.2 - oe.2) * d
    let original := primaryField (sampleOf f z)
    kernelCost μ t original (restoreShiftWalk kt shift pieces.first) = kernelCost μ t field
      pieces.first ∧
    kernelCost μ t original (restoreShiftWalk kt shift pieces.left) = kernelCost μ t field
      pieces.left ∧
    kernelCost μ t original (restoreShiftWalk kt shift pieces.adjust) = kernelCost μ t field
      pieces.adjust ∧
    kernelCost μ t original (restoreShiftWalk kt shift pieces.right) = kernelCost μ t field
      pieces.right ∧
    kernelCost μ t original (restoreShiftWalk kt shift pieces.last) = kernelCost μ t field
      pieces.last := by
  intro L d oe of O C H A changed old field U ha hb hn hp hu hv hz hstay kt shift original
  have transfer {i j y w : ℤ} (q : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w))
      (hq : IsLayeredWalk L i j q) (hnoq : ∀ i, ¬ VisitsBox L (box i) q)
      (hY : ∀ x ∈ q.support, |scaledY μ t O r x| ≤ D)
      (hUi : -1 ≤ U (cutSite L i y)) (hUj : U (cutSite L j w) ≤ 1)
      (hside : U (cutSite L j w) ≤ -h ∨ h ≤ U (cutSite L i y))
      (haway : j ≤ oe.1 ∨ (oe.1 : ℤ) + 1 ≤ i) :
      kernelCost μ t original (restoreShiftWalk kt shift q) = kernelCost μ t field q :=
    restore_annular_piece hF hL hW hr hh hs κ q hq hnoq hUi hUj hside haway hY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact transfer pieces.first pieces.first_layered (fun i => (hno i).1)
      (fun x hx => hstay x (Or.inl hx)) (by rw [ha]; norm_num) (by rw [hb]; norm_num)
      (Or.inl (by rw [hb]; linarith only [hh16])) (Or.inl (hbn.trans hni))
  · exact transfer pieces.left pieces.left_layered (fun i => (hno i).2.1)
      (fun x hx => hstay x (Or.inr (Or.inl hx))) (by rw [hb]; norm_num)
      (by rw [hn]; linarith only [hh0]) (Or.inl (by rw [hn])) (Or.inl hni)
  · exact transfer pieces.adjust pieces.adjust_layered (fun i => (hno i).2.2.1)
      (fun x hx => hstay x (Or.inr (Or.inr (Or.inl hx)))) (by rw [hp]; linarith only [hh0])
      (by rw [hu]; norm_num) (Or.inr (by rw [hp])) (Or.inr hip)
  · exact transfer pieces.right pieces.right_layered (fun i => (hno i).2.2.2.1)
      (fun x hx => hstay x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      (by rw [hu]; norm_num) (by rw [hv]; norm_num)
      (Or.inr (by rw [hu]; linarith only [hh16])) (Or.inr (hip.trans hpu))
  · exact transfer pieces.last pieces.last_layered (fun i => (hno i).2.2.2.2)
      (fun x hx => hstay x (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
      (by rw [hv]; norm_num) (by rw [hz]; norm_num)
      (Or.inr (by rw [hv]; linarith only [hh16])) (Or.inr (hip.trans (hpu.trans huv)))

end FPPCurvature
