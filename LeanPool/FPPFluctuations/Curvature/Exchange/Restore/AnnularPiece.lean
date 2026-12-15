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
import Mathlib.Tactic.Linarith

/-! Transfer an eligible retained piece from the old core to the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- After translation, a box-free annulus piece has the same cost as in the field used for
the old core's estimates. Conditions on the cut columns are expressed in scaled times. -/
theorem restore_annular_piece
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
    {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hL : 1 ≤ k ^ 19) (hW : 0 < scaleW μ r t)
    (hr : 0 < (r : ℝ)) (hh : h ≤ 1) {s : ℤ}
    (hs : h * r = (s : ℝ) * (k ^ 19 : ℕ)) (κ : OptionKind)
    {a b' y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite (k ^ 19) a y) (cutSite (k ^ 19) b' w))
    (hp : IsLayeredWalk (k ^ 19) a b' p) (hno : ∀ i, ¬ VisitsBox (k ^ 19) (box i) p) :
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
    (-1 : ℝ) ≤ U (cutSite L a y) → U (cutSite L b' w) ≤ 1 →
    (U (cutSite L b' w) ≤ -h ∨ h ≤ U (cutSite L a y)) →
    (b' ≤ oe.1 ∨ (oe.1 : ℤ) + 1 ≤ a) →
    (∀ x ∈ p.support, |scaledY μ t O r x| ≤ D) →
    kernelCost μ t (primaryField (sampleOf f z))
      (restoreShiftWalk ((of.1 : ℤ) - oe.1) ((of.2 - oe.2) * d) p) =
      kernelCost μ t field p := by
  intro L d oe of O C H A changed old field U ha hb hside haway hheight
  simp only [U, scaledU, cutSite, vtx, Int.cast_sub] at ha hb hside
  have ha' : -1 ≤ (((a * L : ℤ) : ℝ) - (O.1 : ℝ)) / r := ha
  have hb' : (((b' * L : ℤ) : ℝ) - (O.1 : ℝ)) / r ≤ 1 := hb
  have hside' : (((b' * L : ℤ) : ℝ) ≤ (O.1 : ℝ) - h * r ∨
      (O.1 : ℝ) + h * r ≤ ((a * L : ℤ) : ℝ)) := by
    rcases hside with hs | hs
    · have h : (((b' * L : ℤ) : ℝ) - (O.1 : ℝ)) / r ≤ -h := hs
      exact Or.inl (by linarith only [(div_le_iff₀ hr).mp h])
    · have h : h ≤ (((a * L : ℤ) : ℝ) - (O.1 : ℝ)) / r := hs
      exact Or.inr (by linarith only [(le_div_iff₀ hr).mp h])
  have htransfer := restore_translate_frame_annulus hF hL hW p hp hno
    (by linarith only [(le_div_iff₀ hr).mp ha']) (by linarith only [(div_le_iff₀ hr).mp hb']) hside'
    hheight
  have hpaste := restore_ordinary_cost_eq_paste hF hL hh hs κ p hno (fun x hx => by
    obtain ⟨hn, hlo, hhi⟩ := hp.1 x hx
    refine ⟨hn, ?_⟩
    rcases haway with ha | hb
    · exact (hhi.trans_le ha).ne
    · exact (lt_of_lt_of_le (lt_add_of_pos_right (oe.1 : ℤ) Int.one_pos) (hb.trans hlo)).ne')
  exact htransfer.trans hpaste

end FPPCurvature
