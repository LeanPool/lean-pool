/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Annulus
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Fields

/-! The retained option pieces read original weights after translation and preserve their
transverse range. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- Translating a cut-to-cut piece carries its height bound to the target site. -/
theorem restore_shiftWalk_height {L d : ℕ} (μ : PtNorm 1) (t r : ℝ)
    (o o' : Site) {a b y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (M : ℝ) (hM : ∀ x ∈ p.support, |scaledY μ t (siteVertex L d o) r x| ≤ M) :
    ∀ x ∈ (restoreShiftWalk ((o'.1 : ℤ) - o.1) ((o'.2 - o.2) * d) p).support,
      |scaledY μ t (siteVertex L d o') r x| ≤ M := by
  intro x hx
  rw [restoreShiftWalk, Walk.support_copy, Walk.support_map, List.mem_map] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  change |scaledY μ t (siteVertex L d o') r (v + siteShift L d o o')| ≤ M
  rw [(restore_scaled_coords_shift μ t r L d o o' v).2]
  exact hM v hv

/-- Box-free walks in the retained annulus have exactly their old costs upon translation to the
original sample. The time assumptions refer to the first and last layer cuts of the piece. -/
theorem restore_translate_frame_annulus
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
    {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hL : 1 ≤ k ^ 19) (hW : 0 < scaleW μ r t)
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
    (O.1 : ℝ) - r ≤ ((a * L : ℤ) : ℝ) →
    ((b' * L : ℤ) : ℝ) ≤ (O.1 : ℝ) + r →
    (((b' * L : ℤ) : ℝ) ≤ (O.1 : ℝ) - h * r ∨ (O.1 : ℝ) + h * r ≤ ((a * L : ℤ) : ℝ)) →
    (∀ x ∈ p.support, |scaledY μ t O r x| ≤ D) →
    kernelCost μ t (primaryField (sampleOf f z))
      (restoreShiftWalk ((of.1 : ℤ) - oe.1) ((of.2 - oe.2) * d) p) =
      kernelCost μ t (primaryField (assignment C A e f (completion H A z' ζ))) p := by
  intro L d oe of O C H A ha hb hside hheight
  refine restore_annulus_cost_eq μ t o ō e f C H z z' ζ p (fun x hx => ?_) (fun x hx => ?_)
  · exact restore_annulus_dart t r (scaleW μ r t) h D L d hL o ō e p hp ha hb hside
      (fun v hv => by
        have h := hheight v hv
        rwa [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at h) x hx
  · exact restore_primary_eq_of_no_box hF p hno x hx

end FPPCurvature
