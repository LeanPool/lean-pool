/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Pasted
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Estimates

/-! Shell bounds for the old option's pasted field and the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set
open scoped ENNReal

/-- The frame supplies the shell tests for both fields at their respective sites. -/
theorem restore_frame_shells
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
    {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hL : 1 ≤ k ^ 19) (hr : 0 < (r : ℝ))
    (q : ℕ) (hq : h * r = (2 : ℝ) ^ q * (k ^ 19 : ℕ)) (κ : OptionKind)
    (hκ : κ.IsAdmissible (siteCell (respShift μ k t) (pairSite o ō e).2)) :
    let L := k ^ 19
    let d := respShift μ k t
    let oe := pairSite o ō e
    let ofSite := pairSite o ō f
    let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
    let changed := restoreCompletedAssignment μ t r D h L d o ō z' ζ e f
    let old := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)) (siteShift L d o ō)
      e f z
    shellZ μ t (((oe.2 * d : ℤ) : ℝ) - t * ((oe.1 : ℤ) * (k ^ 19)))
      L N c₁ uStar ε Cε lam oe.1 r (restorePastedField t L d oe (2 ^ q) κ changed old) ≤
        ENNReal.ofReal Z ∧
    shellZ μ t (((ofSite.2 * d : ℤ) : ℝ) - t * ((ofSite.1 : ℤ) * (k ^ 19)))
      L N c₁ uStar ε Cε lam ofSite.1 r (primaryField (sampleOf f z)) ≤ ENNReal.ofReal Z := by
  intro L d oe ofSite N changed old
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  constructor
  · have hs := restore_option_shellZ_le μ t L d N c₁ uStar ε Cε lam Z r h oe q old changed hL₀ hr hq
      (hF.1.2.1 e f) (hF.2.2.2.2.1 e f).1 κ hκ
    unfold restorePastedField
    simpa only [Int.cast_natCast, L, Nat.cast_pow] using hs
  · simpa only [Int.cast_natCast, L, Nat.cast_pow] using
      sep_shellZ_le (d := d) hL hr μ t N c₁ uStar ε Cε lam Z ofSite (sampleOf f z) (hF.1.1 f).1

end FPPCurvature
