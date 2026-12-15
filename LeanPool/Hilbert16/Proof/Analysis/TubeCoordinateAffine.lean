/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Affine time coordinates on intervals with endpoints

Source: the regular-tube argument in source §2.4, lines 269–280, expanded in step 10
of `G11A_EmbeddedRegularTube`. The mean value argument includes interval endpoints.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- A continuous pair of coordinates with interior derivative `(1,0)` has affine first
coordinate and constant second coordinate on the entire interval.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
G11A step 10. Subtract elapsed time from the first coordinate. Both resulting scalar
derivatives vanish in the interval interior. The scalar mean value inequalities show
each function is both monotone and antitone, hence constant including endpoints. This
also handles empty and singleton intervals without requiring endpoint derivatives.
-/
theorem tubeCoordinateAffine (L : Set ℝ) (hL : OrdConnected L)
    (f : ℝ → ℝ × ℝ) (hc : ContinuousOn f L)
    (hd : ∀ t ∈ interior L, HasDerivAt f (1, 0) t) :
    ∀ u ∈ L, ∀ v ∈ L, f v = ((f u).1 + (v - u), (f u).2) := by
  have hconv : Convex ℝ L := convex_iff_ordConnected.mpr hL
  have const (g : ℝ → ℝ) (hg : ContinuousOn g L)
      (hg' : ∀ t ∈ interior L, HasDerivAt g 0 t) :
      ∀ u ∈ L, ∀ v ∈ L, g u = g v := by
    have hm := monotoneOn_of_deriv_nonneg hconv hg
      (fun t ht ↦ (hg' t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ le_of_eq (hg' t ht).deriv.symm)
    have ha := antitoneOn_of_deriv_nonpos hconv hg
      (fun t ht ↦ (hg' t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ le_of_eq (hg' t ht).deriv)
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact le_antisymm (hm hu hv huv) (ha hu hv huv)
    · exact le_antisymm (ha hv hu hvu) (hm hv hu hvu)
  have hfirst := const (fun t ↦ (f t).1 - t) (hc.fst.sub continuousOn_id) (by
    intro t ht
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    convert! h.sub (hasDerivAt_id t) using 1
    simp)
  have hsecond := const (fun t ↦ (f t).2) hc.snd (by
    intro t ht
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht))
  intro u hu v hv
  apply Prod.ext
  · dsimp
    have h := hfirst u hu v hv
    linarith
  · exact hsecond v hv u hu

end Hilbert16
