/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.BoundaryAverages
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.IntegralBounds
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.SobolevBounds
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.SurfaceMeasure
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.TraceIdentification

/-!
# Extension of fractional boundary data

Every boundary class with finite Slobodeckij integral is the trace
of a Sobolev function on the domain.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- For `1 < p < ∞` every boundary class
`b ∈ Lᵖ(σ)` with finite surface Slobodeckij integral of order `1 - 1/p` is the trace of some
`G ∈ W^{1,p}(Ω)`. -/
theorem mem_range_trace_of_slobo_lt_top {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (T : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ p T) (b : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (hslobo : (∫⁻ x, ∫⁻ y, (if x = y then 0 else
      ENNReal.ofReal (|b x - b y| ^ p / len (x - y) ^ ((n : ℝ) - 1 + (p - 1))))
        ∂(surfaceMeasure Ω) ∂(surfaceMeasure Ω)) < ⊤) :
    ∃ G : SobolevSpace Ω p, T G = b := by
  rcases (frontier (Ω : Set (Fin n → ℝ))).eq_empty_or_nonempty with hfr | hne
  · -- empty frontier: the surface measure vanishes
    have h0 : surfaceMeasure Ω = 0 := by
      rw [surfaceMeasure, hfr, Measure.restrict_empty]
    have h0' : ∀ s, surfaceMeasure Ω s = 0 := fun s => by rw [h0]; rfl
    exact ⟨0, Lp.ext (ae_iff.2 (h0' _))⟩
  obtain ⟨C, c, r₀, hA⟩ := DT9_ahlfors hn Ω hb hΩ hne
  obtain ⟨G, D, G₀, D₀, h₀, hk, hc, hGt, hDt, hae⟩ :=
    DT9_core hn Ω hb hA hp (Lp.stronglyMeasurable b) (Lp.memLp b) hslobo
  obtain ⟨w₀, hw₀u, hw₀D⟩ := DT9_mk Ω p h₀
  choose w hwu hwD using fun k => DT9_mk Ω p (hk k)
  exact ⟨w₀, DT9_identify hn Ω hb hΩ p T hT b w₀ w G
    (DT9_tendsto Ω p hwu hwD hw₀u hw₀D hGt hDt) hc hwu hae⟩

end PLaplace
