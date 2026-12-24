/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import LeanPool.KPZDirectedLandscape.Identification.Transport.Wedge

/-!
# The identification fact M

`MarginalFact P` is the statement M of the A-K4 graph (Nica–Quastel–Remenik Cor. 4.2 for the
Dauvergne–Ortmann–Virág landscape), written in the host's vocabulary: under the transported
law `dovFieldLaw P`, the finite-wedge evolution from time `0` to time `r > 0`, read at
strictly increasing endpoints `ξ`, has the joint distribution function `mqrCdf h r ξ`.
It is exactly the marginal clause of `IsDLLaw` at starting time `s = 0`, with the duration
written as `r`.

The equivalent forms below restate it for `P` itself, as a maximum over sites of
`h(x) + L(x, 0; ξ i, r)`, and for the law of DOV's slab between times `0` and `r`.
-/

public section

open MeasureTheory

namespace KPZIdentification.Existence

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft KPZIdentification.Transport

/-- **Statement M.** For the DOV law `P` carried to fields: for every finite wedge `h`, every
duration `r > 0`, and strictly increasing endpoints `ξ`, the probability that the wedge evolved
from time `0` to time `r` is at most `b i` at `ξ i` for all `i` is MQR's `mqrCdf h r ξ b`. -/
@[expose] def MarginalFact (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (h : FiniteWedge) (m : ℕ+) (ξ : Fin (m : ℕ) → ℝ)
    (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
    (dovFieldLaw P : Measure Field).real {K | ∀ i, evolveWedge K h 0 r hr (ξ i) ≤ b i} =
      mqrCdf h ⟨r, hr⟩ ξ hξ b

/-- Statement M for `P` itself: the probability that `max_{x ∈ sites} h(x) + L(x, 0; ξ i, r)` is
at most `b i` for every `i`. -/
theorem marginalFact_iff_dov (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    MarginalFact P ↔
      ∀ (r : ℝ) (hr : 0 < r) (h : FiniteWedge) (m : ℕ+) (ξ : Fin (m : ℕ) → ℝ)
        (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
        (P : Measure C(DirectedLandscapeDomain, ℝ)).real
            {g | ∀ i, h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
              (fun x => h.height x + g (continuumMetricPoint x (ξ i) 0 r hr)) ≤ b i} =
          mqrCdf h ⟨r, hr⟩ ξ hξ b := by
  unfold MarginalFact
  simp only [dovFieldLaw_real]
  rfl

/-- Statement M for the law of DOV's slab between times `0` and `r`. -/
theorem marginalFact_iff_slab (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    MarginalFact P ↔
      ∀ (r : ℝ) (hr : 0 < r) (h : FiniteWedge) (m : ℕ+) (ξ : Fin (m : ℕ) → ℝ)
        (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
        ((P : Measure C(DirectedLandscapeDomain, ℝ)).map (continuumLandscapeSlab 0 r hr)).real
            (wedgeSheetEvent h ξ b) =
          mqrCdf h ⟨r, hr⟩ ξ hξ b := by
  unfold MarginalFact
  simp only [dovFieldLaw_evolveWedge_event]

end KPZIdentification.Existence

end
