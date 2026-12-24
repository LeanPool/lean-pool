/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Geodesics.Path
import LeanPool.KPZDirectedLandscape.Identification.Geodesics.RowTies
import LeanPool.KPZDirectedLandscape.Identification.Geodesics.ShapeBound

/-!
# Geodesics of the directed landscape

The facts that landscape.tex, Corollary 10.2, cites from Dauvergne–Ortmann–Virág
(arXiv:1812.00309v7), Theorem 1.7 and Lemma 13.2, for every `P` with `IsDirectedLandscapeLaw P`,
in the field space of this repository.

* `ae_exists_unique_geodesic`: for fixed `(x, s)`, `(y, t)`, almost surely the maximizers of the
  two-step sums at all times `r ∈ (s, t)` are the graph of one path, continuous on `[s, t]`, from
  `x` to `y`.
* `ae_isGreatest_twoStep`: almost surely, for all endpoints and times at once, the two-step
  maximum is attained and equals `K(x, s; y, t)`.
* `ae_maximizer_trans`: almost surely, for all endpoints and times at once, maximizers compose.
* `ae_geodesic_gap`, `ae_geodesic_gap_Icc`: the defect of the two-step sum is uniformly positive
  off each neighbourhood of the graph.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.Geodesics

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft

variable {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}

/-- **The almost surely unique geodesic** (DOV Theorem 1.7 and Lemma 13.2). For fixed `(x, s)`
and `(y, t)` with `s < t`, almost every sample `K` of the directed landscape has a path `π`,
continuous on `[s, t]`, with `π s = x` and `π t = y`, such that for every `r ∈ (s, t)` the point
`π r` is the only `z` with `K(x, s; y, t) = K(x, s; z, r) + K(z, r; y, t)`. -/
theorem ae_exists_unique_geodesic (hP : IsDirectedLandscapeLaw P) (x y : ℝ) {s t : ℝ}
    (hst : s < t) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ∃ π : ℝ → ℝ,
      ContinuousOn π (Icc s t) ∧ π s = x ∧ π t = y ∧
        ∀ (r : ℝ) (hr : r ∈ Ioo s t) (z : ℝ),
          fieldAt K s t hst x y = fieldAt K s r hr.1 x z + fieldAt K r t hr.2 z y ↔ z = π r := by
  have hun : ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ∀ (q : ℚ) (hsq : s < q) (hqt : (q : ℝ) < t),
      IsComposedParabolic K → ∀ z₁ z₂ : ℝ,
        IsMidpoint K hsq hqt x y z₁ → IsMidpoint K hsq hqt x y z₂ → z₁ = z₂ := by
    simp only [ae_all_iff (ι := ℚ)]
    intro q
    by_cases hq : s < q ∧ (q : ℝ) < t
    · filter_upwards [ae_isMidpoint_unique hP hq.1 hq.2 x y] with K hK _ _ using hK
    · exact Filter.Eventually.of_forall fun K hsq hqt => absurd ⟨hsq, hqt⟩ hq
  filter_upwards [ae_isComposedParabolic hP, hun] with K hK hq
  obtain ⟨π, hc, hs, ht, hπ⟩ := exists_geodesic hK hst x y fun q hsq hqt => hq q hsq hqt hK
  exact ⟨π, hc, hs, ht, fun r hr z => hπ r hr.1 hr.2 z⟩

/-- **The two-step maximum is attained**, almost surely for all endpoints and times at once. -/
theorem ae_isGreatest_twoStep (hP : IsDirectedLandscapeLaw P) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ∀ (s r t : ℝ) (hsr : s < r) (hrt : r < t) (x y : ℝ),
      IsGreatest (range fun z => fieldAt K s r hsr x z + fieldAt K r t hrt z y)
        (fieldAt K s t (hsr.trans hrt) x y) := by
  filter_upwards [ae_isComposedParabolic hP] with K hK s r t hsr hrt x y
  obtain ⟨z, hz⟩ := hK.exists_midpoint hsr hrt x y
  exact ⟨⟨z, Eq.symm hz⟩, by rintro _ ⟨w, rfl⟩; exact hK.add_le hsr hrt x y w⟩

/-- **Maximizers compose**, almost surely for all endpoints and times `s < r < r' < t` at once.
If `z` is a maximizer at time `r` for `(x, s)`, `(y, t)`, then a maximizer `v` at time `r'` for
`(z, r)`, `(y, t)` is one for `(x, s)`, `(y, t)`. If `v` is a maximizer at time `r'` for
`(x, s)`, `(y, t)`, then a maximizer `z` at time `r` for `(x, s)`, `(v, r')` is one for
`(x, s)`, `(y, t)`. -/
theorem ae_maximizer_trans (hP : IsDirectedLandscapeLaw P) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ∀ (s r r' t : ℝ) (hsr : s < r) (hrr' : r < r')
      (hr't : r' < t) (x y z v : ℝ),
      (fieldAt K s t (hsr.trans (hrr'.trans hr't)) x y =
          fieldAt K s r hsr x z + fieldAt K r t (hrr'.trans hr't) z y →
        fieldAt K r t (hrr'.trans hr't) z y = fieldAt K r r' hrr' z v + fieldAt K r' t hr't v y →
        fieldAt K s t (hsr.trans (hrr'.trans hr't)) x y =
          fieldAt K s r' (hsr.trans hrr') x v + fieldAt K r' t hr't v y) ∧
      (fieldAt K s t (hsr.trans (hrr'.trans hr't)) x y =
          fieldAt K s r' (hsr.trans hrr') x v + fieldAt K r' t hr't v y →
        fieldAt K s r' (hsr.trans hrr') x v = fieldAt K s r hsr x z + fieldAt K r r' hrr' z v →
        fieldAt K s t (hsr.trans (hrr'.trans hr't)) x y =
          fieldAt K s r hsr x z + fieldAt K r t (hrr'.trans hr't) z y) := by
  filter_upwards [ae_isComposedParabolic hP] with K hK s r r' t hsr hrr' hr't x y z v
  exact ⟨fun hz hv => (IsMidpoint.trans_right hK (hrr' := hrr') hz hv).1,
    fun hv hz => (IsMidpoint.trans_left hK (hrr' := hrr') hv hz).1⟩

/-- **Uniform gap off the geodesic.** Almost surely, for all endpoints and times at once: if the
maximizers for `(x, s)`, `(y, t)` are the graph of `π`, with `π s = x` and `π t = y`, then off
any open set `U` containing the graph over `[s, t]` the defect of the two-step sum is at least
some `δ > 0`, for all `z ∈ ℝ` and all `r ∈ (s, t)`. Points of space-time are written
`(space, time)`. -/
theorem ae_geodesic_gap (hP : IsDirectedLandscapeLaw P) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ∀ (x y s t : ℝ) (hst : s < t) (π : ℝ → ℝ),
      π s = x → π t = y →
      (∀ (r : ℝ) (hr : r ∈ Ioo s t) (z : ℝ),
        fieldAt K s t hst x y = fieldAt K s r hr.1 x z + fieldAt K r t hr.2 z y ↔ z = π r) →
      ∀ U : Set (ℝ × ℝ), IsOpen U → (∀ r ∈ Icc s t, (π r, r) ∈ U) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (hr : r ∈ Ioo s t) (z : ℝ), (z, r) ∉ U →
          δ ≤ fieldAt K s t hst x y - fieldAt K s r hr.1 x z - fieldAt K r t hr.2 z y := by
  filter_upwards [ae_isComposedParabolic hP] with K hK x y s t hst π hs ht hπ U hU hgraph
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hK hst hs ht (fun r hsr hrt z => hπ r ⟨hsr, hrt⟩ z) hU hgraph
  exact ⟨δ, hδ, fun r hr z hz => hgap r hr.1 hr.2 z hz⟩

/-- **Uniform gap on a compact time interval** `[a, b] ⊂ (s, t)`: the open set `U` need only
contain the graph over `[a, b]`. The bound is uniform in `z ∈ ℝ`, in particular on compact
sets. -/
theorem ae_geodesic_gap_Icc (hP : IsDirectedLandscapeLaw P) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ∀ (x y s t : ℝ) (hst : s < t) (π : ℝ → ℝ),
      π s = x → π t = y →
      (∀ (r : ℝ) (hr : r ∈ Ioo s t) (z : ℝ),
        fieldAt K s t hst x y = fieldAt K s r hr.1 x z + fieldAt K r t hr.2 z y ↔ z = π r) →
      ∀ (a b : ℝ) (hsa : s < a) (hbt : b < t) (U : Set (ℝ × ℝ)), IsOpen U →
        (∀ r ∈ Icc a b, (π r, r) ∈ U) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (hr : r ∈ Icc a b) (z : ℝ), (z, r) ∉ U →
          δ ≤ fieldAt K s t hst x y - fieldAt K s r (hsa.trans_le hr.1) x z -
            fieldAt K r t (hr.2.trans_lt hbt) z y := by
  filter_upwards [ae_geodesic_gap hP] with K hK x y s t hst π hs ht hπ a b hsa hbt U hU hgraph
  -- Enlarge `U` by all points with time outside `[a, b]`.
  have hopen : IsOpen (U ∪ {p : ℝ × ℝ | p.2 ∈ (Icc a b)ᶜ}) :=
    hU.union (isClosed_Icc.isOpen_compl.preimage continuous_snd)
  obtain ⟨δ, hδ, hgap⟩ := hK x y s t hst π hs ht hπ _ hopen fun r _ => by
    by_cases hr : r ∈ Icc a b
    · exact Or.inl (hgraph r hr)
    · exact Or.inr hr
  refine ⟨δ, hδ, fun r hr z hz => ?_⟩
  exact hgap r ⟨hsa.trans_le hr.1, hr.2.trans_lt hbt⟩ z fun h => h.elim hz fun h => h hr

end KPZIdentification.Geodesics

end
