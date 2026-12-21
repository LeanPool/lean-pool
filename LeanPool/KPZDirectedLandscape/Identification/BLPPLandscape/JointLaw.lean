/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridGlobalLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.LimitLaw
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.SubseqLimit
import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodFullRepresentation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Convergence in law of the interpolated Brownian LPP field on compact rectangles

DOV, proof of Theorem 11.1: "Replace `L_n` with a continuous interpolated version `J_n` …
the sequence `J_n` is tight … every subsequential limit is the directed landscape." The DOV
package interpolates `L_n` on each rectangle of a countable compact cover of `R⁴↑`
(`brownianJointField`; joint law `brownianJointLaw`). We show that these joint laws
converge, along the full sequence, to the restrictions of the directed landscape, and give
the Skorokhod coupling with almost sure uniform convergence on every rectangle. -/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.BLPPLandscape

local notation "I" => StrictTimeRectangleIndex
local notation "K" => strictTimeRectangle
local notation "KP" i => brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)

local instance (i : I) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

local instance (i : I) :
    CompactSpace (brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- **DOV Theorem 11.1, convergence in law of the interpolants.** The joint laws of the
interpolated rescaled Brownian LPP fields on the compact rectangles of the cover converge
weakly to the joint law of the restrictions of the directed landscape. -/
theorem brownianJointLaw_tendsto_directedLandscape {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) :
    Tendsto (fun n => brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n) atTop
      (𝓝 (P.map physicalRestrictions)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ψ, hψ, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨Q₀, φ, hφ, hlim, Pg, hPg⟩ :=
    brownian_global_interpolant_subseq_of_subseq μ W hW hind (ns ∘ ψ) hnsψ
  have hfdd := brownian_fdd_of_global_interpolant_limit μ W hW hind Q₀ ((ns ∘ ψ) ∘ φ)
    (hnsψ.comp hφ) hlim Pg hPg
  have hPgP : Pg = P := blpp_limit_eq_directedLandscape μ W hW hind P hP Pg
    ((ns ∘ ψ) ∘ φ) (hnsψ.comp hφ) hfdd
  subst hPgP
  have hQ : (Pg.map physicalRestrictions : ProbabilityMeasure (∀ i : I, C(K i, ℝ))) = Q₀ :=
    Subtype.ext hPg
  refine ⟨ψ ∘ φ, ?_⟩
  exact hQ ▸ hlim

/-- **Skorokhod coupling of the interpolants with the directed landscape.** There is one
trajectory law carrying the restrictions of a directed landscape (coordinate `0`) and the
interpolated Brownian LPP fields at every scale (coordinate `n + 1`), with the prescribed
marginals, such that almost surely the interpolants converge uniformly on every rectangle
of the cover. -/
theorem brownianLPP_interpolant_coupling {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) :
    ∃ ρ : Measure (ℕ → ∀ i : I, C(KP i, ℝ)), IsProbabilityMeasure ρ ∧
      ρ.map (fun x => x 0) =
        ((P.map physicalRestrictions : ProbabilityMeasure (∀ i : I, C(KP i, ℝ))) :
          Measure (∀ i : I, C(KP i, ℝ))) ∧
      (∀ n, ρ.map (fun x => x (n + 1)) =
        (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n :
          Measure (∀ i : I, C(KP i, ℝ)))) ∧
      ∀ᵐ x ∂ρ, ∀ i : I, Tendsto (fun n => x (n + 1) i) atTop (𝓝 (x 0 i)) := by
  obtain ⟨ρ, hρ, h0, hn, hconv⟩ := exists_full_almostSure_representation
    (brownianJointLaw_tendsto_directedLandscape μ W hW hind P hP)
  refine ⟨ρ, hρ, h0, hn, ?_⟩
  filter_upwards [hconv] with x hx
  exact fun i => (continuous_apply i).continuousAt.tendsto.comp hx

end KPZIdentification.BLPPLandscape

end
