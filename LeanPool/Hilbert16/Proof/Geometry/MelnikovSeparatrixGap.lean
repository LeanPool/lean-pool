/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData

/-!
# Actual separatrix-gap selectors for a reference connection

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–249
(`lem:melnikov`); DAG node `D_G06_SeparatrixGap` and `coord/PROOF_ROUTE.md`, Section 2.

We reuse `SeparatrixGap.BranchRoute`, `IsUnstableHit` and `IsStableHit`. In particular,
the witnesses solve the physical field `ConnectionData.field T q`, have the selected
asymptotic rays, stay in local saddle balls and compact regular corridors, and have
travel times in fixed positive windows. Their no-other-hit clauses exclude later
returns. These are the existing local geometric hit relations, not integral formulas.

`GapChoices` records compatible local choices for a fixed nonnegative `T`, including
the unperturbed hits at the section origin. It assumes no perturbed-hit existence,
uniqueness, parameter smoothness or Melnikov identity. Its construction and all these
analytic conclusions belong to `G06A_SeparatrixFirstVariation`. The section radius may
be shortened while preserving the original parametrization and signed coordinate.

The unique-hit selector is total: a unique hit is selected by classical choice; both
absence and nonuniqueness give the explicit fallback zero. G06A must show the fallback
is unused near parameter zero and identify the resulting gap with `LocalData.gap`
for the same routes. Physical travel windows must be chosen after the positive time
change; the given `gamma` has `X0` time and is not silently used as an `X_(T,0)` orbit.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Hilbert16.Melnikov.ConnectionData

open Hilbert16Target (Plane)

variable {I : Type*} [Fintype I]

/-- Compatible geometric choices for the actual gap at a fixed nonnegative `T`.
Source: §2.3, lines 239–249, with the local-choice convention of D_G06_SeparatrixGap.

The routes use the existing physical ODE hit predicates. The outgoing ray points from
`curve 0` into the arc; the incoming ray points from `curve 1` into the arc and thus
has the opposite sign to `deriv curve 1`. Normalization uses the existing plane norm
only to label a ray; it is not a Euclidean density in a Melnikov integral.

Only the two reference hits at `q = 0` are certified here, to ensure the choices follow
the reference connection. They impose no condition at a nonzero parameter. In
particular, this record does not contain the coordinate functions to be constructed,
unique-hit assertions, or their smoothness. The route windows and corridors are fixed
as `q` varies. Assembling such choices from the reference connection, with a short
enough section, remains part of G06A, not an assumption on the source polynomial host. -/
structure GapChoices (D : ConnectionData I) (T : ℝ) where
  time_nonneg : 0 ≤ T
  /-- Parameter set on which the construction and its identities hold. -/
  parameters : Set (I → ℝ)
  parameters_open : IsOpen parameters
  zero_mem : (0 : I → ℝ) ∈ parameters
  /-- Physical cross-section transverse to the reference flow. -/
  crossSection : SeparatrixGap.SignedSection
  section_radius_le : crossSection.radius ≤ D.crossSection.radius
  section_parametrization : crossSection.parametrization = D.crossSection.parametrization
  section_coordinate : crossSection.coordinate = D.crossSection.coordinate
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : SeparatrixGap.BranchRoute parameters (D.field T)
    (parameters ×ˢ D.domain) crossSection
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : SeparatrixGap.BranchRoute parameters (D.field T)
    (parameters ×ˢ D.domain) crossSection
  outgoing_equilibrium : ∀ q ∈ parameters, outgoing.equilibrium q = D.pointMinus
  incoming_equilibrium : ∀ q ∈ parameters, incoming.equilibrium q = D.pointPlus
  outgoing_ray : ∀ q ∈ parameters,
    outgoing.ray q = ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0
  incoming_ray : ∀ q ∈ parameters,
    incoming.ray q = -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1)
  outgoing_rate_pos : ∀ q ∈ parameters, 0 < outgoing.rate q
  incoming_rate_neg : ∀ q ∈ parameters, incoming.rate q < 0
  reference_unstable_hit : SeparatrixGap.IsUnstableHit outgoing 0 0
  reference_stable_hit : SeparatrixGap.IsStableHit incoming 0 0

/-- Select the unique real coordinate satisfying an actual hit relation, and use zero
when there is no unique coordinate. Source: the explicit totalization convention in
D_G06_SeparatrixGap for the geometric splitting of §2.3, lines 239–249.
No integral, smoothness assertion, or unproved existence theorem supplies this value. -/
def uniqueHitCoordinate (hit : ℝ → Prop) : ℝ := by
  classical
  exact if h : ∃! s, hit s then h.exists.choose else 0

namespace GapChoices

variable {D : ConnectionData I} {T : ℝ}

/-- The uniquely selected outgoing unstable section coordinate for the physical field
`D.field T q`, with the explicit zero fallback. Source: §2.3, lines 239–249, and the
unstable hit relation of G05D reused by D_G06_SeparatrixGap. -/
def unstableCoordinate (C : GapChoices D T) (q : I → ℝ) : ℝ :=
  uniqueHitCoordinate (SeparatrixGap.IsUnstableHit C.outgoing q)

/-- The uniquely selected incoming stable section coordinate for the same physical
field and section, with the explicit zero fallback. Source: §2.3, lines 239–249,
and the stable hit relation of G05D reused by D_G06_SeparatrixGap. -/
def stableCoordinate (C : GapChoices D T) (q : I → ℝ) : ℝ :=
  uniqueHitCoordinate (SeparatrixGap.IsStableHit C.incoming q)

/-- The unstable-minus-stable signed gap `Δ_T(q)` on the selected local section.
Source: the actual connection splitting in §2.3, `lem:melnikov`, lines 239–249.
Near zero, G06A proves unique-hit existence and identifies this expression with the
existing `SeparatrixGap.LocalData.gap` for compatible routes. Outside that neighborhood
the total selector is still defined, without a claimed geometric splitting theorem. -/
def gap (C : GapChoices D T) (q : I → ℝ) : ℝ :=
  C.unstableCoordinate q - C.stableCoordinate q

end GapChoices
end Hilbert16.Melnikov.ConnectionData
