/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap

/-!
# Signed section gaps of the specified source host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–250,
and §2.4, lines 269–280; `coord/PROOF_ROUTE.md`, Section 2, items 3–5.
DAG node: `D_HostSectionGaps`.

`Data` specializes the existing ODE-based `SeparatrixGap.LocalData` to the actual
evaluated source family and its one cyclic edge index. It labels the fixed sections,
endpoint saddles, incident half-branches and reference portions of their routes.
It is a specification of supplied witnesses, not an assertion that they exist.
Constructing these witnesses, proving smooth dependence and proving the entire
zero-gap slice belong to `G11D_SmoothSourceSectionHits` and `G11_SectionGapRegularity`.

The gap is exactly the existing `vectorGap`. Moving the origin to the stable hit
does not introduce a new branch-intersection definition. The fixed-ratio Jacobian
uses the derivative in q only at `(q,τ)=(0,0)`; differentiability and rank are separate
theorem obligations. No source existence theorem is used to define any data here.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set HostSourceFamily
open Hilbert16Target (Plane)

/-- An existing source vertex in the frozen target plane, using Mathlib's pair/`Fin 2`
equivalence. Source: §2.1, cyclic corner enumeration, lines 185–193. -/
def vertexPoint {s : ℕ} (d : HostSourceFamily.Data s) (e : Edge s) : Plane :=
  (finTwoArrowEquiv ℝ).symm (d.labeling.geometry.vertex e)

/-- The existing positively oriented source edge in the frozen target plane.
Its endpoints are vertex `e` and vertex `next e`. Source: §§2.1–2.3. -/
def edgePoint {s : ℕ} (d : HostSourceFamily.Data s) (e : Edge s) (t : ℝ) : Plane :=
  (finTwoArrowEquiv ℝ).symm (d.labeling.geometry.edge e t)

/-- Source-compatible local section and branch witnesses for one fixed `T`.

Source: §2.3, lines 232–250, with the local branch/route choices made explicit as in
`G05D_SeparatrixGap`; moving stable centers are used in §2.4, lines 269–280.

The unit rays are positive multiples of the outgoing edge tangent and the negative
incoming edge tangent, respectively. Thus they select the two incident boundary
half-branches, including at the cyclic wraparound. The two cut parameters label
reference subarcs covered by the existing local balls and regular corridors; they
are spatial edge parameters, not flight times. Positive finite time windows and
actual ODE witnesses for every parameter are already fields of `localData`.

All these are supplied geometric witnesses. Neither regularity of hit coordinates,
zero gaps on the whole `q=0` slice, nor a Jacobian estimate is a field of this structure.
Sections may have either signed orientation. Their existence for the source family
must be proved downstream, not assumed as a hypothesis of the final target.
-/
structure Data {s : ℕ} (d : HostSourceFamily.Data s) (T : ℝ) where
  /-- One common parameter neighborhood, open and containing zero by `localData`. -/
  parameters : Set (Parameters s)
  /-- Reuse exactly the original field, sections, branch hits and signed coordinates. -/
  localData : (e : Edge s) →
    SeparatrixGap.LocalData parameters (HostSourceFamily.parameterField d T)
  /-- Location of the section origin strictly inside each actual reference edge. -/
  sectionPosition : Edge s → ℝ
  sectionPosition_mem : ∀ e, sectionPosition e ∈ Ioo (0 : ℝ) 1
  section_origin : ∀ e,
    (localData e).crossSection.parametrization 0 = edgePoint d e (sectionPosition e)
  /-- Fixed outgoing endpoint of the very same source edge. -/
  outgoing_endpoint : ∀ e, ∀ p ∈ parameters,
    (localData e).outgoing.equilibrium p = vertexPoint d e
  /-- Fixed incoming endpoint, with the last edge ending at vertex zero. -/
  incoming_endpoint : ∀ e, ∀ p ∈ parameters,
    (localData e).incoming.equilibrium p = vertexPoint d (ChebyshevGeometry.next e)
  /-- Ray pointing away from the outgoing saddle into this edge. -/
  outgoing_direction : ∀ e, ∀ p ∈ parameters, ∃ a : ℝ, 0 < a ∧
    (localData e).outgoing.ray p = a • deriv (edgePoint d e) 0
  /-- Ray pointing away from the incoming saddle back into this edge. -/
  incoming_direction : ∀ e, ∀ p ∈ parameters, ∃ a : ℝ, 0 < a ∧
    (localData e).incoming.ray p = a • (-deriv (edgePoint d e) 1)
  /-- A reference point between the outgoing saddle and the section. -/
  outgoingCut : Edge s → ℝ
  outgoingCut_mem : ∀ e, outgoingCut e ∈ Ioo 0 (sectionPosition e)
  /-- A reference point between the section and the incoming saddle. -/
  incomingCut : Edge s → ℝ
  incomingCut_mem : ∀ e, incomingCut e ∈ Ioo (sectionPosition e) 1
  /-- The initial reference half-arc is in the specified outgoing local ball. -/
  outgoing_local_arc : ∀ e, ∀ t ∈ Ioc 0 (outgoingCut e),
    edgePoint d e t ∈ Metric.ball (vertexPoint d e) (localData e).outgoing.radius
  /-- The terminal reference half-arc is in the specified incoming local ball. -/
  incoming_local_arc : ∀ e, ∀ t ∈ Ico (incomingCut e) 1,
    edgePoint d e t ∈ Metric.ball (vertexPoint d (ChebyshevGeometry.next e))
      (localData e).incoming.radius
  /-- The outgoing regular route covers its trimmed reference subarc. -/
  outgoing_corridor_arc : ∀ e, ∀ t ∈ Icc (outgoingCut e) (sectionPosition e),
    edgePoint d e t ∈ (localData e).outgoing.corridor
  /-- The incoming regular route covers its trimmed reference subarc. -/
  incoming_corridor_arc : ∀ e, ∀ t ∈ Icc (sectionPosition e) (incomingCut e),
    edgePoint d e t ∈ (localData e).incoming.corridor

variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}

/-- The stable hit's signed coordinate on each fixed section, source §2.4.
This is the scalar moving center, not a second definition of a branch hit. -/
def movingCenter (D : Data d T) (p : Parameters s) (e : Edge s) : ℝ :=
  (D.localData e).stableCoordinate p

/-- The actual stable intersection serving as the moving section origin, §2.4.
Its ODE witness is the existing `LocalData.stable_hit`. -/
def movingOrigin (D : Data d T) (p : Parameters s) (e : Edge s) : Plane :=
  (D.localData e).stableIntersection p

/-- The valid interval for the section coordinate centered at the stable hit, §2.4.
It is a translate of the original signed interval, and contains zero for `p∈parameters`.
No assertion about a total extension of a section outside this interval is made. -/
def centeredInterval (D : Data d T) (p : Parameters s) (e : Edge s) : Set ℝ :=
  Ioo (-(D.localData e).crossSection.radius - movingCenter D p e)
    ((D.localData e).crossSection.radius - movingCenter D p e)

/-- The same physical section, with its coordinate translated by the stable hit, §2.4.
The geometric domain is `centeredInterval`; this total function merely extends it. -/
def centeredParametrization (D : Data d T) (p : Parameters s) (e : Edge s)
    (t : ℝ) : Plane :=
  (D.localData e).crossSection.parametrization (movingCenter D p e + t)

/-- The existing signed coordinate minus its moving stable center, §2.4.
It is used on the original section's `coordinateDomain`. -/
def centeredCoordinate (D : Data d T) (p : Parameters s) (e : Edge s) (z : Plane) : ℝ :=
  (D.localData e).crossSection.coordinate z - movingCenter D p e

/-- The actual source splitting vector `Δ(T,q,τ)`, source §2.3, lines 239–250.
This is exactly `SeparatrixGap.vectorGap`, with the source edge indices and evaluated
field already fixed by `Data`. Values outside the parameter neighborhood are extensions. -/
def gap (D : Data d T) (p : Parameters s) : Edge s → ℝ :=
  SeparatrixGap.vectorGap D.localData p

/-- The derivative of the source gap vector in q at `(q,τ)=(0,0)`, §2.3.
The saddle-ratio parameter is held fixed at zero. This uses Mathlib's total `fderiv`;
its interpretation as a first variation requires the later differentiability theorem. -/
def qDerivative (D : Data d T) : (Edge s → ℝ) →L[ℝ] (Edge s → ℝ) :=
  fderiv ℝ (fun q ↦ gap D (q, 0)) 0

/-- The fixed-ratio source Jacobian, row `e` = gap and column `e'` = perturbation,
source §2.3, Lemma `lem:melnikov`. Both indices are literally `HostSourceFamily.Edge s`.
No rank or differentiability assertion is incorporated into this definition. -/
def jacobian (D : Data d T) : Matrix (Edge s) (Edge s) ℝ :=
  fun e e' ↦ qDerivative D (Pi.single e' 1) e

end Hilbert16.HostSectionGaps
