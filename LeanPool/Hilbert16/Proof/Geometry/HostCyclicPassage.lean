/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps

/-!
# Forward cyclic passages of the specified polynomial host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 253–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `D_HostCyclicPassage`.

A transition through corner `k` goes from edge `previous k` to edge `k`. Consequently
one turn visits corners `0,…,S-1`, starting and ending on edge `last s`. All coordinates
are the existing stable-hit-centered coordinates, and all trajectories solve the same
evaluated `HostSourceFamily.parameterField d T p`. No independent final chart is chosen.

The structures below specify supplied neighborhoods and passage witnesses; they assert
no existence theorem. In particular an admissible finite chain is not by definition a
first return. Constructing the local passages, proving smoothness, obtaining separated
neighborhoods and proving that a glued chain has no earlier hit are the obligations of
`G11_SectionGapRegularity`, `G11B_SeparatedCyclicNeighborhoods` and `G11_FirstReturnTube`.
No complete flow, uniform flight-time bound or invariant input interval is required.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostCyclicPassage

open Set HostSourceFamily
open Hilbert16Target (Plane)

variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}

/-- The section visited at a boundary of the finite chain, indexed by `0,…,S`.
Boundary zero is on the last edge; boundary `j+1` is on edge `j`. Thus boundary `S`
uses the original last edge as well. Source: cyclic section convention in §2.4.
This is an index into the supplied sections, not a new section or coordinate system. -/
def sectionIndex (s : ℕ) (j : Fin (ChebyshevGeometry.size s + 1)) : Edge s :=
  if h : j.val = 0 then last s
  else ⟨j.val - 1, by omega⟩

/-- Selected open neighborhoods for the incoming regular piece, corner and outgoing
regular piece of each transition. Source: the joined corner/edge maps of §2.4 and
the neighborhood bookkeeping in `G11B_SeparatedCyclicNeighborhoods`.

The reference subarcs are those of the very same source edges and cut parameters in
`HostSectionGaps.Data`. A parameter-dependent open sector selects the interior corner
passage inside the fixed corner neighborhood and excludes the saddle itself. Constructing
these choices and identifying the sector with a corrected forward Dulac chart are later
obligations. No disjointness, coverage of perturbed trajectories or no-early-hit conclusion
is imposed here. Adjacent pieces may overlap at their entrance and exit cuts. -/
structure Neighborhoods (D : HostSectionGaps.Data d T) where
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : Edge s → Set Plane
  /-- Compact support assigned to each saddle corner. -/
  corner : Edge s → Set Plane
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : Edge s → Set Plane
  incoming_open : ∀ k, IsOpen (incoming k)
  corner_open : ∀ k, IsOpen (corner k)
  outgoing_open : ∀ k, IsOpen (outgoing k)
  vertex_mem : ∀ k, HostSectionGaps.vertexPoint d k ∈ corner k
  incoming_reference : ∀ k, ∀ t ∈
    Icc (D.sectionPosition (previous k)) (D.incomingCut (previous k)),
    HostSectionGaps.edgePoint d (previous k) t ∈ incoming k
  outgoing_reference : ∀ k, ∀ t ∈ Icc (D.outgoingCut k) (D.sectionPosition k),
    HostSectionGaps.edgePoint d k t ∈ outgoing k
  corner_incoming_reference : ∀ k, ∀ t ∈ Icc (D.incomingCut (previous k)) 1,
    HostSectionGaps.edgePoint d (previous k) t ∈ corner k
  corner_outgoing_reference : ∀ k, ∀ t ∈ Icc 0 (D.outgoingCut k),
    HostSectionGaps.edgePoint d k t ∈ corner k
  /-- Local sector of the saddle chart used for the passage. -/
  sector : Parameters s → Edge s → Set Plane
  sector_open : ∀ p ∈ D.parameters, ∀ k, IsOpen (sector p k)
  sector_sub : ∀ p ∈ D.parameters, ∀ k, sector p k ⊆ corner k
  sector_avoids_vertex : ∀ p ∈ D.parameters, ∀ k,
    HostSectionGaps.vertexPoint d k ∉ sector p k

/-- A positive finite forward transition through corner `k` for the specified field.
Source: §2.4, joined local transitions, with the corrected forward direction in G09.

The input is strictly positive in its stable-centered chart. The output only has to
belong to the next physical section: a split connection can have negative output.
The two strict intermediate times record entrance into and exit from the chosen corner
sector. The closed subinterval conditions include their common seam points. The ODE is
Mathlib's `IsIntegralCurveOn` on the entire closed flight interval, including the seams.
This predicate does not assert that the transition exists, is unique, is smooth, or
avoids the initial section during a whole cyclic circuit. -/
def IsTransition (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (p : Parameters s) (k : Edge s) (x y duration : ℝ) (path : ℝ → Plane) : Prop :=
  p ∈ D.parameters ∧
  0 < x ∧ x ∈ HostSectionGaps.centeredInterval D p (previous k) ∧
  y ∈ HostSectionGaps.centeredInterval D p k ∧
  0 < duration ∧
  IsIntegralCurveOn path (fun _ ↦ HostSourceFamily.parameterField d T p)
    (Icc 0 duration) ∧
  path 0 = HostSectionGaps.centeredParametrization D p (previous k) x ∧
  path duration = HostSectionGaps.centeredParametrization D p k y ∧
  ∃ entry exit : ℝ, 0 < entry ∧ entry < exit ∧ exit < duration ∧
    (∀ t ∈ Icc 0 entry, path t ∈ N.incoming k) ∧
    (∀ t ∈ Icc entry exit, path t ∈ N.sector p k) ∧
    (∀ t ∈ Icc exit duration, path t ∈ N.outgoing k)

/-- A finite matching chain of actual transitions, at one frozen parameter `p`.
Source: §2.4, the composition of all `S` corner/edge maps. Only coordinates numbered
`0,…,S` are used. The final coordinate need not equal the initial one or be positive.
This is a conjunction of local witnesses, not a claim about a glued first return. -/
def IsTransitionChain (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (p : Parameters s) (coordinate : ℕ → ℝ) (flight : Edge s → ℝ)
    (path : Edge s → ℝ → Plane) : Prop :=
  ∀ k : Edge s, IsTransition D N p k (coordinate k.val) (coordinate (k.val + 1))
    (flight k) (path k)

/-- The physical time of a finite chain is the sum of its actual local flight times.
Source: §2.4, first-return construction. Positivity follows from a chain witness and
`S=4s²+2>0`; no bound as the coordinates tend to the separatrices is asserted. -/
def chainDuration (flight : Edge s → ℝ) : ℝ := ∑ k, flight k

/-- Supplied local maps on open, possibly partial parameter/input domains.
Source: the actual maps `R_k` in §2.4. The values, times and paths outside `domain k`
are mere total extensions. Openness gives a genuine neighborhood of each admissible
input; no domain is asserted to contain every positive input or to be nonempty.
Existence and regularity are separate theorem obligations, not definitional choices. -/
structure TransitionMaps (D : HostSectionGaps.Data d T) (N : Neighborhoods D) where
  /-- State or product domain used by the local construction. -/
  domain : Edge s → Set (Parameters s × ℝ)
  domain_open : ∀ k, IsOpen (domain k)
  /-- Return or transition map in the chosen section coordinates. -/
  passage : Edge s → Parameters s → ℝ → ℝ
  /-- Time along the trajectory between the chosen sections. -/
  flight : Edge s → Parameters s → ℝ → ℝ
  /-- Parameterized state along the tracked trajectory. -/
  path : Edge s → Parameters s → ℝ → ℝ → Plane
  realizes : ∀ k, ∀ z ∈ domain k,
    IsTransition D N z.1 k z.2 (passage k z.1 z.2) (flight k z.1 z.2) (path k z.1 z.2)

/-- Corner index in the cyclic enumeration, source §2.4. For `n<S` this is just `n`.
The modulo only makes the recursion total; the one-turn construction uses exactly `S`
steps, so the variable last ratio still occurs at the final corner `last s`. -/
def cornerIndex (s n : ℕ) : Edge s :=
  ⟨n % ChebyshevGeometry.size s, Nat.mod_lt _ (by unfold ChebyshevGeometry.size; omega)⟩

/-- Scalar prefix composition in the matching stable-centered charts, source §2.4.
Its geometric meaning requires every used input to lie in the corresponding domain. -/
def prefixValue {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    (R : TransitionMaps D N) (p : Parameters s) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => R.passage (cornerIndex s n) p (prefixValue R p x n)

/-- The actual domain condition for all `S` transitions of one circuit, source §2.4.
It requires positive admissible intermediate inputs but does not require the final
output to lie in the initial-input domain. -/
def IsAdmissible {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    (R : TransitionMaps D N) (p : Parameters s) (x : ℝ) : Prop :=
  ∀ k : Edge s, (p, prefixValue R p x k.val) ∈ R.domain k

/-- The one-turn scalar composition, read in the same last-edge chart at both ends.
Source: §2.4, the unscaled return composition. Its identification as a first return
requires the separate first-hit theorem, even on admissible inputs. -/
def oneTurn {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    (R : TransitionMaps D N) (p : Parameters s) (x : ℝ) : ℝ :=
  prefixValue R p x (ChebyshevGeometry.size s)

/-- A genuine positive first return to the entire chosen physical section.
Source: §2.4, line 280, and `coord/PROOF_ROUTE.md`, Section 2, item 5.

Both endpoints use exactly the same existing section, stable center and coordinate
interval. Avoidance concerns `SignedSection.image`, including points outside any smaller
initial-input neighborhood. The endpoints may differ, and no periodicity is assumed.
The path solves the original polynomial field on `[0,duration]`; total extensions
outside that interval have no role. Existence is not needed to define this predicate. -/
def IsFirstReturn (D : HostSectionGaps.Data d T) (p : Parameters s) (e : Edge s)
    (x y duration : ℝ) (path : ℝ → Plane) : Prop :=
  p ∈ D.parameters ∧
  x ∈ HostSectionGaps.centeredInterval D p e ∧
  y ∈ HostSectionGaps.centeredInterval D p e ∧
  0 < duration ∧
  IsIntegralCurveOn path (fun _ ↦ HostSourceFamily.parameterField d T p)
    (Icc 0 duration) ∧
  path 0 = HostSectionGaps.centeredParametrization D p e x ∧
  path duration = HostSectionGaps.centeredParametrization D p e y ∧
  ∀ t ∈ Ioo 0 duration, path t ∉ (D.localData e).crossSection.image

/-- A supplied first-return map on an actual open neighborhood of one initial point.
Source: §2.4, first return on a neighborhood of the legal tube. This structure records
the geometric witnesses only; later theorems must construct them and prove smoothness.
Its output is in the physical section but need not lie in `domain`. The same frozen
field is used for every initial point. No total/global return map is chosen. -/
structure LocalReturn (D : HostSectionGaps.Data d T) (p : Parameters s)
    (e : Edge s) (initial : ℝ) where
  /-- State or product domain used by the local construction. -/
  domain : Set ℝ
  domain_open : IsOpen domain
  initial_mem : initial ∈ domain
  /-- Section map in the source and target coordinates. -/
  map : ℝ → ℝ
  /-- Time along the trajectory between the chosen sections. -/
  flight : ℝ → ℝ
  /-- Parameterized state along the tracked trajectory. -/
  path : ℝ → ℝ → Plane
  realizes : ∀ x ∈ domain, IsFirstReturn D p e x (map x) (flight x) (path x)

/-- The domain after using one scale on the initial and final section, source §2.4.
For geometric rescaling use `0<scale`; this preimage is meaningful for any real scale
as a set, without claiming a coordinate conjugacy when the scale is zero. -/
def rescaledDomain {D : HostSectionGaps.Data d T} {p : Parameters s}
    {e : Edge s} {initial : ℝ} (R : LocalReturn D p e initial) (scale : ℝ) : Set ℝ :=
  (fun x ↦ scale * x) ⁻¹' R.domain

/-- The return expressed using the identical scale at both endpoints, source §2.4:
`x ↦ R(scale*x)/scale`. Its geometric use requires `0<scale` and membership in
`rescaledDomain`; the total extension at scale zero is not a conjugacy. -/
def rescaledReturn {D : HostSectionGaps.Data d T} {p : Parameters s}
    {e : Edge s} {initial : ℝ} (R : LocalReturn D p e initial) (scale x : ℝ) : ℝ :=
  R.map (scale * x) / scale

end Hilbert16.HostCyclicPassage
