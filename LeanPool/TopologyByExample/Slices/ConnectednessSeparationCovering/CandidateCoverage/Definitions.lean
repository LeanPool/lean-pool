/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Generated.StudyTheory.Definitions
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Data

/-! # Boolean property profiles of topological spaces -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

universe u

-- Coordinate 0: abelian-fundamental-group
-- Coordinate 1: abelian-homeomorphism-group
-- Coordinate 2: acyclic
-- Coordinate 3: admits-topological-group-structure
-- Coordinate 4: alexandrov
-- Coordinate 5: almost-discrete
-- Coordinate 6: anticompact
-- Coordinate 7: arc-connected
-- Coordinate 8: aspherical
-- Coordinate 9: b-space
-- Coordinate 10: baire
-- Coordinate 11: biconnected
-- Coordinate 12: bihomogeneous
-- Coordinate 13: c-space
-- Coordinate 14: cardinality-at-most-2-to-c
-- Coordinate 15: cardinality-at-most-c
-- Coordinate 16: cardinality-c
-- Coordinate 17: cardinality-less-than-c
-- Coordinate 18: closed-discrete-continuum
-- Coordinate 19: coherent
-- Coordinate 20: compact-open-basis
-- Coordinate 21: compact-open-homeo-group
-- Coordinate 22: compact
-- Coordinate 23: complete-linearly-orderable
-- Coordinate 24: completely-metrizable
-- Coordinate 25: completely-normal
-- Coordinate 26: completely-regular
-- Coordinate 27: connected
-- Coordinate 28: contains-beta-nat
-- Coordinate 29: contractible
-- Coordinate 30: core-compact
-- Coordinate 31: corson-compact
-- Coordinate 32: countable-chain-condition
-- Coordinate 33: countable-dense-homogeneous
-- Coordinate 34: countable-dimensional
-- Coordinate 35: countable-extent
-- Coordinate 36: countable-homeomorphism-group
-- Coordinate 37: countable-tightness
-- Coordinate 38: countable
-- Coordinate 39: countably-compact
-- Coordinate 40: countably-metacompact
-- Coordinate 41: countably-paracompact
-- Coordinate 42: cw-complex
-- Coordinate 43: d-space
-- Coordinate 44: dim-at-most-one
-- Coordinate 45: discrete
-- Coordinate 46: dyadic
-- Coordinate 47: eberlein-compact
-- Coordinate 48: embeddable-in-real-line
-- Coordinate 49: euler-characteristic-zero
-- Coordinate 50: extremally-disconnected
-- Coordinate 51: f-space
-- Coordinate 52: finite-cantor-bendixson-rank
-- Coordinate 53: finite-dimensional
-- Coordinate 54: finite-fundamental-group
-- Coordinate 55: finite-homeomorphism-group
-- Coordinate 56: finite
-- Coordinate 57: finitely-generated-fundamental-group
-- Coordinate 58: finitely-generated-homology
-- Coordinate 59: finitely-many-orbits
-- Coordinate 60: first-countable
-- Coordinate 61: fixed-point-property
-- Coordinate 62: frechet-urysohn
-- Coordinate 63: fully-normal
-- Coordinate 64: fully-t4
-- Coordinate 65: functionally-hausdorff
-- Coordinate 66: h-space
-- Coordinate 67: has-closed-point
-- Coordinate 68: has-countable-dispersion-set
-- Coordinate 69: has-dispersion-point
-- Coordinate 70: has-isolated-point
-- Coordinate 71: has-nontrivial-convergent-sequence
-- Coordinate 72: hereditarily-connected
-- Coordinate 73: hereditarily-lindelof
-- Coordinate 74: hereditarily-paracompact
-- Coordinate 75: hereditarily-separable
-- Coordinate 76: homeomorphism-fixed-point-property
-- Coordinate 77: homogeneous
-- Coordinate 78: hyperconnected
-- Coordinate 79: indiscrete
-- Coordinate 80: kc-space
-- Coordinate 81: limit-point-compact
-- Coordinate 82: lindelof
-- Coordinate 83: linearly-orderable
-- Coordinate 84: locally-arc-connected
-- Coordinate 85: locally-compact
-- Coordinate 86: locally-connected
-- Coordinate 87: locally-path-connected
-- Coordinate 88: locally-relatively-compact
-- Coordinate 89: metacompact
-- Coordinate 90: metrizable
-- Coordinate 91: noetherian
-- Coordinate 92: normal
-- Coordinate 93: nowhere-locally-compact
-- Coordinate 94: omega-bounded
-- Coordinate 95: open-orbits
-- Coordinate 96: p-space
-- Coordinate 97: paracompact
-- Coordinate 98: path-connected
-- Coordinate 99: perfectly-normal
-- Coordinate 100: pseudocompact
-- Coordinate 101: punctiform
-- Coordinate 102: r0
-- Coordinate 103: radial
-- Coordinate 104: rationally-acyclic
-- Coordinate 105: realcompact
-- Coordinate 106: regular
-- Coordinate 107: rigid
-- Coordinate 108: scattered
-- Coordinate 109: scott
-- Coordinate 110: second-category
-- Coordinate 111: second-countable
-- Coordinate 112: semiregular
-- Coordinate 113: separable
-- Coordinate 114: sequential
-- Coordinate 115: sequentially-compact
-- Coordinate 116: sequentially-discrete
-- Coordinate 117: sigma-compact
-- Coordinate 118: sigma-locally-compact
-- Coordinate 119: sigma-locally-finite-base
-- Coordinate 120: simply-connected
-- Coordinate 121: sober
-- Coordinate 122: strongly-2-homogeneous
-- Coordinate 123: strongly-connected
-- Coordinate 124: strongly-locally-homogeneous
-- Coordinate 125: submetrizable
-- Coordinate 126: subsingleton
-- Coordinate 127: t-d
-- Coordinate 128: t0
-- Coordinate 129: t1
-- Coordinate 130: t2
-- Coordinate 131: torsion-free-fundamental-group
-- Coordinate 132: torsion-free-homology
-- Coordinate 133: torsion-homeomorphism-group
-- Coordinate 134: totally-disconnected
-- Coordinate 135: totally-path-disconnected
-- Coordinate 136: totally-separated
-- Coordinate 137: trivial-first-homology
-- Coordinate 138: ultraconnected
-- Coordinate 139: unique-sequential-limits
-- Coordinate 140: uniquely-homogeneous
-- Coordinate 141: urysohn
-- Coordinate 142: weakly-infinite-dimensional
-- Coordinate 143: weakly-locally-compact
-- Coordinate 144: weight-at-most-c
-- Coordinate 145: well-filtered
-- Coordinate 146: zero-dimensional
-- Coordinate 147: ?nonempty
-- Coordinate 148: ?nontrivial
@[expose] section
/-- The topological proposition represented by each coordinate of the full Boolean theory. -/
def proposition (X : Type u) [TopologicalSpace X] (i : Fin 149) : Prop :=
  TopologyByExample.Generated.StudyTheory.proposition X i
/-- The truth values of the full Boolean theory on a topological space. -/
noncomputable def topologyRow (X : Type u) [TopologicalSpace X] : Row 149 :=
  TopologyByExample.Generated.StudyTheory.topologyRow X
end

/-- Transfer a clause proof across equality of its index. -/
theorem satisfies_of_val_eq (X : Type u) [TopologicalSpace X] (i j : Fin 991)
    (equal : i.val = j.val) (satisfies : Satisfies (clauses j) (topologyRow X)) :
    Satisfies (clauses i) (topologyRow X) :=
  (Fin.ext equal).symm ▸ satisfies

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
