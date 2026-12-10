/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications1
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications2
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications3
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications4
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications5
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications6
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications7
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications8
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications9
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications10
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Implications11
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable

/-! # Why every topological profile appears in the candidate table -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

universe u

private theorem satisfies_block_0 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 0 ≤ i.val) (upper : i.val < 128) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 64 then
    if below1 : i.val < 32 then
      if below2 : i.val < 16 then
        satisfies_range_0 X i lower below2
      else
        satisfies_range_16 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 48 then
        satisfies_range_32 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_48 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 96 then
      if below2 : i.val < 80 then
        satisfies_range_64 X i (Nat.not_lt.mp below0) below2
      else
        satisfies_range_80 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 112 then
        satisfies_range_96 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_112 X i (Nat.not_lt.mp below2) upper

private theorem satisfies_block_128 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 128 ≤ i.val) (upper : i.val < 256) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 192 then
    if below1 : i.val < 160 then
      if below2 : i.val < 144 then
        satisfies_range_128 X i lower below2
      else
        satisfies_range_144 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 176 then
        satisfies_range_160 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_176 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 224 then
      if below2 : i.val < 208 then
        satisfies_range_192 X i (Nat.not_lt.mp below0) below2
      else
        satisfies_range_208 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 240 then
        satisfies_range_224 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_240 X i (Nat.not_lt.mp below2) upper

private theorem satisfies_block_256 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 256 ≤ i.val) (upper : i.val < 384) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 320 then
    if below1 : i.val < 288 then
      if below2 : i.val < 272 then
        satisfies_range_256 X i lower below2
      else
        satisfies_range_272 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 304 then
        satisfies_range_288 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_304 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 352 then
      if below2 : i.val < 336 then
        satisfies_range_320 X i (Nat.not_lt.mp below0) below2
      else
        satisfies_range_336 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 368 then
        satisfies_range_352 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_368 X i (Nat.not_lt.mp below2) upper

private theorem satisfies_block_384 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 384 ≤ i.val) (upper : i.val < 512) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 448 then
    if below1 : i.val < 416 then
      if below2 : i.val < 400 then
        satisfies_range_384 X i lower below2
      else
        satisfies_range_400 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 432 then
        satisfies_range_416 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_432 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 480 then
      if below2 : i.val < 464 then
        satisfies_range_448 X i (Nat.not_lt.mp below0) below2
      else
        satisfies_range_464 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 496 then
        satisfies_range_480 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_496 X i (Nat.not_lt.mp below2) upper

private theorem satisfies_block_512 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 512 ≤ i.val) (upper : i.val < 640) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 576 then
    if below1 : i.val < 544 then
      if below2 : i.val < 528 then
        satisfies_range_512 X i lower below2
      else
        satisfies_range_528 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 560 then
        satisfies_range_544 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_560 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 608 then
      if below2 : i.val < 592 then
        satisfies_range_576 X i (Nat.not_lt.mp below0) below2
      else
        satisfies_range_592 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 624 then
        satisfies_range_608 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_624 X i (Nat.not_lt.mp below2) upper

private theorem satisfies_block_640 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 640 ≤ i.val) (upper : i.val < 768) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 704 then
    if below1 : i.val < 672 then
      if below2 : i.val < 656 then
        satisfies_range_640 X i lower below2
      else
        satisfies_range_656 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 688 then
        satisfies_range_672 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_688 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 736 then
      if below2 : i.val < 720 then
        satisfies_range_704 X i (Nat.not_lt.mp below0) below2
      else
        satisfies_range_720 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 752 then
        satisfies_range_736 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_752 X i (Nat.not_lt.mp below2) upper

private theorem satisfies_block_768 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 768 ≤ i.val) (upper : i.val < 896) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 832 then
    if below1 : i.val < 800 then
      if below2 : i.val < 784 then
        satisfies_range_768 X i lower below2
      else
        satisfies_range_784 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 816 then
        satisfies_range_800 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_816 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 864 then
      if below2 : i.val < 848 then
        satisfies_range_832 X i (Nat.not_lt.mp below0) below2
      else
        satisfies_range_848 X i (Nat.not_lt.mp below2) below1
    else
      if below2 : i.val < 880 then
        satisfies_range_864 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_880 X i (Nat.not_lt.mp below2) upper

private theorem satisfies_block_896 (X : Type u) [TopologicalSpace X]
    (i : Fin 991) (lower : 896 ≤ i.val) (upper : i.val < 991) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 944 then
    if below1 : i.val < 912 then
      satisfies_range_896 X i lower below1
    else
      if below2 : i.val < 928 then
        satisfies_range_912 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_928 X i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 960 then
      satisfies_range_944 X i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 976 then
        satisfies_range_960 X i (Nat.not_lt.mp below1) below2
      else
        satisfies_range_976 X i (Nat.not_lt.mp below2) upper

/-- Every clause in the implication table holds on the profile of any topological space. -/
theorem topology_satisfies (X : Type u) [TopologicalSpace X] (i : Fin 991) :
    Satisfies (clauses i) (topologyRow X) :=
  if below512 : i.val < 512 then
    if below256 : i.val < 256 then
      if below128 : i.val < 128 then
        satisfies_block_0 X i (Nat.zero_le _) below128
      else
        satisfies_block_128 X i (Nat.not_lt.mp below128) below256
    else
      if below384 : i.val < 384 then
        satisfies_block_256 X i (Nat.not_lt.mp below256) below384
      else
        satisfies_block_384 X i (Nat.not_lt.mp below384) below512
  else
    if below768 : i.val < 768 then
      if below640 : i.val < 640 then
        satisfies_block_512 X i (Nat.not_lt.mp below512) below640
      else
        satisfies_block_640 X i (Nat.not_lt.mp below640) below768
    else
      if below896 : i.val < 896 then
        satisfies_block_768 X i (Nat.not_lt.mp below768) below896
      else
        satisfies_block_896 X i (Nat.not_lt.mp below896) i.isLt

/-- The candidate table contains the selected properties of every topological space. -/
theorem topology_coverage (X : Type u) [TopologicalSpace X] :
    ∃ j, (fun i ↦ topologyRow X (projection i)) = candidates j :=
  coverage (topologyRow X) (topology_satisfies X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
