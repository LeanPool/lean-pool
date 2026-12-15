/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses1
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses2
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses3
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses4
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses5
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses6
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses7
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses8
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses9
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses10
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses11
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses12
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses13
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses14
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses15
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Witnesses16

/-! # The witness table gives a lower bound on realizable profiles -/

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses

universe u

private theorem witness_block_0 (i : Fin 1448)
    (lower : 0 ≤ i.val) (upper : i.val < 96) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 48 then
    if below1 : i.val < 16 then
      witness_range_0 i lower below1
    else
      if below2 : i.val < 32 then
        witness_range_16 i (Nat.not_lt.mp below1) below2
      else
        witness_range_32 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 64 then
      witness_range_48 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 80 then
        witness_range_64 i (Nat.not_lt.mp below1) below2
      else
        witness_range_80 i (Nat.not_lt.mp below2) upper

private theorem witness_block_96 (i : Fin 1448)
    (lower : 96 ≤ i.val) (upper : i.val < 192) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 144 then
    if below1 : i.val < 112 then
      witness_range_96 i lower below1
    else
      if below2 : i.val < 128 then
        witness_range_112 i (Nat.not_lt.mp below1) below2
      else
        witness_range_128 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 160 then
      witness_range_144 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 176 then
        witness_range_160 i (Nat.not_lt.mp below1) below2
      else
        witness_range_176 i (Nat.not_lt.mp below2) upper

private theorem witness_block_192 (i : Fin 1448)
    (lower : 192 ≤ i.val) (upper : i.val < 288) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 240 then
    if below1 : i.val < 208 then
      witness_range_192 i lower below1
    else
      if below2 : i.val < 224 then
        witness_range_208 i (Nat.not_lt.mp below1) below2
      else
        witness_range_224 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 256 then
      witness_range_240 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 272 then
        witness_range_256 i (Nat.not_lt.mp below1) below2
      else
        witness_range_272 i (Nat.not_lt.mp below2) upper

private theorem witness_block_288 (i : Fin 1448)
    (lower : 288 ≤ i.val) (upper : i.val < 384) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 336 then
    if below1 : i.val < 304 then
      witness_range_288 i lower below1
    else
      if below2 : i.val < 320 then
        witness_range_304 i (Nat.not_lt.mp below1) below2
      else
        witness_range_320 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 352 then
      witness_range_336 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 368 then
        witness_range_352 i (Nat.not_lt.mp below1) below2
      else
        witness_range_368 i (Nat.not_lt.mp below2) upper

private theorem witness_block_384 (i : Fin 1448)
    (lower : 384 ≤ i.val) (upper : i.val < 480) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 432 then
    if below1 : i.val < 400 then
      witness_range_384 i lower below1
    else
      if below2 : i.val < 416 then
        witness_range_400 i (Nat.not_lt.mp below1) below2
      else
        witness_range_416 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 448 then
      witness_range_432 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 464 then
        witness_range_448 i (Nat.not_lt.mp below1) below2
      else
        witness_range_464 i (Nat.not_lt.mp below2) upper

private theorem witness_block_480 (i : Fin 1448)
    (lower : 480 ≤ i.val) (upper : i.val < 576) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 528 then
    if below1 : i.val < 496 then
      witness_range_480 i lower below1
    else
      if below2 : i.val < 512 then
        witness_range_496 i (Nat.not_lt.mp below1) below2
      else
        witness_range_512 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 544 then
      witness_range_528 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 560 then
        witness_range_544 i (Nat.not_lt.mp below1) below2
      else
        witness_range_560 i (Nat.not_lt.mp below2) upper

private theorem witness_block_576 (i : Fin 1448)
    (lower : 576 ≤ i.val) (upper : i.val < 672) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 624 then
    if below1 : i.val < 592 then
      witness_range_576 i lower below1
    else
      if below2 : i.val < 608 then
        witness_range_592 i (Nat.not_lt.mp below1) below2
      else
        witness_range_608 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 640 then
      witness_range_624 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 656 then
        witness_range_640 i (Nat.not_lt.mp below1) below2
      else
        witness_range_656 i (Nat.not_lt.mp below2) upper

private theorem witness_block_672 (i : Fin 1448)
    (lower : 672 ≤ i.val) (upper : i.val < 768) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 720 then
    if below1 : i.val < 688 then
      witness_range_672 i lower below1
    else
      if below2 : i.val < 704 then
        witness_range_688 i (Nat.not_lt.mp below1) below2
      else
        witness_range_704 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 736 then
      witness_range_720 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 752 then
        witness_range_736 i (Nat.not_lt.mp below1) below2
      else
        witness_range_752 i (Nat.not_lt.mp below2) upper

private theorem witness_block_768 (i : Fin 1448)
    (lower : 768 ≤ i.val) (upper : i.val < 864) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 816 then
    if below1 : i.val < 784 then
      witness_range_768 i lower below1
    else
      if below2 : i.val < 800 then
        witness_range_784 i (Nat.not_lt.mp below1) below2
      else
        witness_range_800 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 832 then
      witness_range_816 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 848 then
        witness_range_832 i (Nat.not_lt.mp below1) below2
      else
        witness_range_848 i (Nat.not_lt.mp below2) upper

private theorem witness_block_864 (i : Fin 1448)
    (lower : 864 ≤ i.val) (upper : i.val < 960) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 912 then
    if below1 : i.val < 880 then
      witness_range_864 i lower below1
    else
      if below2 : i.val < 896 then
        witness_range_880 i (Nat.not_lt.mp below1) below2
      else
        witness_range_896 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 928 then
      witness_range_912 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 944 then
        witness_range_928 i (Nat.not_lt.mp below1) below2
      else
        witness_range_944 i (Nat.not_lt.mp below2) upper

private theorem witness_block_960 (i : Fin 1448)
    (lower : 960 ≤ i.val) (upper : i.val < 1056) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1008 then
    if below1 : i.val < 976 then
      witness_range_960 i lower below1
    else
      if below2 : i.val < 992 then
        witness_range_976 i (Nat.not_lt.mp below1) below2
      else
        witness_range_992 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 1024 then
      witness_range_1008 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 1040 then
        witness_range_1024 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1040 i (Nat.not_lt.mp below2) upper

private theorem witness_block_1056 (i : Fin 1448)
    (lower : 1056 ≤ i.val) (upper : i.val < 1152) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1104 then
    if below1 : i.val < 1072 then
      witness_range_1056 i lower below1
    else
      if below2 : i.val < 1088 then
        witness_range_1072 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1088 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 1120 then
      witness_range_1104 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 1136 then
        witness_range_1120 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1136 i (Nat.not_lt.mp below2) upper

private theorem witness_block_1152 (i : Fin 1448)
    (lower : 1152 ≤ i.val) (upper : i.val < 1248) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1200 then
    if below1 : i.val < 1168 then
      witness_range_1152 i lower below1
    else
      if below2 : i.val < 1184 then
        witness_range_1168 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1184 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 1216 then
      witness_range_1200 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 1232 then
        witness_range_1216 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1232 i (Nat.not_lt.mp below2) upper

private theorem witness_block_1248 (i : Fin 1448)
    (lower : 1248 ≤ i.val) (upper : i.val < 1344) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1296 then
    if below1 : i.val < 1264 then
      witness_range_1248 i lower below1
    else
      if below2 : i.val < 1280 then
        witness_range_1264 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1280 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 1312 then
      witness_range_1296 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 1328 then
        witness_range_1312 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1328 i (Nat.not_lt.mp below2) upper

private theorem witness_block_1344 (i : Fin 1448)
    (lower : 1344 ≤ i.val) (upper : i.val < 1440) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1392 then
    if below1 : i.val < 1360 then
      witness_range_1344 i lower below1
    else
      if below2 : i.val < 1376 then
        witness_range_1360 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1376 i (Nat.not_lt.mp below2) below0
  else
    if below1 : i.val < 1408 then
      witness_range_1392 i (Nat.not_lt.mp below0) below1
    else
      if below2 : i.val < 1424 then
        witness_range_1408 i (Nat.not_lt.mp below1) below2
      else
        witness_range_1424 i (Nat.not_lt.mp below2) upper

private theorem witness_block_1440 (i : Fin 1448)
    (lower : 1440 ≤ i.val) (upper : i.val < 1448) : witnessRows i ∈ realisedRows :=
  witness_range_1440 i lower upper

/-- Every row of the witness table is realized by a topological space. -/
theorem witnessRows_realised (i : Fin 1448) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 768 then
    if below1 : i.val < 384 then
      if below2 : i.val < 192 then
        if below3 : i.val < 96 then
          witness_block_0 i (Nat.zero_le _) below3
        else
          witness_block_96 i (Nat.not_lt.mp below3) below2
      else
        if below3 : i.val < 288 then
          witness_block_192 i (Nat.not_lt.mp below2) below3
        else
          witness_block_288 i (Nat.not_lt.mp below3) below1
    else
      if below2 : i.val < 576 then
        if below3 : i.val < 480 then
          witness_block_384 i (Nat.not_lt.mp below1) below3
        else
          witness_block_480 i (Nat.not_lt.mp below3) below2
      else
        if below3 : i.val < 672 then
          witness_block_576 i (Nat.not_lt.mp below2) below3
        else
          witness_block_672 i (Nat.not_lt.mp below3) below0
  else
    if below1 : i.val < 1152 then
      if below2 : i.val < 960 then
        if below3 : i.val < 864 then
          witness_block_768 i (Nat.not_lt.mp below0) below3
        else
          witness_block_864 i (Nat.not_lt.mp below3) below2
      else
        if below3 : i.val < 1056 then
          witness_block_960 i (Nat.not_lt.mp below2) below3
        else
          witness_block_1056 i (Nat.not_lt.mp below3) below1
    else
      if below2 : i.val < 1344 then
        if below3 : i.val < 1248 then
          witness_block_1152 i (Nat.not_lt.mp below1) below3
        else
          witness_block_1248 i (Nat.not_lt.mp below3) below2
      else
        if below3 : i.val < 1440 then
          witness_block_1344 i (Nat.not_lt.mp below2) below3
        else
          witness_block_1440 i (Nat.not_lt.mp below3) i.isLt

/-- At least 1,448 of the profiles are realizable. -/
theorem lower_bound : 1448 ≤ realisedRows.ncard :=
  TopologyByExample.Slices.Sparse.le_ncard_of_witnesses realisedRows witnessRows
    witnessRows_injective witnessRows_realised
end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
