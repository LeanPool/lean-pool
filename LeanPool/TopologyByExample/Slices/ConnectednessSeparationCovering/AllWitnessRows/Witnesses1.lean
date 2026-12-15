/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Table
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard00
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard01
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard02
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard03
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard04
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard05
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard06
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard07
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard08
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard09
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard10
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard11
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard12
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard13
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard14
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard15

/-! # Realizability of rows in the witness table -/

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses

universe u

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_0 (i : Fin 1448) (lower : 0 ≤ i.val)
    (upper : i.val < 16) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 8 then
    if below1 : i.val < 4 then
      if below2 : i.val < 2 then
        if below3 : i.val < 1 then
          witness_mem_of_val_eq i ⟨0, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow0
        else
          witness_mem_of_val_eq i ⟨1, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1
      else
        if below3 : i.val < 3 then
          witness_mem_of_val_eq i ⟨2, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow2
        else
          witness_mem_of_val_eq i ⟨3, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow3
    else
      if below2 : i.val < 6 then
        if below3 : i.val < 5 then
          witness_mem_of_val_eq i ⟨4, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow4
        else
          witness_mem_of_val_eq i ⟨5, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow5
      else
        if below3 : i.val < 7 then
          witness_mem_of_val_eq i ⟨6, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow6
        else
          witness_mem_of_val_eq i ⟨7, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow7
  else
    if below1 : i.val < 12 then
      if below2 : i.val < 10 then
        if below3 : i.val < 9 then
          witness_mem_of_val_eq i ⟨8, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow8
        else
          witness_mem_of_val_eq i ⟨9, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow9
      else
        if below3 : i.val < 11 then
          witness_mem_of_val_eq i ⟨10, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow10
        else
          witness_mem_of_val_eq i ⟨11, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow11
    else
      if below2 : i.val < 14 then
        if below3 : i.val < 13 then
          witness_mem_of_val_eq i ⟨12, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow12
        else
          witness_mem_of_val_eq i ⟨13, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow13
      else
        if below3 : i.val < 15 then
          witness_mem_of_val_eq i ⟨14, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow14
        else
          witness_mem_of_val_eq i ⟨15, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow15

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_16 (i : Fin 1448) (lower : 16 ≤ i.val)
    (upper : i.val < 32) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 24 then
    if below1 : i.val < 20 then
      if below2 : i.val < 18 then
        if below3 : i.val < 17 then
          witness_mem_of_val_eq i ⟨16, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow16
        else
          witness_mem_of_val_eq i ⟨17, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow17
      else
        if below3 : i.val < 19 then
          witness_mem_of_val_eq i ⟨18, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow18
        else
          witness_mem_of_val_eq i ⟨19, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow19
    else
      if below2 : i.val < 22 then
        if below3 : i.val < 21 then
          witness_mem_of_val_eq i ⟨20, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow20
        else
          witness_mem_of_val_eq i ⟨21, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow21
      else
        if below3 : i.val < 23 then
          witness_mem_of_val_eq i ⟨22, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow22
        else
          witness_mem_of_val_eq i ⟨23, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow23
  else
    if below1 : i.val < 28 then
      if below2 : i.val < 26 then
        if below3 : i.val < 25 then
          witness_mem_of_val_eq i ⟨24, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow24
        else
          witness_mem_of_val_eq i ⟨25, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow25
      else
        if below3 : i.val < 27 then
          witness_mem_of_val_eq i ⟨26, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow26
        else
          witness_mem_of_val_eq i ⟨27, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow27
    else
      if below2 : i.val < 30 then
        if below3 : i.val < 29 then
          witness_mem_of_val_eq i ⟨28, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow28
        else
          witness_mem_of_val_eq i ⟨29, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow29
      else
        if below3 : i.val < 31 then
          witness_mem_of_val_eq i ⟨30, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow30
        else
          witness_mem_of_val_eq i ⟨31, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow31

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_32 (i : Fin 1448) (lower : 32 ≤ i.val)
    (upper : i.val < 48) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 40 then
    if below1 : i.val < 36 then
      if below2 : i.val < 34 then
        if below3 : i.val < 33 then
          witness_mem_of_val_eq i ⟨32, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow32
        else
          witness_mem_of_val_eq i ⟨33, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow33
      else
        if below3 : i.val < 35 then
          witness_mem_of_val_eq i ⟨34, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow34
        else
          witness_mem_of_val_eq i ⟨35, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow35
    else
      if below2 : i.val < 38 then
        if below3 : i.val < 37 then
          witness_mem_of_val_eq i ⟨36, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow36
        else
          witness_mem_of_val_eq i ⟨37, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow37
      else
        if below3 : i.val < 39 then
          witness_mem_of_val_eq i ⟨38, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow38
        else
          witness_mem_of_val_eq i ⟨39, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow39
  else
    if below1 : i.val < 44 then
      if below2 : i.val < 42 then
        if below3 : i.val < 41 then
          witness_mem_of_val_eq i ⟨40, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow40
        else
          witness_mem_of_val_eq i ⟨41, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow41
      else
        if below3 : i.val < 43 then
          witness_mem_of_val_eq i ⟨42, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow42
        else
          witness_mem_of_val_eq i ⟨43, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow43
    else
      if below2 : i.val < 46 then
        if below3 : i.val < 45 then
          witness_mem_of_val_eq i ⟨44, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow44
        else
          witness_mem_of_val_eq i ⟨45, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow45
      else
        if below3 : i.val < 47 then
          witness_mem_of_val_eq i ⟨46, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow46
        else
          witness_mem_of_val_eq i ⟨47, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow47

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_48 (i : Fin 1448) (lower : 48 ≤ i.val)
    (upper : i.val < 64) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 56 then
    if below1 : i.val < 52 then
      if below2 : i.val < 50 then
        if below3 : i.val < 49 then
          witness_mem_of_val_eq i ⟨48, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow48
        else
          witness_mem_of_val_eq i ⟨49, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow49
      else
        if below3 : i.val < 51 then
          witness_mem_of_val_eq i ⟨50, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow50
        else
          witness_mem_of_val_eq i ⟨51, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow51
    else
      if below2 : i.val < 54 then
        if below3 : i.val < 53 then
          witness_mem_of_val_eq i ⟨52, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow52
        else
          witness_mem_of_val_eq i ⟨53, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow53
      else
        if below3 : i.val < 55 then
          witness_mem_of_val_eq i ⟨54, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow54
        else
          witness_mem_of_val_eq i ⟨55, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow55
  else
    if below1 : i.val < 60 then
      if below2 : i.val < 58 then
        if below3 : i.val < 57 then
          witness_mem_of_val_eq i ⟨56, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow56
        else
          witness_mem_of_val_eq i ⟨57, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow57
      else
        if below3 : i.val < 59 then
          witness_mem_of_val_eq i ⟨58, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow58
        else
          witness_mem_of_val_eq i ⟨59, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow59
    else
      if below2 : i.val < 62 then
        if below3 : i.val < 61 then
          witness_mem_of_val_eq i ⟨60, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow60
        else
          witness_mem_of_val_eq i ⟨61, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow61
      else
        if below3 : i.val < 63 then
          witness_mem_of_val_eq i ⟨62, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow62
        else
          witness_mem_of_val_eq i ⟨63, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow63

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_64 (i : Fin 1448) (lower : 64 ≤ i.val)
    (upper : i.val < 80) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 72 then
    if below1 : i.val < 68 then
      if below2 : i.val < 66 then
        if below3 : i.val < 65 then
          witness_mem_of_val_eq i ⟨64, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow64
        else
          witness_mem_of_val_eq i ⟨65, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow65
      else
        if below3 : i.val < 67 then
          witness_mem_of_val_eq i ⟨66, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow66
        else
          witness_mem_of_val_eq i ⟨67, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow67
    else
      if below2 : i.val < 70 then
        if below3 : i.val < 69 then
          witness_mem_of_val_eq i ⟨68, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow68
        else
          witness_mem_of_val_eq i ⟨69, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow69
      else
        if below3 : i.val < 71 then
          witness_mem_of_val_eq i ⟨70, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow70
        else
          witness_mem_of_val_eq i ⟨71, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow71
  else
    if below1 : i.val < 76 then
      if below2 : i.val < 74 then
        if below3 : i.val < 73 then
          witness_mem_of_val_eq i ⟨72, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow72
        else
          witness_mem_of_val_eq i ⟨73, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow73
      else
        if below3 : i.val < 75 then
          witness_mem_of_val_eq i ⟨74, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow74
        else
          witness_mem_of_val_eq i ⟨75, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow75
    else
      if below2 : i.val < 78 then
        if below3 : i.val < 77 then
          witness_mem_of_val_eq i ⟨76, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow76
        else
          witness_mem_of_val_eq i ⟨77, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow77
      else
        if below3 : i.val < 79 then
          witness_mem_of_val_eq i ⟨78, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow78
        else
          witness_mem_of_val_eq i ⟨79, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow79

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_80 (i : Fin 1448) (lower : 80 ≤ i.val)
    (upper : i.val < 96) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 88 then
    if below1 : i.val < 84 then
      if below2 : i.val < 82 then
        if below3 : i.val < 81 then
          witness_mem_of_val_eq i ⟨80, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow80
        else
          witness_mem_of_val_eq i ⟨81, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow81
      else
        if below3 : i.val < 83 then
          witness_mem_of_val_eq i ⟨82, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow82
        else
          witness_mem_of_val_eq i ⟨83, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow83
    else
      if below2 : i.val < 86 then
        if below3 : i.val < 85 then
          witness_mem_of_val_eq i ⟨84, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow84
        else
          witness_mem_of_val_eq i ⟨85, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow85
      else
        if below3 : i.val < 87 then
          witness_mem_of_val_eq i ⟨86, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow86
        else
          witness_mem_of_val_eq i ⟨87, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow87
  else
    if below1 : i.val < 92 then
      if below2 : i.val < 90 then
        if below3 : i.val < 89 then
          witness_mem_of_val_eq i ⟨88, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow88
        else
          witness_mem_of_val_eq i ⟨89, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow89
      else
        if below3 : i.val < 91 then
          witness_mem_of_val_eq i ⟨90, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow90
        else
          witness_mem_of_val_eq i ⟨91, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow91
    else
      if below2 : i.val < 94 then
        if below3 : i.val < 93 then
          witness_mem_of_val_eq i ⟨92, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow92
        else
          witness_mem_of_val_eq i ⟨93, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow93
      else
        if below3 : i.val < 95 then
          witness_mem_of_val_eq i ⟨94, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow94
        else
          witness_mem_of_val_eq i ⟨95, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow95

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
