/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Cycle.Replay000
public import LeanPool.Collatz.Certificate.Cycle.Replay001
public import LeanPool.Collatz.Certificate.Cycle.Replay002
public import LeanPool.Collatz.Certificate.Cycle.Replay003
public import LeanPool.Collatz.Certificate.Cycle.Replay004
public import LeanPool.Collatz.Certificate.Cycle.Replay005
public import LeanPool.Collatz.Certificate.Cycle.Replay006
public import LeanPool.Collatz.Certificate.Cycle.Replay007
public import LeanPool.Collatz.Certificate.Cycle.Replay008
public import LeanPool.Collatz.Certificate.Cycle.Replay009
public import LeanPool.Collatz.Certificate.Cycle.Replay010
public import LeanPool.Collatz.Certificate.Cycle.Replay011
public import LeanPool.Collatz.Certificate.Cycle.Replay012
public import LeanPool.Collatz.Certificate.Cycle.Replay013
public import LeanPool.Collatz.Certificate.Cycle.Replay014
public import LeanPool.Collatz.Certificate.Cycle.Replay015
public import LeanPool.Collatz.Certificate.Cycle.Replay016
public import LeanPool.Collatz.Certificate.Cycle.Replay017
public import LeanPool.Collatz.Certificate.Cycle.Replay018
public import LeanPool.Collatz.Certificate.Cycle.Replay019
public import LeanPool.Collatz.Certificate.Cycle.Replay020
public import LeanPool.Collatz.Certificate.Cycle.Replay021
public import LeanPool.Collatz.Certificate.Cycle.Replay022
public import LeanPool.Collatz.Certificate.Cycle.Replay023
public import LeanPool.Collatz.Certificate.Cycle.Replay024
public import LeanPool.Collatz.Certificate.Cycle.Replay025
public import LeanPool.Collatz.Certificate.Cycle.Replay026
public import LeanPool.Collatz.Certificate.Cycle.Replay027
public import LeanPool.Collatz.Certificate.Cycle.Replay028
public import LeanPool.Collatz.Certificate.Cycle.Replay029
public import LeanPool.Collatz.Certificate.Cycle.Replay030
public import LeanPool.Collatz.Certificate.Cycle.Replay031

/-! # Join all finite intervals -/

public section

namespace Collatz.Certificate

private theorem range_0_12000 : kallFrom (cycCheck2 7281311744) 0 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_0_6000 cycle_6000_12000

private theorem range_12000_24000 : kallFrom (cycCheck2 7281311744) 12000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_12000_18000 cycle_18000_24000

private theorem range_0_24000 : kallFrom (cycCheck2 7281311744) 0 24000 = true :=
  kallFrom_append (l1 := 12000) (l2 := 12000) range_0_12000 range_12000_24000

private theorem range_24000_36000 : kallFrom (cycCheck2 7281311744) 24000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_24000_30000 cycle_30000_36000

private theorem range_36000_48000 : kallFrom (cycCheck2 7281311744) 36000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_36000_42000 cycle_42000_48000

private theorem range_24000_48000 : kallFrom (cycCheck2 7281311744) 24000 24000 = true :=
  kallFrom_append (l1 := 12000) (l2 := 12000) range_24000_36000 range_36000_48000

private theorem range_0_48000 : kallFrom (cycCheck2 7281311744) 0 48000 = true :=
  kallFrom_append (l1 := 24000) (l2 := 24000) range_0_24000 range_24000_48000

private theorem range_48000_60000 : kallFrom (cycCheck2 7281311744) 48000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_48000_54000 cycle_54000_60000

private theorem range_60000_72000 : kallFrom (cycCheck2 7281311744) 60000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_60000_66000 cycle_66000_72000

private theorem range_48000_72000 : kallFrom (cycCheck2 7281311744) 48000 24000 = true :=
  kallFrom_append (l1 := 12000) (l2 := 12000) range_48000_60000 range_60000_72000

private theorem range_72000_84000 : kallFrom (cycCheck2 7281311744) 72000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_72000_78000 cycle_78000_84000

private theorem range_84000_96000 : kallFrom (cycCheck2 7281311744) 84000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_84000_90000 cycle_90000_96000

private theorem range_72000_96000 : kallFrom (cycCheck2 7281311744) 72000 24000 = true :=
  kallFrom_append (l1 := 12000) (l2 := 12000) range_72000_84000 range_84000_96000

private theorem range_48000_96000 : kallFrom (cycCheck2 7281311744) 48000 48000 = true :=
  kallFrom_append (l1 := 24000) (l2 := 24000) range_48000_72000 range_72000_96000

private theorem range_0_96000 : kallFrom (cycCheck2 7281311744) 0 96000 = true :=
  kallFrom_append (l1 := 48000) (l2 := 48000) range_0_48000 range_48000_96000

private theorem range_96000_108000 : kallFrom (cycCheck2 7281311744) 96000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_96000_102000 cycle_102000_108000

private theorem range_108000_120000 : kallFrom (cycCheck2 7281311744) 108000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_108000_114000 cycle_114000_120000

private theorem range_96000_120000 : kallFrom (cycCheck2 7281311744) 96000 24000 = true :=
  kallFrom_append (l1 := 12000) (l2 := 12000) range_96000_108000 range_108000_120000

private theorem range_120000_132000 : kallFrom (cycCheck2 7281311744) 120000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_120000_126000 cycle_126000_132000

private theorem range_132000_144000 : kallFrom (cycCheck2 7281311744) 132000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_132000_138000 cycle_138000_144000

private theorem range_120000_144000 : kallFrom (cycCheck2 7281311744) 120000 24000 = true :=
  kallFrom_append (l1 := 12000) (l2 := 12000) range_120000_132000 range_132000_144000

private theorem range_96000_144000 : kallFrom (cycCheck2 7281311744) 96000 48000 = true :=
  kallFrom_append (l1 := 24000) (l2 := 24000) range_96000_120000 range_120000_144000

private theorem range_144000_156000 : kallFrom (cycCheck2 7281311744) 144000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_144000_150000 cycle_150000_156000

private theorem range_156000_168000 : kallFrom (cycCheck2 7281311744) 156000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_156000_162000 cycle_162000_168000

private theorem range_144000_168000 : kallFrom (cycCheck2 7281311744) 144000 24000 = true :=
  kallFrom_append (l1 := 12000) (l2 := 12000) range_144000_156000 range_156000_168000

private theorem range_168000_180000 : kallFrom (cycCheck2 7281311744) 168000 12000 = true :=
  kallFrom_append (l1 := 6000) (l2 := 6000) cycle_168000_174000 cycle_174000_180000

private theorem range_180000_190537 : kallFrom (cycCheck2 7281311744) 180000 10537 = true :=
  kallFrom_append (l1 := 6000) (l2 := 4537) cycle_180000_186000 cycle_186000_190537

private theorem range_168000_190537 : kallFrom (cycCheck2 7281311744) 168000 22537 = true :=
  kallFrom_append (l1 := 12000) (l2 := 10537) range_168000_180000 range_180000_190537

private theorem range_144000_190537 : kallFrom (cycCheck2 7281311744) 144000 46537 = true :=
  kallFrom_append (l1 := 24000) (l2 := 22537) range_144000_168000 range_168000_190537

private theorem range_96000_190537 : kallFrom (cycCheck2 7281311744) 96000 94537 = true :=
  kallFrom_append (l1 := 48000) (l2 := 46537) range_96000_144000 range_144000_190537

private theorem range_0_190537 : kallFrom (cycCheck2 7281311744) 0 190537 = true :=
  kallFrom_append (l1 := 96000) (l2 := 94537) range_0_96000 range_96000_190537

theorem cycleReplay : kallFrom (cycCheck2 7281311744) 0 190537 = true := range_0_190537

end Collatz.Certificate
