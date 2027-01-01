/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.PentContracts
public import LeanPool.Kepler.Text.Local.PentHexDirect.HexContract
public import LeanPool.Kepler.Text.Local.PentHexDirect.TrigHelpers

/-!
# Root

Kepler.Text.Local.PentHexDirect

  Production Umbrella Module for the Complete 5-gon & 6-gon `JEJTVGB` Suite (`B4b-Phase2`):
  - `JEJTVGB_std5_concl_proved`      (`V.ncard = 5`, `dTame 5 = 0.4819`)
  - `JEJTVGB_pent_diag_concl_proved` (`V.ncard = 5`, non-edges `≥ √8`, `0.616 ≤ tauFun`)
  - `JEJTVGB_pent_pro_concl_proved`  (`V.ncard = 5`, prolonged edge `∈ [2*h0, √8]`, `0.616 ≤
  tauFun`)
  - `JEJTVGB_std6_concl_proved`      (`V.ncard = 6`, `dTame 6 = 0.712`)
  - `TrigHelpers`                    (14 standalone utility lemmas for Grand Retirement of 84 legacy
  `Local*` files)

  Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`),
  zero `sorryAx`, zero `native_decide`, zero direct imports of `LocalAuto2..38`, `LocalConcl`,
  `ScsV39`.
-/

@[expose] public section
