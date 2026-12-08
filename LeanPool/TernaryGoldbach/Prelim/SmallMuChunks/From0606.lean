/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuWalk

/-!
# Kernel replay of a segment of the Möbius-sum certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem w606 : walk 14009278851011 1211814 368307 368381 4779726905806455 4779778760169570 2000 =
  some (368922, 368978, 4780233998757947, 4780270996683914) := by
  decide +kernel

theorem c606 : Small.chkStep 14009278851011 1000000000000 1 (1211814 + 2000 + 1) = true := by
  decide +kernel

theorem w607 : walk 14010925192596 1213814 368922 368978 4780233998757947 4780270996683914 2000 =
  some (369506, 369615, 4780714729861605, 4780795358663976) := by
  decide +kernel

theorem c607 : Small.chkStep 14010925192596 1000000000000 1 (1213814 + 2000 + 1) = true := by
  decide +kernel

theorem w608 : walk 14012568828194 1215814 369506 369615 4780714729861605 4780795358663976 2000 =
  some (370111, 370224, 4781211936744556, 4781295838990213) := by
  decide +kernel

theorem c608 : Small.chkStep 14012568828194 1000000000000 1 (1215814 + 2000 + 1) = true := by
  decide +kernel

theorem w609 : walk 14014209766686 1217814 370111 370224 4781211936744556 4781295838990213 2000 =
  some (370723, 370833, 4781714072375094, 4781795496064439) := by
  decide +kernel

theorem c609 : Small.chkStep 14014209766686 1000000000000 1 (1217814 + 2000 + 1) = true := by
  decide +kernel

theorem w610 : walk 14015848016910 1219814 370723 370833 4781714072375094 4781795496064439 2000 =
  some (371337, 371438, 4782217007691487, 4782291070268733) := by
  decide +kernel

theorem c610 : Small.chkStep 14015848016910 1000000000000 1 (1219814 + 2000 + 1) = true := by
  decide +kernel

theorem w611 : walk 14017483587660 1221814 371337 371438 4782217007691487 4782291070268733 2000 =
  some (371966, 372020, 4782731400151194, 4782767014882387) := by
  decide +kernel

theorem c611 : Small.chkStep 14017483587660 1000000000000 1 (1221814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
