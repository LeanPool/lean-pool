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

theorem w324 : walk 13384442986738 647814 196959 196873 4589455582856231 4589340176596024 2000 =
  some (197582, 197469, 4590415828897843, 4590258744867588) := by
  decide +kernel

theorem c324 : Small.chkStep 13384442986738 1000000000000 1 (647814 + 2000 + 1) = true := by
  decide +kernel

theorem w325 : walk 13387516059076 649814 197582 197469 4590415828897843 4590258744867588 2000 =
  some (198217, 198050, 4591391542100457, 4591151459298192) := by
  decide +kernel

theorem c325 : Small.chkStep 13387516059076 1000000000000 1 (649814 + 2000 + 1) = true := by
  decide +kernel

theorem w326 : walk 13390579716566 651814 198217 198050 4591391542100457 4591151459298192 2000 =
  some (198816, 198668, 4592309136466213, 4592098106393828) := by
  decide +kernel

theorem c326 : Small.chkStep 13390579716566 1000000000000 1 (651814 + 2000 + 1) = true := by
  decide +kernel

theorem w327 : walk 13393634016719 653814 198816 198668 4592309136466213 4592098106393828 2000 =
  some (199420, 199280, 4593231531798767, 4593032728497597) := by
  decide +kernel

theorem c327 : Small.chkStep 13393634016719 1000000000000 1 (653814 + 2000 + 1) = true := by
  decide +kernel

theorem w328 : walk 13396679016522 655814 199420 199280 4593231531798767 4593032728497597 2000 =
  some (200036, 199877, 4594169395891830, 4593941659232738) := by
  decide +kernel

theorem c328 : Small.chkStep 13396679016522 1000000000000 1 (655814 + 2000 + 1) = true := by
  decide +kernel

theorem w329 : walk 13399714772441 657814 200036 199877 4594169395891830 4593941659232738 2000 =
  some (200650, 200481, 4595101394996750, 4594858436477341) := by
  decide +kernel

theorem c329 : Small.chkStep 13399714772441 1000000000000 1 (657814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
