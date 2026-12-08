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

theorem w318 : walk 13365803552387 635814 193253 193289 4583680862713499 4583756128630577 2000 =
  some (193849, 193906, 4584616787487075, 4584725001104361) := by
  decide +kernel

theorem c318 : Small.chkStep 13365803552387 1000000000000 1 (635814 + 2000 + 1) = true := by
  decide +kernel

theorem w319 : walk 13368934351810 637814 193849 193906 4584616787487075 4584725001104361 2000 =
  some (194505, 194468, 4585643689445994, 4585604755451884) := by
  decide +kernel

theorem c319 : Small.chkStep 13368934351810 1000000000000 1 (637814 + 2000 + 1) = true := by
  decide +kernel

theorem w320 : walk 13372055379913 639814 194505 194468 4585643689445994 4585604755451884 2000 =
  some (195117, 195072, 4586598738492489, 4586547290742112) := by
  decide +kernel

theorem c320 : Small.chkStep 13372055379913 1000000000000 1 (639814 + 2000 + 1) = true := by
  decide +kernel

theorem w321 : walk 13375166697498 641814 195117 195072 4586598738492489 4586547290742112 2000 =
  some (195755, 195650, 4587591263286706, 4587446441114882) := by
  decide +kernel

theorem c321 : Small.chkStep 13375166697498 1000000000000 1 (641814 + 2000 + 1) = true := by
  decide +kernel

theorem w322 : walk 13378268364803 643814 195755 195650 4587591263286706 4587446441114882 2000 =
  some (196366, 196254, 4588538778560607, 4588383174767904) := by
  decide +kernel

theorem c322 : Small.chkStep 13378268364803 1000000000000 1 (643814 + 2000 + 1) = true := by
  decide +kernel

theorem w323 : walk 13381360441507 645814 196366 196254 4588538778560607 4588383174767904 2000 =
  some (196959, 196873, 4589455582856231, 4589340176596024) := by
  decide +kernel

theorem c323 : Small.chkStep 13381360441507 1000000000000 1 (645814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
