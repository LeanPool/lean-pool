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

theorem w124 : walk 12428475923612 247814 75329 75321 4297311351776516 4297284215025160 2000 = some
  (75919, 75948, 4299682558983259, 4299804235066741) := by
  decide +kernel

theorem c124 : Small.chkStep 12428475923612 1000000000000 1 (247814 + 2000 + 1) = true := by
  decide +kernel

theorem w125 : walk 12436449970609 249814 75919 75948 4299682558983259 4299804235066741 2000 = some
  (76527, 76556, 4302106864817412, 4302228132537252) := by
  decide +kernel

theorem c125 : Small.chkStep 12436449970609 1000000000000 1 (249814 + 2000 + 1) = true := by
  decide +kernel

theorem w126 : walk 12444360934874 251814 76527 76556 4302106864817412 4302228132537252 2000 = some
  (77140, 77163, 4304531744174786, 4304628945427041) := by
  decide +kernel

theorem c126 : Small.chkStep 12444360934874 1000000000000 1 (251814 + 2000 + 1) = true := by
  decide +kernel

theorem w127 : walk 12452209806673 253814 77140 77163 4304531744174786 4304628945427041 2000 = some
  (77723, 77791, 4306819625101709, 4307093548448038) := by
  decide +kernel

theorem c127 : Small.chkStep 12452209806673 1000000000000 1 (253814 + 2000 + 1) = true := by
  decide +kernel

theorem w128 : walk 12459997553137 255814 77723 77791 4306819625101709 4307093548448038 2000 = some
  (78335, 78394, 4309202664132137, 4309441592773588) := by
  decide +kernel

theorem c128 : Small.chkStep 12459997553137 1000000000000 1 (255814 + 2000 + 1) = true := by
  decide +kernel

theorem w129 : walk 12467725118975 257814 78335 78394 4309202664132137 4309441592773588 2000 = some
  (78974, 78975, 4311671617868407, 4311686502677817) := by
  decide +kernel

theorem c129 : Small.chkStep 12467725118975 1000000000000 1 (257814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
