/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs
public import LeanPool.SunFourSquareCubic.A273568Field29

/-! # Rotation certificate entries -/

@[expose] public section

namespace Sun273568.Triples

open Sun273568.Field

/-- Rotation entry 10400 in the three-prime certificates modulo 29. -/
noncomputable def o29x10400 : Panels.Entry := ⟨((-305,-298,86),(310,-289,98),(10,-130,-415)),4,5,23⟩
/-- Rotation entry 10401 in the three-prime certificates modulo 29. -/
noncomputable def o29x10401 : Panels.Entry := ⟨((175,-398,14),(-190,-70,385),(350,161,202)),2,6,6⟩
/-- Rotation entry 10402 in the three-prime certificates modulo 29. -/
noncomputable def o29x10402 : Panels.Entry := ⟨((257,130,-326),(-26,410,143),(-350,65,-250)),4,3,14⟩

end Sun273568.Triples
