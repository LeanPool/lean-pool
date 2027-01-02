/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Output
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.ShapeCap
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof

/-! # Standard point -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

variable {k : Kinds} (s : Shape k)

theorem critical_std : s.Critical ∅ s.std s.I :=
  critical_empty.mpr (Classical.epsilon_spec s.exists_point)

theorem point_std : s.Point s.std :=
  s.critical_std.point

theorem cost_std : s.std.cost = s.I :=
  (critical_empty.mp s.critical_std).2

theorem cap_std (A) : s.cap s.std A = 1 :=
  (s.critical_std.cap_eq A).symm.trans s.cap_empty_self

theorem std_zero : (0 : Shape k).std = ∅ :=
  face_zero_iff.mp (point_std _).face

end OAI.NumberTheory.BSD.RADCOM.C05.Shape
