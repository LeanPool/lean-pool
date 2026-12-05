/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Cohomology.Trace
public import LeanPool.ExoticFourSphere.Yamabe.Cohomology.TraceConstruction

/-!
# Alexander–Spanier trace, Poincaré duality and Gysin
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
variable {d : ℤ} (t : TraceAtlas d X)

theorem tr_d {a : cochainComplex X} (ha : IsCompact (supp a)) : t.trace
    ((cochainComplex X).d a) = 0 :=
  t.tr_spec.coboundary ha

theorem tr_p (a : cochainComplex X) : t.trace ((cochainComplex X).p d a) = t.trace a :=
  t.tr_spec.homogeneous a

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

end

end ExoticFourSphere
