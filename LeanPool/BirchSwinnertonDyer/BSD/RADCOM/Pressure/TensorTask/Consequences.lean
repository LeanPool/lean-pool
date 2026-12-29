/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.TiltDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.CapDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Reindex
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.TensorTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Tensor

/-! # Consequences of `TensorPressureTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet MeasureTheory

namespace Coh

variable {W : Coh} {S A B : W.C.Ob} {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

namespace Bundle
variable [W.Strict] [W.Metric] [W.TiltCompat] {X : W.G.Cut}

theorem P_full_mul (hS : W.Bundle S) (hA : W.Bundle A) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    W.PFormula S A (S * A) ((W.η.ob S).full * ·) p :=
  (TensorPressureTheory.full_mul hS hA).formula hp hle

theorem P_mul_full (hA : W.Bundle A) (hS : W.Bundle S) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    W.PFormula S A (A * S) (· * (W.η.ob S).full) p :=
  (TensorPressureTheory.mul_full hA hS).formula hp hle

theorem facts_full_mul (hS : W.Bundle S) (hA : W.Bundle A) (hx : X ≤ (W.η.ob A).full) :
    W.CylinderFacts S A (S * A) ((W.η.ob S).full * ·) X :=
  (TensorPressureTheory.full_mul hS hA).facts hx

theorem facts_mul_full (hA : W.Bundle A) (hS : W.Bundle S) (hx : X ≤ (W.η.ob A).full) :
    W.CylinderFacts S A (A * S) (· * (W.η.ob S).full) X :=
  (TensorPressureTheory.mul_full hA hS).facts hx

end Bundle
end Coh
end OAI.NumberTheory.BSD.RADCOM
