/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Optimizer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Slope
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.LawTail

/-! # Tails of slope laws -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set Filter

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable {D E : Deg L ℝ} [MetricSpace L] [DistRank L] [IicComplete L]
variable {u v : L}

namespace FullOn
variable (h : D.FullOn u)
include h

theorem Ici (t) : D.slope.μ.real (Ici t) = len (D.hi t) :=
  tendsto_nhds_unique (D.slope.call_secant_left t)
    (by simp only [h.call]; exact h.H_secant_left t)

theorem Ioi (t) : D.slope.μ.real (Ioi t) = len (D.lo t) :=
  tendsto_nhds_unique (D.slope.call_secant_right t)
    (by simp only [h.call]; exact h.H_secant_right t)

theorem upper_iff_lo {t} : D.slope.Upper t ↔ D.lo t = ⊥ := by
  rw [SLaw.upper_iff, h.call, h.H_zero_iff]

theorem lower_iff_hi {t} : D.slope.Lower t ↔ D.hi t = u := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, h.H_eq_score_iff]

end FullOn

theorem Increment.tail {a b : ℝ} (i : D.Increment E a b)
    (h : D.FullOn u) (k : E.FullOn v) :
    (D.slope.shift a).TailLE E.slope ∧ E.slope.TailLE (D.slope.shift b) := by
  constructor
  · intro t; rw [SLaw.Ici_shift, h.Ici, k.Ici]
    exact len_mono (by simpa using (i.hi h.toGood k.toGood (t - a)).1)
  · intro t; rw [SLaw.Ici_shift, h.Ici, k.Ici]
    exact len_mono (by simpa using (i.hi h.toGood k.toGood (t - b)).2)

end OAI.NumberTheory.BSD.RADCOM.Deg
