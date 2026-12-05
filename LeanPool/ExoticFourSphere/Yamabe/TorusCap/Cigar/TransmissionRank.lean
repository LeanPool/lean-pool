/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Domain
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace OAI

/-!
Support Sobolev spaces on the cigar, modeled on ℂ × ℝ × ℝ.
-/

namespace Yamabe.TorusCap.Cigar

public instance : Sobolev.DimensionLEFour.Rank ℂ 2 := ⟨Complex.finrank_real_complex⟩

end Yamabe.TorusCap.Cigar

end OAI
