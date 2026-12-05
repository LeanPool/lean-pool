/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.ExceptionalProfile
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.FormsBasic

/-!
# Toric Corner: Exceptional Pair
-/

namespace ExoticFourSphere

public noncomputable section

namespace Yamabe.Surgery.ToricCorner

open scoped Matrix

/-- Static product pin in unsheared exceptional sectors. -/
@[expose] def pairPinchedCollar (s : ℝ) (p : Vec) : MetricCoefficients :=
  MetricCoefficients.pack !![ExceptionalProfile.U s (p 0), 0; 0, ExceptionalProfile.U s (p 1)]
    (ExceptionalProfile.V s (p 0) + ExceptionalProfile.V s (p 1))

end Yamabe.Surgery.ToricCorner

end

end ExoticFourSphere
