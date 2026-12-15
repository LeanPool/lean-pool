/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SobolevEmbedding

/-!
# Bundle: Sobolev Sections
-/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.Manifolds.Bundle
open Yamabe.Sobolev

sobDomain X

variable [CompactSpace X] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : VectorBundle X E} {W : VectorBundle X F}

/-- Abbreviation for `sobolevSumEquivOf (fun _ => sob_sum_iff hV hW)`. -/
abbrev sobolevSumEquiv (hV : V.Regular ⊤) (hW : W.Regular ⊤) (m : ℕ) [HighOrder m] :
    (V.SobolevSections m × W.SobolevSections m) ≃L[ℝ] (V.sum W).SobolevSections m :=
  sobolevSumEquivOf (fun _ => sob_sum_iff hV hW)

theorem sobolevSumEquiv_apply (hV : V.Regular ⊤) (hW : W.Regular ⊤) (m : ℕ) [HighOrder m]
    (u : V.SobolevSections m × W.SobolevSections m) (x : X) :
    sobolevSumEquiv hV hW m u x = (u.1 x, u.2 x) := rfl

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
