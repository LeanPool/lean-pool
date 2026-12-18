/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Induction
public import LeanPool.OrdinaryChowla.Minimax.Endpoint
public import LeanPool.OrdinaryChowla.Forbidden.Aligned
public import LeanPool.OrdinaryChowla.Lift.Lipschitz
public import LeanPool.OrdinaryChowla.Vertical.Reduction
public import LeanPool.OrdinaryChowla.Horizontal.Elimination
public import LeanPool.OrdinaryChowla.MarkedGraph.Native
public import LeanPool.OrdinaryChowla.Pair.Comparison
public import LeanPool.OrdinaryChowla.StepDrop.Native
public import LeanPool.OrdinaryChowla.PrimeTwist.SceneObstruction

/-! # The marked estimate for every native source -/

public section

namespace Chowla.Terminal
open MarkedGraph

/-- The terminal dimension induction applies simultaneously to every geometry
in the finite family defining a native source. -/
theorem terminal_estimate (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    Minimax.TerminalBound := by
  have hb : (1000000 : ℝ) ≤ 1000000 := le_rfl
  have hd : AllDescent 1000000 := by
    refine all_descent hGRH hb ?_
    intro a B C j _ _ _
    exact {
      detector := native_detector
      vertical := Vertical.reduction
      pair := fun s => by
        obtain ⟨c, hc, h⟩ := StepDrop.criterion.{0} s
        exact Pair.comparison hc h
      scalar := fun d => Lift.Poly.lipschitz.{0} hGRH (d + 1) 1
      alignment := Forbidden.aligned
      projection := fun s d _ => PrimeTwist.Spectrum.projection hGRH hb s d
      elimination := fun s d _ => Horizontal.elimination a 1000000 B C j s d
    }
  exact fun _ _ _ _ _ hn => hd.marked hb hn

end Chowla.Terminal
