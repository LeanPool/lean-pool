/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Shuttle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Jet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.Grid

/-!
# Unary horizontals as threads
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

/-- The weft on the unary object `W.unary t c` whose packets are the specialized jets of `E`. -/
def jetWeft {W : Coh} [W.Coords] {Ps : GoodSet} (s : CombStage W Ps)
    (E : Curve) (t c : ℝ) : Weft s E.dyadic where
  obj := W.unary t c
  pkt g x := s.sp (W.unary t c) (W.jet E t c g x)

/-- Ordinary (horizontal-horizontal) directness. -/
class JetAxesThm : Prop where
  axes {W : Coh} [W.Coords] [W.TorComplete] {Ps : GoodSet}
    (s : CombStage W Ps) (E : Curve) (good : ∀ p ∈ Ps, E.Good p)
    {a c : ℝ} (ra : RatReal a) (ha : 0 < a) (rc : RatReal c) (hc : 0 < c) :
    (jetWeft s E 0 a).Axes (jetWeft s E 0 c) a c

end OAI.NumberTheory.BSD.RADCOM.Cones
