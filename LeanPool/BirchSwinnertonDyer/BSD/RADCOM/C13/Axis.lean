/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Setup
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Vertical.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Coordinates
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Reference
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Primed
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.EnergySpec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Vertical background for one aligned axis
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13
open Translation

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
  {G : QGroup}
    (i : W.Strong D) [i.Coords] (Q : Tests T W.N)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy]
    (j : Fin n) (o : Renew.Output W D Ps G T)
    {d : ℕ} (v : PhaseV T W Ps G) (V : Vertical T D)
    (Q' : Tests T D.N) (s : PhaseV T D Ps G)

/-- We implicitly also require Core and Energy on the mixed system.
Here v lives in the system W from which we renew;
s is its image under i (only a portion of this property stated here).
We also have tests Q over W and their images Q'. -/
structure Axis : Prop extends Setup T D R where
  pos : 0 < d
  goodQ : Q.Good
  goodQ' : Q'.Good
  before : v.Primed (Y d) K R Q
  finalStage : s.Primed (Y d) K (R.push i) Q'
  phase {a : HMat ℕ} : a.DP (Y d) → s.phase a = (v.phase a).push i
  cal : M.Calibrated Q'.c
  renewal : M.Renewal i.toMap (·.Ready R) (·.Ready (R.push i)) j va o
  vertical : V.Valid i.toMap v o (Y d) va

end OAI.NumberTheory.BSD.RADCOM.C13
