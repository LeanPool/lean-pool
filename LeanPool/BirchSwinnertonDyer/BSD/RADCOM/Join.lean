/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ShortBridge
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Build.Assembly
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Build.Motor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Build.Price
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Build.Vertical
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Cross.Proof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Support.Service
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Triple.Wall
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.StageProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.CollisionLoss
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.InputProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Phase
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.AmplifyBuild
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Combine
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.ExecuteBuild
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.InstallBuild
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.LiftBuild
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.SpineBuild
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.UpgradeBuild
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Numeric
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Stage
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Wiring
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.RichProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Spine
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Spine.Consequences
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.CheapProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Coset.Provide
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Finish
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Upgrade
import LeanPool.BirchSwinnertonDyer.EllipticRank

/-!
# Assembly of the main statements
-/

namespace OAI.NumberTheory.BSD.RADCOM

public theorem Assembled.lowerShort : LowerShort :=
  Spine.lowerShort

public theorem Assembled.lower : BSD.Lower :=
  lower_of_short EllipticRank.upper Assembled.lowerShort

public theorem Assembled.mainStatement : BSD.MainStatement :=
  BSD.of_bounds EllipticRank.upper Assembled.lower

end OAI.NumberTheory.BSD.RADCOM
