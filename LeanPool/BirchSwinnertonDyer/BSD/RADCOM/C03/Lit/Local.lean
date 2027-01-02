/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Mold
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Zone

/-! # Local matrix domain over full ground -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mold.Mat
open Budget

variable {X Y : Mold} {r : RP}

/-- Local matrix at zone S, fee c. -/
structure Local (S : Zone r) (c : ℝ) (A : X.Mat Y) : Prop extends A.Good ⊤ where
  low : ∀ v ∈ S, Low v c (entries A)

/-- A global matrix realizing a local matrix at fee c through duration h. -/
structure Models (S : Zone r) (h c : ℝ) (A B : X.Mat Y) : Prop where
  gl : B.Global ⊤
  loc : B.Local (⊤ : Zone r) c
  err : ∀ v ∈ S, Low v (c-h) (entries (A-B))

/-- A chosen matrix family modeling `A` on the zone `S` with parameters `h`, `c`. -/
def model (S : Zone r) (h c : ℝ) (A : X.Mat Y) : X.Mat Y :=
  Classical.epsilon (Models S h c A)

end OAI.NumberTheory.BSD.RADCOM.Mold.Mat
