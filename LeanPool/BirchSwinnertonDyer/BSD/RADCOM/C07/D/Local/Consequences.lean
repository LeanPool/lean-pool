/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Phase
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Masks
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Rotation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Local
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.LocalProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Move

/-! # Consequences of `LocalTheory`, `MoveTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh} [W.Here] [V.Here] {P : GoodSet} {G : QGroup}

variable {F : PhaseRF W P G}

theorem Valid.local (hF : F.Valid)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) : F.Local p d :=
  LocalTheory.law hF hp hd

theorem Valid.mobile (hF : F.Valid) : F.Mobile :=
  MoveTheory.mobile hF

namespace Valid

theorem right (hF : F.Valid) {Y} (h : W.Neutral Y) (hy : 0 < W.r Y) :
    (F.right Y).Valid :=
  hF.mobile.right h hy

theorem push (hF : F.Valid) (f : W.Strong V) [f.Here] : (F.push f).Valid :=
  hF.mobile.push f

end Valid
end OAI.NumberTheory.BSD.RADCOM.PhaseRF
