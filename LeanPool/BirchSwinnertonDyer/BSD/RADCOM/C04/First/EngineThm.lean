/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Engine

/-! # The engine theorem -/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Engine

universe u v

/-- Maximal rank engine. -/
public class EngineThm : Prop where
  full {V : Type v} {Color : Type} [Fintype Color] [Nonempty Color]
    {L : Type u} [SemilatticeSup L] [OrderBot L]
    {pl : Places V Color}
    {ρ w : ℝ} {len : L → ℝ} {packet : Box → Color → L}
    (hw : Windows pl) (hp : Paid pl ρ w len packet) :
    Full ρ w len packet

end OAI.NumberTheory.BSD.RADCOM.C04.Engine
