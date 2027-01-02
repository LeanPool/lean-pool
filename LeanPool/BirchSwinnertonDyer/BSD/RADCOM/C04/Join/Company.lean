/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Productive
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Place
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.MapsHN
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Fields
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Rules
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Price
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Params
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Link
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Refraction
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Fields.Consequences

/-! # Engines and carts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open Filter OAI.NumberTheory.HeckeWeil AR G

/-- A number field together with a stage for its tape weight. -/
structure Engine where
  /-- The underlying number field. -/
  field : NF
  /-- The stage for the tape weight of the field. -/
  stage : Stage (Tape.weight field)

/-- The same separator threshold `D₀` for all engines we use. -/
structure Engine.Ok (s : Engine) (D₀ : ℕ → ℕ) : Prop where
  field : Tape.FieldOK s.field
  refined : s.stage.Refined
  productive : C02.Productive s.field (fun v x => ‖v.2 x‖) (fun _ => True) D₀ s.stage
  book : s.stage.Paged

/-- First system, with an engine over the same field. -/
structure Cart where
  /-- The underlying first system. -/
  T : First
  /-- The engine stage at the weight of the first system. -/
  stage : Stage (Tape.weight T.big)

/-- The engine formed from the big field and stage of a cart. -/
abbrev Cart.engine (c : Cart) : Engine := ⟨c.T.big, c.stage⟩

/-- Tapes admit lifts into engine arithmetic, at total rank one. -/
def Cart.Joint (c : Cart) (w : ℝ) : Prop :=
  ∀ d, total (c.T.arith d w).L = 1 →
    ∃ (r : c.stage.F) (G : (c.T.arith d w).X → (c.stage.arch r).X),
      Find.IsLink _ _ G ∧ (c.T.arith d w).MapsHN (c.stage.arch r) G

/-- The cart is valid, priced by `C` and joint, with the prescribed weight plan and torsion field.
-/
structure Cart.Ready (c : Cart) (C : ℝ) (E : Curve) (g R W n : ℕ) : Prop where
  valid : c.T.Valid
  price : c.T.Price C
  joint : c.Joint W
  copies : ∃ copies : ℕ, 0 < copies ∧ ∀ i,
    c.T.M.val i = (Tape.n i * R)^g * W * Module.finrank ℚ c.T.K * copies
  field : c.T.K = E.packetField (Find.torStage g n)

/-- Uniform price and threshold; simultaneous engines. -/
class Company : Prop where
  group :
    ∃ (C : ℝ) (D₀ : ℕ → ℕ), 0 < C ∧
    ∀ (s : Finset Curve), s.Nonempty → ∀ (g R W : ℕ), 0 < R → 0 < W →
      ∃ e : ℕ → Engine, (∀ n, (e n).Ok D₀) ∧
        Tendsto (fun n => (e n).field) atTop atTop ∧
        ∀ E ∈ s, ∃ c : ℕ → Cart, (fun n => (c n).engine) = e ∧
          ∀ n, (c n).Ready C E g R W n

end OAI.NumberTheory.BSD.RADCOM.C04.Join
