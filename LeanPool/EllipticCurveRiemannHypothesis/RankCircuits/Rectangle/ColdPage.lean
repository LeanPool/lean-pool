/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Symbols
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.DimPi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.Sized

/-! # The cold page of the rectangle argument -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
variable {plain : Bool}

/-- Evaluation on cold slots, branch action, restriction and radial
projection. Joint rank law for apart slots. -/
class ColdPage (z : Plates plain) : Prop where

  ev_self {s} : z.Live s → z.ev s s.mu = Hom.id (z.X s)

  ev_pi_dim_mass {x} {I : NSA.Obj.{0}} [z.G.Small I] {s : I → Slot} :
    z.Width x → Legal s → (∀ i, z.Live (s i)) → (∀ i j, i ≠ j → (s i).Apart (s j)) →
    (Hom.pi (fun i => z.ev (s i) x)).range.dim =
      z.unit * min (z.G.res x) (Scale.sum (fun i => z.G.res (s i).mu))

  br_one {s} : z.Live s → z.br s 1 = Hom.id _

  br_add {s A B} : z.Live s → z.CheapB A → z.CheapB B →
    z.br s (A + B) = z.br s A + z.br s B

  br_mul {s A B} : z.Live s → z.CheapB A → z.CheapB B →
    z.br s (A * B) = (z.br s A).comp (z.br s B)

  br_full {s A} : z.Live s → z.CheapB A → (∀ σ, z.Full (A σ)) →
    (z.br s A).Bijective

  ev_vx {s x y A} : z.Live s → z.Pass x y A →
    (z.ev s y).comp (z.vx x y A) = (z.ver s A).comp (z.ev s x)

  res_ev {s t x} : z.Live s → t ≤ s → z.Width x →
    (z.res s t).comp (z.ev s x) = z.ev t x

  res_br {s t A} : z.Live s → t ≤ s → z.CheapB A →
    (z.res s t).comp (z.br s A) = (z.br t A).comp (z.res s t)

  rad_on {s} : z.Live s → (z.rad s).On s.a s.b

  rad_rank_mass {s l r} :
    z.Live s → s.Cell l r → ((z.rad s).slice l r).rank = z.unit * z.G.res (s.muOn l r)

  res_rad {s t} : z.Live s → t ≤ s → ∀ a,
    (z.res s t).comp (z.rad s a) = (z.rad t a).comp (z.res s t)

  rad_br {s A} : z.Live s → z.CheapB A → ∀ a,
    (z.rad s a).comp (z.br s A) = (z.br s A).comp (z.rad s a)

namespace Plates
export ColdPage (ev_self ev_pi_dim_mass br_one br_add br_mul br_full ev_vx res_ev res_br rad_on
  rad_rank_mass res_rad rad_br)
end Plates

end OAI.NumberTheory.RankCircuits.Square
