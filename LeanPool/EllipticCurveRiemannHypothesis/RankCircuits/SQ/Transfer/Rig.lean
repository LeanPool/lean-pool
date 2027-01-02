/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.RadSize

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Pixel

/-! # Dimension divisibility for radius flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

open scoped HX.Sizes

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
include hs

open scoped Classical in
theorem on : (z.rad s).On s.a s.b :=
  (z.rad_sized hs.live).toOn

open scoped Classical in
theorem mod_dim (U : (z.X s).Sub) : k.f.Mod U.dim := by
  rtrop [z.dim_X hs.live,U.dim_le]

open scoped Classical in
theorem mod_hl (U : (z.X s).Sub) : k.f.Mod ((z.rad s).hl s U) :=
  hs.on.hl_mod (by trop) (hs.mod_dim U)

open scoped Classical in
theorem mod_hl' (U : (z.X s).Sub) : k.f.Mod ((z.rad s).hl' s U) :=
  hs.on.hl'_mod (by trop) (hs.mod_dim U)

open scoped Classical in
theorem top_hl : (z.rad s).hl s ⊤ =ₐ[z.u.v] s.nu := by
  simpa using (z.rad_sized hs.live).hl_top (g := z.u) (by trop)

open scoped Classical in
theorem low_upper {x} (hx : k.f.Mod x) (U) :
    k.f.Mod (max ((z.slot s x k.base).d U) (0 : ℝˢ)) := by
  trop [k.base_upper (x := x) (by trop) (by trop) U]

omit hs
variable (k)
open scoped Classical in
theorem rate :
    k.corr.c.val * k.B.mu =ₐ[z.G.v] k.W.v := by
  change ((z.G.res k.m)⁻¹).val * _ =ₐ[_] _
  rw [k.B_mu, span]
  xrtrop

open scoped Classical in
theorem rated (X : z.G.R) :
    (k.corr.c * X).val =ₐ[z.G.v] k.W.v * (X.val / k.B.mu) := by
  xrtrop only [rate k, k.B_mu]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
