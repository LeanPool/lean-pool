/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Letters
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Press.Mirror
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Market

/-! # Stock alphabet of an input -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

/-- The internal form of the letters alphabet of the frame of `z`. -/
@[internal] def abc (z : Input) : AlphabetH := ★[F := z.f](letters F)

variable {z : Input}

/-- The internal form of the shape of a tag. -/
@[internal] def rawShape (k : Tag (abc z)) : z.shapes := ★(k.a)
/-- The internal form of the seeded bed of the tag `k` with offset `d`. -/
@[internal] def raw (k : Tag (abc z)) (d : ℝˢ) : Bed z := ★(seed k d)

/-- The internal form of the shape of a target. -/
@[internal] def targetShape (a : Target (abc z)) : z.shapes := ★(a.a)

/-- The internal form of `SensorOk s`. -/
@[internal] def Safe {a : Target (abc z)} (s : Sensor a) := ★(SensorOk s)

/-- Engine budget: active shapes, mirror (hence usable source), sensor validity. -/
abbrev stock (z : Input) : Budget z.G (abc z) where
  source k := z.Active (rawShape k) ∧ ∀ ω d, z.G.Mod d → (raw k d).Mirror ω
  sense {a} s := z.Active (targetShape a) ∧ Safe s
  pool _ _ := ⊤
  closed _ _ _ := trivial

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

/-- The internal form of the port target of the register `a`. -/
@[internal] def socket (a : z.Reg) : Target (abc z) :=
  ★[F := z.f, a := a.val](port F a)

/-- The internal form of the eye sensor at the port of `a`. -/
@[internal] def seeAll (a : z.Reg) : Sensor (socket a) :=
  ★[F := z.f, a := a.val](eye F a)

/-- The internal form of the wire map `route F f` induced by the map `f`. -/
@[internal] def patch {a b : z.Reg} (f : z.Map a b) : WireMap (socket a) (socket b) :=
  ★[F := z.f, a := a.val, b := b.val](route F (show a.Hom b from f))

attribute [local implicit_reducible] Input.eval socket patch in
/-- Wire operations in alphabet. -/
abbrev layout (z : Input) : Layout (stock z) z.sig where
  port := socket
  eye := seeAll
  sense_eye a := by
    constructor
    · rw [show targetShape (socket a) = a.val from by standardize; rfl]
      exact a.property
    · standardize; exact ok_eye
  route := patch
  safe_route _ _ _ _ := trivial
  legal_port := by legal
  legal_eye := by legal
  legal_route := by legal
  route_id := by intros; standardize; rfl
  route_comp := by intros; standardize; rfl
  route_add := by intros; standardize; rfl
  route_faithful := by
    intro I _ w hw k v h
    obtain ⟨w,t,rfl⟩ := z.unpack hw
    change Coef k (socket (z.many (z.reg w t))) at v
    change ∀ i, (patch (z.eval (z.reg w t) i)).mapCoef v = 0 at h
    change v = (0 : Coef k (socket (z.many (z.reg w t))))
    std_named [B := (z.many (z.reg w t)).val, pack := z.packs (z.reg w t)] with h
    obtain ⟨_,rfl⟩ := pack
    simp only [Input.want_self] at h
    refine Prod.ext (LinearMap.ext fun u => funext fun i => ?_)
      (AddMonoidHom.ext fun u => funext fun j => funext fun i => ?_)
    · exact DFunLike.congr_fun (congrArg Prod.fst (h i)) u
    · exact congrFun (DFunLike.congr_fun (congrArg Prod.snd (h i)) u) j

end OAI.NumberTheory.EllipticRank.Forge
