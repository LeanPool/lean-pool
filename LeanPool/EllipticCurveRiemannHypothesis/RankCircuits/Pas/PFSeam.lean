/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.PacketLane
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Seam
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Delta.Engrave
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # The port-end statement for a cabin -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas

variable {z : Archive} {s : Slot}

namespace Assembly.Cab

/-- For good short slots, some pool of primes satisfies the required engraved smallness bound after
moving and firing. -/
def PortEnd (F : Cab z) : Prop :=
  ∀ (s : Slot), s.Good gS → s.ell ≺ 1 →
  ∀ (q : HParam), NS q → ∃ S, Pas.Pool S ∧
  ∀ p : HPrime, p ∈ S →
  ∀ (e : ℕˢ), p.num * e ≼ₐ[Q 2000000] pencilWidth →
  1 ≼ₐ[Q 20000000] z.main.fare p e →
  ∀ (x : ℝˢ) (j : ℤˢ), x ≼ hsqrt s.a →
  (p.nat : ℤˢ) ∣ j →
  (j / shearBase - x) ≺ hsqrt s.a →
  (z.main.engrave s p e (F.move s x q)).nd
    (z.main.engrave s p e (F.torch.gun s (iconst _ j) • F.lamp s q)) ≺ 1

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
