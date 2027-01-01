/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Tow
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Stadium
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Fairway
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.BoxOffice
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Eng.Contract
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Eng.Transport
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Endgame.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Invitations, taps and prizes for clutches -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

namespace Cab
open ScaleSeq St Filter SQ Eng Collision

variable {F : Cab z} {G : Gear z.rankR} {K : ℝ}

variable {I E : Type} (L : Layout I E) {ε : ℝˢ}
local notation "ι" => z.main.G.ofReal
local notation "Q" j:max => L.board z j ε

/-- Uniform preparation at the tangent stride ε. -/
structure Clutch (F : Cab z) (G : Gear z.rankR) (ε : ℝˢ) (K : ℝ) : Prop where
  pace : Pace ε
  freight : F.Freight G ε
  hoard : F.Hoard G 0 ε
  tow : F.Tow G ε
  games : F.Stadium G ε K
  fuel_bound : fuel G ≤ K
  charge : G.charge ≤ K
  fee : 1000 * overhead z ≤ K
  big : 3200 ≤ K

namespace Clutch

lemma launch
    (p : Pace ε) (fr : F.Freight G ε) (h : F.Hoard G 0 ε) (t : F.Tow G ε)
    (s : F.Stadium G ε K) :
    ∃ K', F.Clutch G ε K' := by
  obtain ⟨x,u⟩ := (Set.finite_singleton K).insert (fuel G) |>.insert G.charge |>.insert
    (1000 * overhead z) |>.insert 3200 |>.bddAbove
  refine ⟨x,p,fr,h,t,?_,u (by simp),u (by simp),u (by simp),u (by simp)⟩
  intro d q χ R r
  obtain ⟨T,a,b,c⟩ := s d q χ R r
  exact ⟨T,a,b,c.mono (mul_le_mul_of_nonneg_right (u (by simp)) (q.loss_pos d).le)⟩

variable (c : F.Clutch G ε K) [Fintype I]
local notation "X" => Gear.east G 0
local notation "Y" => Param.y 0
local notation "stampFor" q:max j:max => F.seal L.d q j c.pace.eps

/-- Launch Award at every sufficiently slow stabilization. -/
theorem prize (q : Strip) (j : L.d.Reg)
    (legality : L.Legal (airspace z)) :
    let m := stampFor q j
    ∀ᶠ b in Swell,
      (Q j).Valid z.torque deskScale ε (std G.m) b boot
        (F.head X) (F.head Y) (F.lamp boot G.ex) (F.lamp boot y₀)
        (F.lamps X (Q j)) (L.center F j ε) ∧
      ∃ R, (Q j).Award z.torque deskScale ε (std G.m) b (std (G.charge * L.d.rush j))
        ((m.glob z.torque).move (F.head X)) ((m.glob z.torque).move (F.head Y))
        (m.localFlags (F.lamps X (Q j))) (m.localFlags (L.center F j ε)) R := by
  intro m
  have f := L.board_fair z j legality c.pace.1
  filter_upwards [swell_pos,swell_inf,swell_tiny c.pace.2.1] with b p i t
  have v := c.hoard.valid f ⟨p,i,by trop only [p,i,t]⟩
  exact ⟨v,Engine.award (v.mark m) (c.freight.seal_pay L.d q j c.pace)⟩

end Clutch

section
variable (d : Recipe) (q : Strip)
local notation "V" => z.main.X (q.slot ε)

/-- Predicate that the flag `R` fits `deskScale` and its `nd` relative to the resting flag at `j` is
below `ε`. -/
def Invite (F : Cab z) (j : d.Reg) (R : (V).Flag) :=
  R.Fits deskScale ∧ (R.nd (F.resting d q ε j)).val ≺ ε

/-- Predicate that `B` is a nudge of `R` by at most `ε * std (d.radius q j)/12`. -/
def Tap (j : d.Reg) (R B : (V).Flag) :=
  B.Nudged R (ε * std (d.radius q j)/12)

variable {d q}

lemma Tap.eased {j} {R B : (V).Flag} (t : Tap d q j R B) (p : Pace ε) :
    B.Nudged R (ε * std (d.radius q j) / 3) := by
  have k := mul_pos p.1 (std_strictMono (d.radius_pos q j))
  exact Flag.Nudged.mono t (by linarith only [k])

end

end Cab
end OAI.NumberTheory.RankCircuits.Assembly
