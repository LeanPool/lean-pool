/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Relay.Return
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Perm
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Pads
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Deploy

/-! # Crews and capacity of a problem -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

open ANG hiding tap
namespace Ping

variable {f : A.Wire → E.Ω → ZMod 2}

open scoped Classical in
/-- The capacity `∑ᶠ i, (A.color i).mass * Real.log 2 * (E.D / E.Z)`. -/
def cap (E : Studio ι) (A : Problem ι) :=
  ∑ᶠ i, (A.color i).mass * Real.log 2 * (E.D / E.Z)

open scoped Classical in
/-- The sector station of the sector `A.color i` valued in `ZMod 2`, for the wire `i`. -/
def posts (E : Studio ι) (A : Problem ι) (i : A.Wire) :=
  sectorStation E.C E.a (A.color i) (ZMod 2)

open scoped Classical in
lemma rate (E : Studio ι) (i : A.Wire) :
    E.lex.rate (posts E A i) =
      (A.color i).mass * Real.log 2 * (E.D / E.Z) := by
  rw [LEX.Env.rate, posts, fresh_e]
  simp [Nat.card_eq_fintype_card, ZMod.card]

open scoped Classical in
/-- Fresh system of sector bits. -/
abbrev Crowd (E : Studio ι) (A : Problem ι) := E.lex.Batch (posts E A)

open scoped Classical in
lemma crowd (A : Problem ι) (s : Finset E.lex.Root) :
    ∃ P : Crowd E A, Disjoint s P.roots :=
  Batch.exists_fresh _ _

open scoped Classical in
lemma Typed.on (h : Typed f) {s : Set E.lex.Root} (near : On s (wire f)) :
    On s (gate f) := by
  apply On.pi
  intro z
  change On s (sum f z)
  unfold sum
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  simp only [finsum_eq_sum_of_fintype]
  have add {x y : E.Ω → ZMod 2} (i : On s x) (j : On s y) :
      On s (x+y) := i.map₂ j (· + ·)
  refine Finset.sum_induction _ _ (fun _ _ => add) (.const 0) fun x _ =>
    Finset.sum_induction _ _ (fun _ _ => add) (.const 0) fun y _ => ?_
  split
  · exact proj_on _ ((h _).color.mul (h _).color)
      (near.map (fun u => u (.inl x) * u (.inr y)))
  · exact .const 0

open Trace

variable (P : Crowd E A)

open scoped Classical in
/-- The symbol `(P.seat i).sym` of the seat of the wire `i`. -/
def crew (i : A.Wire) := (P.seat i).sym

open scoped Classical in
lemma typed : Typed (crew P) := fun i =>
  Hue.seat (E := E) (P.seat i) (fresh_hue _ _ _ _)

open scoped Classical in
lemma gate_live (τ : E.lex.Trace) (d) : τ.Live (tap P.sym d) (gate (crew P)) :=
  (τ.live_on ((typed P).on P.on_roots) d).up (P.to_roots _)

open scoped Classical in
/-- Binary output entropy, with fresh inputs for foot. -/
def activation : ℝ := (start P.roots).H (tap P.sym) (gate (crew P))

open scoped Classical in
lemma base (d : ℝ) : (start P.roots).p (tap P.sym d) = d * cap E A := by
  let := Fintype.ofFinite A.Wire
  refine ((P.good d).cold.q_congr (P.from_roots d) (P.to_roots d)).trans ?_
  simpa [P.sum_rate,rate,cap,finsum_eq_sum_of_fintype] using price_roots P.roots d none

open scoped Classical in
/-- The exact set given by the tap at `P.sym` at depth `d` plus the tap at the gate of the crew at
depth `d + ρ`. -/
def high (d ρ : ℝ) : Exact E.Ω :=
  tap P.sym d + tap (gate (crew P)) (d + ρ)

open scoped Classical in
lemma high_good (d ρ : ℝ) : (start P.roots).Good (high P d ρ) :=
  (P.good d).tap (gate_live P _ _) _

open scoped Classical in
lemma price_zero (ρ) (pos : 0 ≤ ρ) :
    (start P.roots).p (high P 0 ρ) = ρ * activation P := by
  rw [high, zero_add]
  exact (P.good 0).H_at (gate_live P _ _) pos

open scoped Classical in
/-- With input and output taps together, lower bound of input cost plus
cost of output bump: stitch with offset `-d`. -/
lemma high_bound (d ρ) (pos : 0 ≤ ρ) :
    d * cap E A + ρ * activation P ≤ (start P.roots).p (high P d ρ) := by
  rw [← price_zero P ρ pos, ← le_neg_add_iff_add_le, ← neg_mul, ← base (P := P)]
  refine Bid.cold ?_ (high_good P 0 ρ)
  let t := start P.roots
  have y := (gate_live P t (-d)).at_depth (-d)
  exact ((P.good (-d)).bid.free y le_rfl).stitch (high_good P d ρ).bid
    (.add (.tap _ _ Test.fst_le Test.fst_le (by linarith))
      (.tap _ _ Test.snd_le Test.snd_le (by linarith)))

open Beacon

open scoped Classical in
/-- Reading binary outputs covers the credit: by relay, a bid too low would
give too cheap a reading of fresh inputs. -/
lemma credit [Fintype A.X] [Fintype A.Y] (g : B.Good)
    {v : FinEmb E.K two} (radar : ∀ C : B.Coast, Radar E.C v C) :
    B.J.credit / E.Z ≤ beat / E.D * activation P := by
  let ρ := beat / E.D
  have start_bid : (start P.roots).Bid (mode v)
      (widen (tap P.sym + tap (gate (crew P)) ρ)) (ρ * activation P) := by
    have h := high_good P 0 ρ
    have b := (h.bidW (mode v)).mono (h.cold_bound (mode v))
    rw [price_zero P ρ (div_pos beat_pos E.D_pos).le,high,zero_add] at b
    exact b
  let t (i) := B.depth i / E.D
  have price : (start P.roots).q (mode v) (widen (back B (crew P))) = B.toll / E.Z := by
    refine (P.price_taps t _).trans ?_
    rw [toll,Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [rate]
    have ep := E.D_pos
    unfold t
    field_simp
  have k := (answer g (typed P) radar start_bid).bound ((P.taps_good t).valid _)
  rw [price,sub_div] at k
  exact (show _ ≤ ρ * activation P by linarith only [k])

end Ping
end OAI.NumberTheory.EllipticRank.Apex

namespace OAI.NumberTheory.EllipticRank.Apex
open ANG Ping

variable {ι : Type} [Fintype ι]

open scoped Classical in
/-- Activation inequality for binary fresh crowds. -/
def Call (E : Studio ι) :=
  ∀ {A : Problem ι} (P : Crowd E A) {x}, Light A x → x * (E.D / E.Z) ≤ activation P

end OAI.NumberTheory.EllipticRank.Apex
