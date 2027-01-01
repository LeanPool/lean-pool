/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Bridge.Release
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Ord.Ramp

/-! # Rise and run of a theater -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Theater

open scoped Classical in
/-- Normalised ramp test. -/
def slope (t : Theater) {r : Shard} (a : Shape (t.g r)) : Exact a.Label :=
  ∑ i : t.RowLabel r, Test.exact (t.rise i.2) (fun x => x i)

open scoped Classical in
lemma slope_ramp :
    (t.slope a).dil (t.lab r).D = t.ramp a := by
  simp [slope,Stage.ramp,mul_comm _ (t.n : ℝ)]

open scoped Classical in
/-- The exact sum over `i` of the tap of the coordinate `x · i` against the theater's rise at `i.2`.
-/
def run (t : Theater) {r : Shard} (a : Shape (t.g r))
    (x : t.Ω r → a.Label) : Exact (t.Ω r) :=
  ∑ i, tap (fun u => x u i) (t.rise i.2)

variable (a) (x : t.Ω r → a.Label)

open scoped Classical in
lemma run_eq : t.run a x = (t.slope a).pull x := by
  simp [slope,run,tap,Function.comp_def]

open scoped Classical in
lemma tap_run : tap x ≤ t.run a x :=
  Test.exact_le.mpr fun _ _ e => funext fun i =>
    e.eq ((Test.exact_mono (t.rise_nn i.2)).trans
      (Test.le_sum (T := fun j => tap (fun u => x u j) (t.rise j.2))
        (Finset.mem_univ i)))

open scoped Classical in
lemma knows_run (τ : (t.lab r).Trace) :
    τ.Knows (t.run a x) (tap x) :=
  .sum (fun i _ => (Live.map (τ := τ) (f := x) .refl (· i)).tap _)

open scoped Classical in
lemma good_run {τ : (t.lab r).Trace} (g : τ.Good (tap x)) :
    τ.Good (t.run a x) :=
  g.transfer (knows_run ..) (.le (tap_run ..))

end Theater

namespace Pile.Seat
variable {x : Pile t r a} (w : x.Seat)

open scoped Classical in
lemma clear (d) : (start {w.root}).Good (tap w.note d) :=
  (w.good d).transfer (.le (w.from_sym _)) (.le (w.to_sym _))

open scoped Classical in
lemma price (d) : (start {w.root}).p (tap w.note d) = d * x.e := by
  rw [(w.clear d).p_congr (w.from_sym _) (w.to_sym _),w.p_start,packet_rate]
  rfl

open scoped Classical in
lemma price_run :
    (start {w.root}).p (t.run a w.note) = x.ramp := by
  have g := good_run _ _ (w.clear 0)
  have e := w.reads none ((t.slope a).pull x.packet.signal)
  rw [Test.pull_pull,Test.pull_dil,slope_ramp] at e
  refine (g.p_congr ?_ ?_).trans (e.trans ?_)
  · rw [run_eq]
    exact Test.snd_le
  · exact Test.both ((w.to_sym _).trans (tap_run ..)) (by rw [run_eq])
  · rw [Pile.ramp,pile,Flow.Packet.deck,Flow.Deck.rank_mk]

end Pile.Seat

open scoped Classical in
lemma Matched.run {τ} {z : t.Ω r → a.Label} {p : Pile t r a}
    (h : Share τ (tap z) z p.packet) :
    p.ramp ≤ τ.p (t.run a z) := by
  have g := good_run a z h.choose_spec.1.frame
  have i := h.rank (t.slope a)
  rw [slope_ramp,← run_eq] at i
  rw [g.p_congr Test.snd_le (Test.both (tap_run ..) le_rfl)]
  exact i

end OAI.NumberTheory.EllipticRank.Gate
