/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Stamp

/-! # White bids and predictions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi Input.pairShape

variable {z : FQ.Input}

open Quote Stamp

section
variable (F : Frame) {a b c : Shape F.g}

/-- The bid on the bundle `y` with the product shape `a.prod c`, using `g` composed with the second
projection. -/
def white (a : Shape F.g) (y : Bundle F.C b) (g : b.Hom c) : ℝ :=
  bid F y (a := a) (c := a.prod c)
    (fun _ => (LinearMap.fst _ _ _).prod (g.comp (LinearMap.snd _ _ _)))

/-- Predictor by three bids (`Stamp.ink` with constant probes). -/
def predict (d : Dye F a) : ℝ :=
  (white F a d.batch d.lock + white F a d.batch (c := a.prod d.trap)
    (d.out.prod d.lock)) / 2 -
  bid F d.batch (a := a) (c := a.prod d.trap) (fun _ =>
    ((LinearMap.fst _ _ _) + d.out.comp (LinearMap.snd _ _ _)).prod
      (d.lock.comp (LinearMap.snd _ _ _)))

end

/-- Cash minimum cost on a fixed probe would be probe height by Lipschitz;
  the boost only introduces the allowed factor. Get global PP prediction. -/
theorem prediction (m : Mill z) (r : Pool z) : r.Prediction m := by
  have := r.small
  refine ⟨★[F := z.f](fun _ => predict F), ?_⟩
  intro B d v
  let f : z.Ω ⟶ᵢ z.Map d.src B := opack (fun _ => d.out)
  let g : z.Ω ⟶ᵢ z.Map d.src d.trap := opack (fun _ => d.lock)
  have vv : v = ink d.batch f g := by standardize; rfl
  rw [vv]
  have he : Eligible d.batch r := by
    have := d.allowed
    standardize with this; exact this
  obtain ⟨sm,ok⟩ := aware d.batch f g m r d.fine he
  have e : mist d.batch f g m = fun _ => d.read m := by
    funext i
    rw [mist, show f i = d.out by standardize; rfl,
      show g i = d.lock by standardize; rfl]
    rfl
  rw [e] at ok
  obtain ⟨W,hW⟩ := ok.lower
  rw [meanRoll_const, Zone.travel_comm] at hW
  exact ⟨sm, (m.ht_change (d.read m) W).trans hW,
    by simpa [meanRoll_const] using ok.upper (d.read m)⟩

end OAI.NumberTheory.EllipticRank.Flux
