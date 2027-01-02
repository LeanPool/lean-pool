/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Silhouette
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Cockpit.Across
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Projected families and silhouettes -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

/-- Families of radial isomorphisms. -/
structure Projected (z : Archive) (f : ∀ s, (z.main.X s).Aut) : Prop where
  legal : Legal f
  across {s t : Slot} : s.Good gS → t.Good gS → t ≤ s →
    Pas.Across (z.main.res s t) (f s) (f t)

namespace Projected

variable {f : ∀ s, (z.main.X s).Aut}

theorem act (p : Projected z f) {A} (h : Silhouette z A) :
    Silhouette z (fun s => f s • A s) :=
  h.move p.legal (fun hs ht e => p.across hs ht e)

variable (F : Cab z)

theorem mast (k) : Projected z (fun s => F.torch.mast s k) where
  legal := by legal
  across hs _ h := (Pas.link_res z (by trop) h).mast ..

theorem gun (k) : Projected z (fun s => F.torch.gun s k) where
  legal := by legal
  across hs _ h := (Pas.link_res z (by trop) h).gun ..

theorem swing {m} (x : Pas.HP z.Spect (HFin m)) (w) :
    Projected z (fun s => F.torch.swing s x w) where
  legal := by legal
  across hs _ h := (Pas.link_res z (by trop) h).swing ..

theorem glide (w) : Projected z (fun s => F.glide s w) :=
  swing ..

end Projected

theorem Cab.project_move (F : Cab z) {p : HParam} (hp : NS p) (w) :
    Silhouette z (fun s => F.move s w p) :=
  (Projected.glide F w).act (F.silhouette_lamp hp)

end OAI.NumberTheory.RankCircuits.Assembly
