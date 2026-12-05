/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.SobolevGroup

/-!
# Boundary: Collar Gauge Trace Data
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

open Sobolev ExoticFourSphere.Yamabe.Boundary Gauge

variable {X EX : Type} [TopologicalSpace X] [Space X] [Model X EX]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]

variable (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) (m i : ℕ)

/-- Matrix entries of gauge on collar. -/
def cutMatrix (u : X → SpinGaugeGroup) : Cyl → (Spinor →L[ℝ] Spinor) := fun p =>
  SpinGaugeGroup.pos (gaugeLocal t B u p)

/-- Normal jet of all matrix entries. -/
def gaugeJets : SobolevGaugeGroup B.bundle m → Trace (m - i) (Spinor →L[ℝ] Spinor) :=
  Classical.epsilon fun f => ∀ u, (f u).coef = Jet.coeff t.side (cutMatrix t B u) i

end Yamabe.TorusCap.Boundary.Collar

end

end

end ExoticFourSphere
