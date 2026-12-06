/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Corkscrew

/-! # Approved Light -/

@[expose] public section

namespace LeanEinstein.ApprovedLight
noncomputable section
open Stage1Native Stage1Native.SharedAction Filter Topology
open scoped Stage2

/-- Only handedness varies in the approved vacuum carrier. -/
inductive Probe where | left | right
  deriving DecidableEq

/-- True for the right-handed launch. -/
def Probe.rightHand : Probe → Bool
  | .left => false
  | .right => true

/-- Signed handedness of the circular polarization, either +1 or −1. -/
def Probe.hand (p : Probe) : ℝ := if p.rightHand then 1 else -1
/-- Spatial phase advance of the reference launch, π/2 per axial step. -/
def pitch₀ : ℝ := Real.pi/2
/-- Time increment used by the reference corkscrew history. -/
def step : ℝ := 1/19
/-- Temporal phase advance determined by the reference pitch and discrete dispersion. -/
def angle₀ := Real.arccos (1-12*step^2*(1-Real.cos pitch₀))
/-- Native two-field history at the reference pitch for the chosen handedness. -/
def launch (p : Probe) := Corkscrew.history 1 p.hand (Real.sqrt 360) pitch₀ angle₀
/-- Face amplitude of the reference corkscrew launch. -/
def face (p : Probe) := Corkscrew.face 1 p.hand (Real.sqrt 360) pitch₀ angle₀

theorem launch_native (p : Probe) : Stage1.FreelyEvolves step (launch p) :=
  fun n => Corkscrew.four_face_free p.rightHand n

theorem face_curl (p : Probe) (j : Fin 3) (n : ℕ) (z : ℤ) :
    let f := face p j
    Corkscrew.circulation f (n+1) z-Corkscrew.circulation f n z =
      (step:ℂ)*(Corkscrew.electric f step n (z+1)-Corkscrew.electric f step n z) ∧
    Corkscrew.electric f step (n+1) z-Corkscrew.electric f step n z =
      (12*(step:ℂ))*(Corkscrew.circulation f (n+1) z-Corkscrew.circulation f (n+1) (z-1)) :=
  Corkscrew.face_pair_update _ _ _ _ _ _ (by norm_num [step])
    (Corkscrew.source_step_dispersion pitch₀) j n z

end
end LeanEinstein.ApprovedLight
