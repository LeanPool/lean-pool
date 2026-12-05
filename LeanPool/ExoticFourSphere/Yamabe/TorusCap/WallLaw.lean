/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.WallGuard
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.Wall
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.FlagSide
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.ComplexAdjoint.CubicData
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.LowModes.LowRepresentation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.LowModes.Action
public import LeanPool.ExoticFourSphere.Yamabe.Degree.AbsoluteCount
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ActionOperations
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.CharacterProduct.ResonantWall

/-!
# The rank-one matter wall law
-/

namespace ExoticFourSphere

public section

namespace Yamabe.TorusCap
open Yamabe.Degree Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff


variable {G H X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ} {A : Set X}
open Yamabe.Monopole Chambers

variable {u : Wall} {πb : G →G CentralizerGroup u.t.roots} {inc : H →G G} {τ
  : H →G CentralizerGroup ∅}

/-- Assume compact control on the nonnegative-cubic solutions
of the weak thread downstairs. Then we get defined-ness and zero
propagation across the slots of the wall, for optional absolute
degrees of the flagged problems. -/
theorem matterWall
    (side : FlagSide πb inc τ)
    (glob : FredholmEquation a b f i)
    (z : X → ComplexAdjoint) (w : X → Spinor)
    (zs : ContDiff ℝ ∞ z) (ws : ContDiff ℝ ∞ w)
    (zm : ∀ x, z x ∈ LowModes.transverseSpace u.t)
    (wm : ∀ x, w x ∈ LowModes.spinorSpace u.t)
    (ze : ∀ g x, z (a.act g x) = ComplexAdjoint.gauge (πb g).val (z x))
    (we : ∀ g x, w (a.act g x) = Spinor.gauge (πb g).val (w x))
    (hd : WallGuard a {x | f x = 0 ∧ 0 ≤ lowModeCubic (z x) (w x)} A) :
    WallLaw (fun k =>
      let c := u.sector k
      let h := fun x => (f x, LowModes.wLow c u.t (w x), LowModes.zLow u.t (z x))
      let r := (LowModes.lowSpinorRepresentation c u.t).prod
        (LowModes.lowTransverseRepresentation u.t)
      absDegree? (a.pull inc) ((b.pull inc).prod (r.pull τ)) h (zeros h A)) :=
  CharacterProduct.matter side glob z w zs ws zm wm ze we hd

end Yamabe.TorusCap

end

end ExoticFourSphere
